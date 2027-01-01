/* ============================================================
 * 赛场模块 3/6：单局对局（主循环 + 状态快照 + 判罚）
 * 规格来源：ARENA_TASK.md 第 4、5、6 节
 *
 * 每逻辑帧顺序（禁止帧内信息差）：
 *   ① 统一构建状态快照（所有存活 bot 看到同一时刻的同一份数据；
 *      每个 bot 拿到的是自己独立的可写副本，改动仅影响自己这次调用）
 *   ② 依次计时调用每个存活 bot 的 decide()（try/catch 包裹）
 *   ③ 统一应用动作：分轴滑墙移动 → 坦克间推挤 → 炮塔限速转向 → 开火
 *   ④ 推进炮弹、判定命中、结算出局（同帧双杀全部成立）
 *   ⑤ 终局判定（≤1 存活 或 150s 超时）
 *
 * 判罚：
 *   - decide 异常：该帧原地不动、不开火，计入错误日志（不判死）
 *   - 单次 decide > 10ms 记 1 个超时帧；一局累计 ≥ 30 → DQ 判负出局
 *   - DQ：名次按当前存活时间结算，已有击杀保留
 * ============================================================ */
(function (global) {
  'use strict';

  const Phys = (typeof module !== 'undefined' && module.exports)
    ? require('./physics.js')
    : global.ArenaPhys;

  const DT_CAP = 0.05;            // dt 上限 0.05s
  const DECIDE_MS_LIMIT = 10;     // 单次 decide 硬上限
  const DQ_TIMEOUT_FRAMES = 30;   // 超时帧累计判负阈值

  let idSeq = 0;

  /* 每个 bot 的 state 都是独立可写副本：不存在可被跨 bot 篡改的共享对象，
   * 也不因 bot 就地改写 state 而抛错（隔离靠"各持一份"，不靠 Object.freeze）。
   */

  class Match {
    /* defs: [{id?, name, authorModel, bot}]（来自加载器，均已通过合法性校验）
     * map : string[]（30×20，'#'/'.'）
     * opts: { spawns:[{x,y,turret}], timeLimit }
     */
    constructor(defs, map, seed, opts = {}) {
      this.map = map;
      this.seed = seed;
      this.timeLimit = opts.timeLimit != null ? opts.timeLimit : 150;
      this.time = 0;
      this.frameIndex = 0;
      this.lastDt = 1 / 60;
      this.over = false;
      this.result = null;
      this.events = [];
      this.shells = [];

      const spawns = opts.spawns || [];
      this.tanks = defs.map((d, i) => {
        const sp = spawns[i] || { x: 96 + i * 80, y: 320, turret: 0 };
        return {
          id: d.id || ('bot_' + i),
          name: d.name,
          authorModel: d.authorModel,
          bot: d.bot,
          x: sp.x, y: sp.y,
          turret: sp.turret != null ? sp.turret : 0,
          alive: true,
          dq: false,
          cooldown: 0,
          kills: 0,
          deathTime: null,
          deathCause: null,
          errorCount: 0,
          timeoutFrames: 0,
        };
      });
      // id 去重（脚本自定义 id 冲突时强制改名，保证记分正确）
      const seen = new Set();
      for (const t of this.tanks) {
        if (seen.has(t.id)) t.id = t.id + '_d' + (++idSeq);
        seen.add(t.id);
      }

      this.log('start', { seed, tanks: this.tanks.map(t => t.id) });
      this.callInit();
    }

    log(type, data) {
      this.events.push(Object.assign({ t: Math.round(this.time * 1000) / 1000, type }, data));
    }

    countOwnShells(id) {
      let n = 0;
      for (const s of this.shells) if (s.owner === id) n++;
      return n;
    }

    /* 每局开始调用一次 init(state)（可选实现），同样包 try/catch */
    callInit() {
      const snap = this.buildSnapshots();
      for (const t of this.tanks) {
        if (typeof t.bot.init !== 'function') continue;
        try { t.bot.init(snap.get(t.id)); }
        catch (e) {
          t.errorCount++;
          this.log('error', { tank: t.id, phase: 'init', message: String((e && e.message) || e) });
        }
      }
    }

    /* ---------- 统一状态快照（ARENA_TASK.md 第 5 节 / BOT_BRIEF.md 第 4 节） ----------
     * 同一帧所有 bot 看到的数据完全相同；但每人拿到自己独立的可写副本：
     *   - 任一 bot 就地改写 state（如提前量推演时改 enemies[i].x）不会影响赛场、
     *     其他 bot 或下一帧（隔离性由"各持一份"保证，而非只读冻结）；
     *   - 因此也不会因改写 state 触发 TypeError 被判成异常帧。
     */
    buildSnapshots() {
      const mapCopy = this.map.slice(); // string[]，字符串本身不可变
      const frameInfo = {
        dt: this.lastDt,
        time: this.time,
        timeLimit: this.timeLimit,
      };
      const chars = this.tanks.map(t => ({
        id: t.id,
        x: t.x, y: t.y,
        turret: t.turret,
        cooldown: t.cooldown,
        shellsAlive: this.countOwnShells(t.id),
        alive: t.alive,
      }));
      const shellsSnap = this.shells.map(s => ({
        x: s.x, y: s.y, vx: s.vx, vy: s.vy, owner: s.owner, bounces: s.bounces,
      }));

      const snap = new Map();
      this.tanks.forEach((t, i) => {
        if (!t.alive || t.dq) { snap.set(t.id, null); return; }
        snap.set(t.id, {
          map: mapCopy.slice(),
          frame: Object.assign({}, frameInfo),
          self: Object.assign({}, chars[i]),                                   // 不含在自己的 enemies 里
          enemies: chars.filter((_, j) => j !== i).map(c => Object.assign({}, c)), // 含出局者，alive 区分
          shells: shellsSnap.map(s => Object.assign({}, s)),                   // 全场炮弹，不分敌我
        });
      });
      return snap;
    }

    /* ---------- 单逻辑帧 ---------- */
    step(dtRaw) {
      if (this.over) return;
      const dt = Math.min(Math.max(dtRaw, 0), DT_CAP);
      this.lastDt = dt;

      // 冷却先行递减（bot 本帧看到的是递减后的值）
      for (const t of this.tanks) {
        if (t.cooldown > 0) t.cooldown = Math.max(0, t.cooldown - dt);
      }
      this.time += dt;
      this.frameIndex++;

      // ①② 快照 + 依次 decide（计时 + try/catch）
      const snap = this.buildSnapshots();
      const actions = [];
      for (const t of this.tanks) {
        if (!t.alive || t.dq) continue;
        const t0 = performance.now();
        let out = null, threw = false;
        try {
          out = t.bot.decide(snap.get(t.id));
        } catch (e) {
          threw = true;
          t.errorCount++;
          this.log('error', { tank: t.id, message: String((e && e.message) || e) });
        }
        const dur = performance.now() - t0;
        if (dur > DECIDE_MS_LIMIT) {
          t.timeoutFrames++;
          this.log('timeout', { tank: t.id, ms: Math.round(dur * 1000) / 1000, count: t.timeoutFrames });
          if (t.timeoutFrames >= DQ_TIMEOUT_FRAMES) {
            this.disqualify(t, '单次 decide 超时帧累计 ≥ 30（帧预算 10ms）');
          }
        }
        actions.push({ tank: t, out: threw ? null : out });
      }

      // ③ 统一应用动作
      for (const a of actions) {
        const t = a.tank;
        if (!t.alive || t.dq) continue;
        const out = a.out || {};
        const dx = (typeof out.dx === 'number' && isFinite(out.dx)) ? out.dx : 0;
        const dy = (typeof out.dy === 'number' && isFinite(out.dy)) ? out.dy : 0;
        if (dx !== 0 || dy !== 0) Phys.moveTank(this.map, t, dx, dy, dt);
      }
      Phys.separateTanks(this.map, this.tanks.filter(t => t.alive && !t.dq));

      for (const a of actions) {
        const t = a.tank;
        if (!t.alive || t.dq) continue;
        const out = a.out || {};
        const aim = (typeof out.aim === 'number' && isFinite(out.aim)) ? out.aim : t.turret;
        t.turret = Phys.rotateTurret(t.turret, aim, dt);
      }

      for (const a of actions) {
        const t = a.tank;
        if (!t.alive || t.dq) continue;
        const wantFire = !!(a.out && a.out.fire === true);
        if (!wantFire || t.cooldown > 0) continue;      // 冷却未归零
        if (this.countOwnShells(t.id) >= Phys.MAX_SHELLS) continue; // 弹药上限
        Phys.spawnShell(this.shells, t);
        t.cooldown = Phys.COOLDOWN;
      }

      // ④ 炮弹推进 + 命中结算
      const self = this;
      const living = this.tanks.filter(t => t.alive);
      Phys.stepShells(this.map, this.shells, living, dt, (shell, victims) => {
        self.handleHit(shell, victims);
      });

      // ⑤ 终局判定
      const aliveCount = this.tanks.reduce((n, t) => n + (t.alive ? 1 : 0), 0);
      if (aliveCount <= 1) this.finish('last_man');
      else if (this.time >= this.timeLimit) this.finish('timeout');
    }

    /* 命中结算：一发毁伤，同帧多杀全部成立；击杀归炮弹所有者（自杀不计击杀） */
    handleHit(shell, victims) {
      const idx = this.shells.indexOf(shell);
      if (idx >= 0) this.shells.splice(idx, 1);
      const owner = this.tanks.find(t => t.id === shell.owner) || null;
      for (const v of victims) {
        if (!v.alive) continue;
        v.alive = false;
        v.deathTime = this.time;
        const selfKill = shell.owner === v.id;
        v.deathCause = selfKill ? 'self' : shell.owner;
        if (owner && owner.id !== v.id) owner.kills++;
        this.log('kill', {
          killer: selfKill ? null : shell.owner,
          victim: v.id,
          self: selfKill,
          bounces: shell.bounces,
        });
      }
    }

    /* DQ 判负出局：名次按当前存活时间结算，已有击杀保留 */
    disqualify(t, reason) {
      if (!t.alive || t.dq) return;
      t.dq = true;
      t.alive = false;
      t.deathTime = this.time;
      t.deathCause = 'DQ';
      this.log('dq', { tank: t.id, reason });
    }

    /* ---------- 终局排名 ----------
     * 存活者 > 阵亡者；存活时间长者在前（存活者按当前局时）；
     * 存活时间相同按击杀数。DQ 者按其出局时刻结算名次。
     */
    finish(reason) {
      if (this.over) return;
      this.over = true;
      const order = this.tanks.slice().sort((a, b) => {
        const aa = a.alive ? 1 : 0, bb = b.alive ? 1 : 0;
        if (aa !== bb) return bb - aa;
        const ta = a.alive ? Infinity : a.deathTime;
        const tb = b.alive ? Infinity : b.deathTime;
        if (tb !== ta) return tb - ta;
        return b.kills - a.kills;
      });
      this.result = {
        reason,
        order: order.map((t, i) => ({ tank: t, rank: i + 1 })),
      };
      this.log('end', {
        reason,
        alive: this.tanks.filter(t => t.alive).map(t => t.id),
      });
    }
  }

  const API = { Match, DT_CAP, DECIDE_MS_LIMIT, DQ_TIMEOUT_FRAMES };

  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  else global.ArenaMatch = API;
})(typeof globalThis !== 'undefined' ? globalThis : this);
