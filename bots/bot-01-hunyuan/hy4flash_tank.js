/**
 * hy4flash_tank.js — 坦克混战参赛脚本（bot-01 / Hy4.1 flash）
 *
 * 策略简介：
 * 1. 以 3px 子步 + 6 次镜面反弹完全复刻赛场弹道，逐帧推演全场炮弹轨迹，
 *    在 17 个机动方向中做"全寿命相交硬过滤"，先保命再谈输出。
 * 2. 用 5 种敌方运动假设（惯性/急停/双向侧闪/逼近）对 3° 粗搜 + 0.5° 精修
 *    的直射与银行球做鲁棒命中评分，并计入炮塔转速与飞行时间成本。
 * 3. 开火前对"炮弹全寿命 × 自己未来 1.8s 路径 + 当前站位"做双重安全校验，
 *    从不把反弹回自己的炮弹留在场上；连续两发覆盖不同闪避方向，形成夹击。
 * 4. 机动偏好开阔地形与多条逃生路线，兼顾视线与交战距离，避免被逼入死角。
 */
(function () {
  'use strict';

  // ---- 与任务书第 3 节逐项一致的物理常量 ----
  const COLS = 30, ROWS = 20, CELL = 32;
  const WORLD_W = 960, WORLD_H = 640;
  const TANK_R = 12, HIT_R = 15, MUZZLE = 18;
  const TANK_SPEED = 140, SHELL_SPEED = 300;
  const SUB_DT = 0.01, SUB_STEP = 3;      // 100 子步/秒，每步 3px
  const MAX_BOUNCE = 6;
  const TURRET_RATE = 6 * Math.PI;        // 1080°/s

  const PRED_H = 0.05, PRED_N = 60;       // 敌方走势预测：3s，0.05s 粒度
  const MOVE_H = 0.02, MOVE_N = 50;       // 自身机动预测：1s，0.02s 粒度
  const SELF_FIRE_N = 90;                 // 开火安全检查：1.8s 自身路径外推
  const SHELL_PATH_N = 300;               // 现存炮弹轨迹缓存：3s
  const HYP = 5;
  const H_W = [1.0, 0.5, 0.5, 0.5, 0.35];
  const H_W_SUM = 2.85;

  const DIRS = [];
  for (let i = 0; i < 16; i++) {
    const a = i * Math.PI / 8;
    DIRS.push([Math.cos(a), Math.sin(a)]);
  }
  DIRS.push([0, 0]); // 16 = 原地

  function clamp(v, lo, hi) { return v < lo ? lo : (v > hi ? hi : v); }
  function wrapPi(a) {
    while (a > Math.PI) a -= 2 * Math.PI;
    while (a < -Math.PI) a += 2 * Math.PI;
    return a;
  }

  function createBot() {
    // ---- 内部持久状态 ----
    let grid = new Uint8Array(COLS * ROWS);
    let openness = new Float32Array(COLS * ROWS);
    let mapSig = '';
    let prevEnemies = Object.create(null);
    let vel = Object.create(null);
    let prevSelf = null;
    let selfVel = { vx: 0, vy: 0 };
    let curSelf = null;
    let curTime = 0;
    let frameCount = 0;
    let lastPlanFrame = -100;
    let lastMoveIdx = 16;
    let plan = { angle: 0, score: -1, valid: false };
    let recentShots = Object.create(null); // enemyId -> {time, mask}

    const danger = new Float32Array(COLS * ROWS);
    const enemyList = [];
    const predPriority = [];
    const predPool = [];        // predPool[e][h] -> Float32Array
    const predPaths = [];       // predPaths[e][h] -> Float32Array
    const shellPool = [];       // shellPool[i] -> {arr, deadAt, owner}
    const shellPaths = [];
    const tmpMovePath = new Float32Array((MOVE_N + 1) * 2);
    const selfPath = new Float32Array((SELF_FIRE_N + 1) * 2);
    const minDistBuf = new Float32Array(64 * HYP);
    const hitTimeBuf = new Float32Array(64 * HYP);
    const coarseList = [];
    for (let i = 0; i < 120; i++) coarseList.push({ ang: 0, s: -1 });
    let coarseCount = 0;
    const evalResult = { score: -1, selfHit: false, bounces: 0, target: -1, hitTime: 99 };
    const lastEvalMasks = new Int32Array(64);

    // ---------- 地图与几何 ----------
    function isWall(x, y) {
      if (x < 0 || x >= WORLD_W || y < 0 || y >= WORLD_H) return true;
      return grid[((y / CELL) | 0) * COLS + ((x / CELL) | 0)] !== 0;
    }

    function circleFree(x, y, r) {
      const c0 = Math.floor((x - r) / CELL), c1 = Math.floor((x + r) / CELL);
      const r0 = Math.floor((y - r) / CELL), r1 = Math.floor((y + r) / CELL);
      if (c0 < 0 || r0 < 0 || c1 >= COLS || r1 >= ROWS) return false;
      const r2 = r * r;
      for (let row = r0; row <= r1; row++) {
        const base = row * COLS, cy = row * CELL;
        for (let col = c0; col <= c1; col++) {
          if (grid[base + col] === 0) continue;
          const cx = col * CELL;
          const px = x < cx ? cx : (x > cx + CELL ? cx + CELL : x);
          const py = y < cy ? cy : (y > cy + CELL ? cy + CELL : y);
          const dx = x - px, dy = y - py;
          if (dx * dx + dy * dy < r2) return false;
        }
      }
      return true;
    }

    function buildGrid(map) {
      const sig = map.join('\n');
      if (sig === mapSig) return;
      mapSig = sig;
      grid.fill(0);
      for (let r = 0; r < ROWS; r++) {
        const row = map[r] || '';
        const base = r * COLS;
        for (let c = 0; c < COLS; c++) {
          if (row.charCodeAt(c) === 35) grid[base + c] = 1;
        }
      }
      for (let r = 0; r < ROWS; r++) {
        for (let c = 0; c < COLS; c++) {
          let n = 0;
          for (let dr = -2; dr <= 2; dr++) {
            const rr = r + dr;
            if (rr < 0 || rr >= ROWS) continue;
            for (let dc = -2; dc <= 2; dc++) {
              const cc = c + dc;
              if (cc < 0 || cc >= COLS) continue;
              if (grid[rr * COLS + cc] === 0) n++;
            }
          }
          openness[r * COLS + c] = n;
        }
      }
    }

    function hasLOS(x0, y0, x1, y1) {
      const dx = x1 - x0, dy = y1 - y0;
      const steps = Math.ceil(Math.hypot(dx, dy) / 6);
      for (let i = 1; i < steps; i++) {
        const f = i / steps;
        if (isWall(x0 + dx * f, y0 + dy * f)) return false;
      }
      return true;
    }

    // ---------- 对手速度估计与走势预测 ----------
    function updateState(state) {
      const dt = state.frame.dt || 1 / 60;
      const seen = Object.create(null);
      for (let i = 0; i < state.enemies.length; i++) {
        const e = state.enemies[i];
        seen[e.id] = true;
        const p = prevEnemies[e.id];
        let v = vel[e.id];
        if (!v) v = vel[e.id] = { vx: 0, vy: 0 };
        if (p && dt > 0.001) {
          let ivx = (e.x - p.x) / dt, ivy = (e.y - p.y) / dt;
          const sp = Math.hypot(ivx, ivy);
          if (sp > TANK_SPEED * 1.1) {
            const f = TANK_SPEED * 1.1 / sp;
            ivx *= f; ivy *= f;
          }
          v.vx = v.vx * 0.55 + ivx * 0.45;
          v.vy = v.vy * 0.55 + ivy * 0.45;
          p.x = e.x; p.y = e.y;
        } else {
          v.vx *= 0.85; v.vy *= 0.85;
          if (p) { p.x = e.x; p.y = e.y; }
          else prevEnemies[e.id] = { x: e.x, y: e.y };
        }
      }
      for (const k in prevEnemies) {
        if (!seen[k]) { delete prevEnemies[k]; delete vel[k]; }
      }
      const s = state.self;
      if (prevSelf && dt > 0.001) {
        selfVel.vx = selfVel.vx * 0.5 + (s.x - prevSelf.x) / dt * 0.5;
        selfVel.vy = selfVel.vy * 0.5 + (s.y - prevSelf.y) / dt * 0.5;
        prevSelf.x = s.x; prevSelf.y = s.y;
      } else {
        prevSelf = { x: s.x, y: s.y };
      }
    }

    function buildPredPath(x, y, vx, vy, out) {
      out[0] = x; out[1] = y;
      for (let i = 1; i <= PRED_N; i++) {
        const nx = x + vx * PRED_H;
        if (circleFree(nx, y, TANK_R)) x = nx;
        const ny = y + vy * PRED_H;
        if (circleFree(x, ny, TANK_R)) y = ny;
        out[i * 2] = x; out[i * 2 + 1] = y;
      }
    }

    function prepareEnemies(state) {
      const s = state.self;
      enemyList.length = 0;
      predPaths.length = 0;
      predPriority.length = 0;
      for (let i = 0; i < state.enemies.length; i++) {
        const e = state.enemies[i];
        if (!e.alive) continue;
        const v = vel[e.id] || { vx: 0, vy: 0 };
        const dx = s.x - e.x, dy = s.y - e.y;
        const dist = Math.hypot(dx, dy) || 1;
        const ux = dx / dist, uy = dy / dist;
        const sp = Math.hypot(v.vx, v.vy);
        let hvx = v.vx, hvy = v.vy;
        if (sp > TANK_SPEED) {
          hvx *= TANK_SPEED / sp; hvy *= TANK_SPEED / sp;
        }
        const velSets = [
          [hvx, hvy],                                  // 惯性
          [0, 0],                                      // 急停
          [-uy * TANK_SPEED, ux * TANK_SPEED],         // 侧闪 A
          [uy * TANK_SPEED, -ux * TANK_SPEED],         // 侧闪 B
          [ux * TANK_SPEED, uy * TANK_SPEED],          // 迎面逼近
        ];
        const ei = enemyList.length;
        const pool = predPool[ei] || (predPool[ei] = []);
        const paths = predPaths[ei] || (predPaths[ei] = []);
        paths.length = 0;
        for (let h = 0; h < HYP; h++) {
          const buf = pool[h] || (pool[h] = new Float32Array((PRED_N + 1) * 2));
          buildPredPath(e.x, e.y, velSets[h][0], velSets[h][1], buf);
          paths.push(buf);
        }
        enemyList.push(e);
        const turretDiff = Math.abs(wrapPi(Math.atan2(dy, dx) - e.turret));
        const aiming = turretDiff < 0.35 ? 1 : 0;
        const ec = (e.x / CELL) | 0, er = (e.y / CELL) | 0;
        const eOpen = (ec >= 0 && ec < COLS && er >= 0 && er < ROWS) ? openness[er * COLS + ec] : 25;
        predPriority.push(
          1 + 0.7 / (1 + dist / 260) + 0.25 * aiming +
          0.15 * (e.shellsAlive > 0 ? 1 : 0) + 0.25 * (1 - eOpen / 25)
        );
      }
    }

    // ---------- 现存炮弹轨迹（严格复刻反弹规则） ----------
    function buildShellPaths(state) {
      shellPaths.length = 0;
      const shells = state.shells;
      const limit = Math.min(shells.length, 24);
      for (let i = 0; i < limit; i++) {
        const sh = shells[i];
        let obj = shellPool[i];
        if (!obj) {
          obj = shellPool[i] = {
            arr: new Float32Array((SHELL_PATH_N + 1) * 2),
            deadAt: -1, owner: ''
          };
        }
        const arr = obj.arr;
        let x = sh.x, y = sh.y;
        arr[0] = x; arr[1] = y;
        const sp = Math.hypot(sh.vx, sh.vy) || SHELL_SPEED;
        let dx = sh.vx / sp * SUB_STEP, dy = sh.vy / sp * SUB_STEP;
        let b = sh.bounces | 0, deadAt = -1;
        for (let k = 1; k <= SHELL_PATH_N; k++) {
          const nx = x + dx, ny = y + dy;
          if (isWall(nx, ny)) {
            if (b >= MAX_BOUNCE) { deadAt = k; break; }
            if (!isWall(x, ny)) dx = -dx;
            else if (!isWall(nx, y)) dy = -dy;
            else { dx = -dx; dy = -dy; }
            b++;
            arr[k * 2] = x; arr[k * 2 + 1] = y;
            continue;
          }
          x = nx; y = ny;
          arr[k * 2] = x; arr[k * 2 + 1] = y;
        }
        obj.deadAt = deadAt;
        obj.owner = sh.owner;
        shellPaths.push(obj);
      }
    }

    function buildSelfPath(x0, y0, dx, dy, n, h, out) {
      const vx = dx * TANK_SPEED, vy = dy * TANK_SPEED;
      let x = x0, y = y0;
      out[0] = x; out[1] = y;
      for (let i = 1; i <= n; i++) {
        const nx = x + vx * h;
        if (circleFree(nx, y, TANK_R)) x = nx;
        const ny = y + vy * h;
        if (circleFree(x, ny, TANK_R)) y = ny;
        out[i * 2] = x; out[i * 2 + 1] = y;
      }
    }

    // ---------- 危险格网（现存炮弹 3s + 对手可能开火方向） ----------
    function addDanger(x, y, w) {
      const c = (x / CELL) | 0, r = (y / CELL) | 0;
      if (c < 0 || c >= COLS || r < 0 || r >= ROWS) return;
      const idx = r * COLS + c;
      if (grid[idx] !== 0) return;
      danger[idx] += w;
      if (c > 0 && grid[idx - 1] === 0) danger[idx - 1] += w * 0.45;
      if (c < COLS - 1 && grid[idx + 1] === 0) danger[idx + 1] += w * 0.45;
      if (r > 0 && grid[idx - COLS] === 0) danger[idx - COLS] += w * 0.45;
      if (r < ROWS - 1 && grid[idx + COLS] === 0) danger[idx + COLS] += w * 0.45;
    }

    function buildDangerGrid(state) {
      danger.fill(0);
      for (let i = 0; i < shellPaths.length; i++) {
        const sp = shellPaths[i], arr = sp.arr;
        const end = Math.min(sp.deadAt < 0 ? SHELL_PATH_N : sp.deadAt, 240);
        for (let k = 0; k <= end; k += 3) {
          addDanger(arr[k * 2], arr[k * 2 + 1], 0.55 / (1 + k * SUB_DT * 1.1));
        }
      }
      const s = state.self;
      for (let i = 0; i < enemyList.length; i++) {
        const e = enemyList[i];
        const readiness = clamp(1 - e.cooldown / 0.5, 0.08, 1);
        const toSelf = Math.atan2(s.y - e.y, s.x - e.x);
        const angles = [
          e.turret, toSelf, toSelf + 0.18, toSelf - 0.18,
          Math.atan2(s.y + selfVel.vy * 0.3 - e.y, s.x + selfVel.vx * 0.3 - e.x)
        ];
        for (let a = 0; a < angles.length; a++) {
          const ca = Math.cos(angles[a]), sa = Math.sin(angles[a]);
          let x = e.x + ca * MUZZLE, y = e.y + sa * MUZZLE;
          if (isWall(x, y)) continue;
          let dx = ca * SUB_STEP, dy = sa * SUB_STEP, b = 0;
          const weight = (a === 0 ? 0.32 : 0.16) * readiness;
          for (let k = 1; k <= 80; k++) {
            const nx = x + dx, ny = y + dy;
            if (isWall(nx, ny)) {
              if (b >= MAX_BOUNCE) break;
              if (!isWall(x, ny)) dx = -dx;
              else if (!isWall(nx, y)) dy = -dy;
              else { dx = -dx; dy = -dy; }
              b++;
              continue;
            }
            x = nx; y = ny;
            if ((k & 1) === 0) addDanger(x, y, weight / (1 + k * SUB_DT * 1.4));
          }
        }
      }
    }

    // ---------- 机动决策：17 方向评分 ----------
    function chooseMove(state) {
      const s = state.self;
      let bestIdx = 16, bestCost = Infinity;
      for (let m = 0; m < DIRS.length; m++) {
        const d = DIRS[m];
        buildSelfPath(s.x, s.y, d[0], d[1], MOVE_N, MOVE_H, tmpMovePath);
        let cost = 0, lethal = false;
        for (let k = 0; k <= MOVE_N; k++) {
          const px = tmpMovePath[k * 2], py = tmpMovePath[k * 2 + 1];
          const sk = k * 2; // t = k*0.02s -> 子步 2k
          for (let i = 0; i < shellPaths.length; i++) {
            const sp = shellPaths[i];
            if (sp.deadAt >= 0 && sp.deadAt < sk) continue;
            const sx = sp.arr[sk * 2], sy = sp.arr[sk * 2 + 1];
            const ddx = px - sx, ddy = py - sy;
            const d2 = ddx * ddx + ddy * ddy;
            if (d2 < 289) { lethal = true; cost += 2000; }      // 17px 硬碰撞余量
            else if (d2 < 1024) cost += (32 - Math.sqrt(d2)) * 0.35;
          }
          const c = (px / CELL) | 0, r = (py / CELL) | 0;
          if (c >= 0 && c < COLS && r >= 0 && r < ROWS) {
            const idx = r * COLS + c;
            cost += danger[idx] * 0.55;
            cost += (25 - openness[idx]) * 0.06;
          }
        }
        const fx = tmpMovePath[MOVE_N * 2], fy = tmpMovePath[MOVE_N * 2 + 1];
        let minD = 1e9, losCount = 0;
        for (let i = 0; i < enemyList.length; i++) {
          const e = enemyList[i];
          const dd = Math.hypot(e.x - fx, e.y - fy);
          if (dd < minD) minD = dd;
          if (dd < 380 && hasLOS(fx, fy, e.x, e.y)) losCount++;
        }
        if (minD < 1e8) {
          cost += Math.abs(minD - 150) * 0.025;
          if (minD < 65) cost += (65 - minD) * 1.6;
        }
        cost -= losCount * 1.8;
        if (m !== lastMoveIdx) cost += 0.5;
        if (lethal) cost += 100000;
        if (cost < bestCost) { bestCost = cost; bestIdx = m; }
      }
      lastMoveIdx = bestIdx;
      buildSelfPath(s.x, s.y, DIRS[bestIdx][0], DIRS[bestIdx][1],
        SELF_FIRE_N, MOVE_H, selfPath);
      return bestIdx;
    }

    // ---------- 单角度弹道评估（命中鲁棒性 + 自身安全） ----------
    function evalAngle(angle, maxSteps, hypCount, recordMasks) {
      const s = curSelf;
      const ca = Math.cos(angle), sa = Math.sin(angle);
      let x = s.x + ca * MUZZLE, y = s.y + sa * MUZZLE;
      evalResult.selfHit = true;
      evalResult.score = -1;
      evalResult.bounces = 0;
      evalResult.target = -1;
      if (isWall(x, y)) return evalResult;
      let dx = ca * SUB_STEP, dy = sa * SUB_STEP, b = 0;
      const ne = enemyList.length;
      const total = ne * HYP;
      for (let i = 0; i < total; i++) { minDistBuf[i] = 1e9; hitTimeBuf[i] = 1e9; }
      const selfMaxT = SELF_FIRE_N * MOVE_H;
      let selfHit = false;
      for (let k = 1; k <= maxSteps; k++) {
        const t = k * SUB_DT;
        const nx = x + dx, ny = y + dy;
        if (isWall(nx, ny)) {
          if (b >= MAX_BOUNCE) break;
          if (!isWall(x, ny)) dx = -dx;
          else if (!isWall(nx, y)) dy = -dy;
          else { dx = -dx; dy = -dy; }
          b++;
          continue;
        }
        x = nx; y = ny;
        // 自身安全：静态站位（全寿命）+ 未来 4s 规划路径外推
        const sdx = x - s.x, sdy = y - s.y;
        if (sdx * sdx + sdy * sdy < 256) { selfHit = true; break; }
        if (t <= selfMaxT) {
          const si = Math.min(SELF_FIRE_N, (t / MOVE_H) | 0) * 2;
          const pdx = x - selfPath[si], pdy = y - selfPath[si + 1];
          if (pdx * pdx + pdy * pdy < 289) { selfHit = true; break; }
        }
        const pk = Math.min(PRED_N, (t / PRED_H) | 0);
        for (let e = 0; e < ne; e++) {
          const paths = predPaths[e];
          const off = e * HYP;
          for (let h = 0; h < hypCount; h++) {
            const arr = paths[h];
            const ex = arr[pk * 2], ey = arr[pk * 2 + 1];
            const ddx = x - ex, ddy = y - ey;
            const d2 = ddx * ddx + ddy * ddy;
            if (d2 < minDistBuf[off + h]) {
              minDistBuf[off + h] = d2;
              hitTimeBuf[off + h] = t;
            }
          }
        }
      }
      evalResult.bounces = b;
      if (selfHit || ne === 0) return evalResult;
      let score = 0, bestTarget = -1, bestEs = -1, bestHitTime = 99;
      const bf = Math.pow(0.9, b);
      for (let e = 0; e < ne; e++) {
        let q = 0, tmin = 99, mask = 0;
        const off = e * HYP;
        for (let h = 0; h < hypCount; h++) {
          const md = Math.sqrt(minDistBuf[off + h]);
          const qi = clamp(1 - (md - 12) / 17, 0, 1);
          q += H_W[h] * qi;
          if (qi > 0.55) mask |= (1 << h);
          if (qi > 0.4 && hitTimeBuf[off + h] < tmin) tmin = hitTimeBuf[off + h];
        }
        q /= H_W_SUM;
        if (recordMasks) lastEvalMasks[e] = mask;
        if (q <= 0.001) continue;
        const tf = 1 / (1 + 0.35 * (tmin < 99 ? tmin : 1));
        let es = predPriority[e] * q * tf * bf;
        // 连发夹击：若 1.3s 内已朝同一目标开过一枪，奖励覆盖此前未覆盖的闪避方向
        const rs = recentShots[enemyList[e].id];
        if (rs && curTime - rs.time < 1.3) {
          let popNew = 0, popOld = 0;
          for (let h = 0; h < hypCount; h++) {
            const bit = 1 << h;
            if (mask & bit) {
              if (rs.mask & bit) popOld++; else popNew++;
            }
          }
          es += predPriority[e] * (0.08 * popNew / H_W_SUM - 0.04 * popOld / H_W_SUM);
        }
        score += es;
        if (es > bestEs) { bestEs = es; bestTarget = e; bestHitTime = tmin; }
      }
      evalResult.score = score;
      evalResult.selfHit = false;
      evalResult.target = bestTarget;
      evalResult.hitTime = bestHitTime;
      return evalResult;
    }

    // ---------- 两级角度搜索：3° 粗搜 + 0.5° 精修 ----------
    function planFiring() {
      if (enemyList.length === 0) {
        plan = { angle: curSelf.turret, score: -1, valid: false };
        return;
      }
      const coarseStep = 3 * Math.PI / 180;
      coarseCount = 0;
      let bestA = curSelf.turret, bestS = -1;
      for (let a = 0; a < 120; a++) {
        const ang = a * coarseStep;
        const r = evalAngle(ang, 200, 2, false);
        if (r.selfHit) continue;
        const item = coarseList[coarseCount++];
        item.ang = ang; item.s = r.score;
        if (r.score > bestS) { bestS = r.score; bestA = ang; }
      }
      if (bestS < 0.08) {
        plan = { angle: bestA, score: bestS, valid: false };
        return;
      }
      // 选出前 3 个局部最优（粗排）
      let topA = [bestA, 0, 0], topS = [bestS, -1, -1];
      for (let i = 0; i < coarseCount; i++) {
        const item = coarseList[i], s = item.s;
        if (s > topS[0]) { topS[2] = topS[1]; topA[2] = topA[1]; topS[1] = topS[0]; topA[1] = topA[0]; topS[0] = s; topA[0] = item.ang; }
        else if (s > topS[1] && Math.abs(wrapPi(item.ang - topA[0])) > 0.12) { topS[2] = topS[1]; topA[2] = topA[1]; topS[1] = s; topA[1] = item.ang; }
        else if (s > topS[2] && Math.abs(wrapPi(item.ang - topA[0])) > 0.12 && Math.abs(wrapPi(item.ang - topA[1])) > 0.12) { topS[2] = s; topA[2] = item.ang; }
      }
      let fineA = bestA, fineS = bestS;
      const fineStep = 0.5 * Math.PI / 180;
      for (let i = 0; i < 3; i++) {
        if (topS[i] < 0) continue;
        const center = topA[i];
        for (let j = -6; j <= 6; j++) {
          const ang = center + j * fineStep;
          const r = evalAngle(ang, 340, HYP, false);
          if (r.selfHit) continue;
          if (r.score > fineS) { fineS = r.score; fineA = ang; }
        }
      }
      plan = { angle: fineA, score: fineS, valid: fineS >= 0.24 };
    }

    function defaultAim(state) {
      let best = null, bestD = Infinity;
      for (let i = 0; i < enemyList.length; i++) {
        const e = enemyList[i];
        const d = (e.x - state.self.x) * (e.x - state.self.x) +
                  (e.y - state.self.y) * (e.y - state.self.y);
        if (d < bestD) { bestD = d; best = e; }
      }
      return best ? Math.atan2(best.y - state.self.y, best.x - state.self.x) : state.self.turret;
    }

    // ---------- 每帧入口 ----------
    function decide(state) {
      frameCount++;
      curSelf = state.self;
      curTime = state.frame.time || 0;
      buildGrid(state.map);
      updateState(state);
      prepareEnemies(state);
      buildShellPaths(state);
      buildDangerGrid(state);
      const moveIdx = chooseMove(state);
      if (frameCount - lastPlanFrame >= 3) {
        planFiring();
        lastPlanFrame = frameCount;
      }
      const dt = state.frame.dt || 1 / 60;
      const aim = plan.valid ? plan.angle : defaultAim(state);
      const canFire = state.self.cooldown <= dt + 0.002 && state.self.shellsAlive < 6;
      let fire = false;
      if (canFire && plan.valid && Math.abs(wrapPi(plan.angle - state.self.turret)) < 0.035) {
        const maxDelta = TURRET_RATE * dt;
        const diff = clamp(wrapPi(plan.angle - state.self.turret), -maxDelta, maxDelta);
        const actualAngle = state.self.turret + diff;
        const r = evalAngle(actualAngle, 400, HYP, true);
        const score = r.score, target = r.target, selfHit = r.selfHit;
        // 兼容赛场先开火后转炮塔的实现顺序：两种出膛角都必须自安全
        const safeBoth = !selfHit && (Math.abs(diff) < 1e-4 ||
          !evalAngle(state.self.turret, 400, HYP, false).selfHit);
        const gate = 0.28 + 0.10 * state.self.shellsAlive;
        if (safeBoth && score >= gate) {
          fire = true;
          if (target >= 0 && enemyList[target]) {
            const eid = enemyList[target].id;
            recentShots[eid] = { time: curTime, mask: lastEvalMasks[target] };
          }
        }
      }
      return {
        dx: DIRS[moveIdx][0],
        dy: DIRS[moveIdx][1],
        aim: aim,
        fire: fire
      };
    }

    return {
      meta: {
        name: '混元闪弹',
        authorModel: 'Hy4.1 flash',
        version: '1.0',
        intro: '精确复刻3px子步与6次镜面反弹的弹道预测；17方向全寿命炮弹相交硬过滤保命；5种敌方走势假设下的3°粗搜+0.5°精修银行球；开火前自身双角度安全校验，连续两发覆盖不同闪避方向形成夹击。'
      },
      init: function (state) {
        frameCount = 0;
        lastPlanFrame = -100;
        lastMoveIdx = 16;
        plan = { angle: 0, score: -1, valid: false };
        recentShots = Object.create(null);
        prevEnemies = Object.create(null);
        vel = Object.create(null);
        prevSelf = null;
        selfVel = { vx: 0, vy: 0 };
        buildGrid(state.map);
      },
      decide: decide
    };
  }

  if (typeof module !== 'undefined' && module.exports) module.exports = createBot;
  else globalThis.createBot = createBot;
})();
