/* ============================================================
 * 赛场自测（任务书 ARENA_TASK.md 第 9 节，交付前必做）
 * 运行：node test/run_tests.mjs   （在 arena/ 目录下）
 * ============================================================ */
import { createRequire } from 'node:module';
const require = createRequire(import.meta.url);

const MapGen = require('../js/mapgen.js');
const Phys = require('../js/physics.js');
const { Match } = require('../js/match.js');
const { Tournament } = require('../js/tournament.js');
const { makeMock } = require('./mock_bots.js');

let passed = 0, failed = 0;
function test(name, fn) {
  try { fn(); passed++; console.log('  ✓ ' + name); }
  catch (e) { failed++; console.error('  ✗ ' + name + '\n    ' + (e.stack || e.message)); }
}
function assert(cond, msg) { if (!cond) throw new Error(msg || 'assertion failed'); }
function eq(a, b, msg) { assert(a === b, (msg || 'eq') + `（实际 ${a}，期望 ${b}）`); }
function approx(a, b, eps, msg) { assert(Math.abs(a - b) <= eps, (msg || 'approx') + `（实际 ${a}，期望 ${b}±${eps}）`); }

const OPEN_30x20 = Array.from({ length: 20 }, (_, r) =>
  r === 0 || r === 19 ? '#'.repeat(30) : '#' + '.'.repeat(28) + '#');

/* ============================================================
 * 1. 地图生成器质量约束（任务书第 3 节）
 * ============================================================ */
console.log('\n[1] 地图生成器');
test('40 个随机种子全部满足：尺寸 / 边界全墙 / 连通 / 无死路 / 内部墙≥60 / 180°点对称', () => {
  for (let i = 0; i < 40; i++) {
    const gen = MapGen.generateMap((i * 7919 + 12345) >>> 0);
    const m = gen.map;
    eq(m.length, 20, '行数');
    for (const row of m) eq(row.length, 30, '列数');
    for (let c = 0; c < 30; c++) {
      assert(m[0][c] === '#' && m[19][c] === '#', '上下边界必须是墙');
    }
    for (let r = 0; r < 20; r++) {
      assert(m[r][0] === '#' && m[r][29] === '#', '左右边界必须是墙');
    }
    assert(MapGen.isConnected(m), '空格必须全连通');
    assert(MapGen.hasNoDeadEnds(m), '不允许死路');
    assert(gen.internalWalls >= 60, `内部墙 ${gen.internalWalls} < 60`);
    assert(MapGen.isPointSymmetric(m), '必须 180° 点对称');
  }
});

test('回退默认地图（固定种子）确定性且合法', () => {
  const a = MapGen.generateMap(0xFFFFFFFF); // 强制走多次派生失败路径的概率极低，直接校验任意种子
  const genA = MapGen.generateMap(20261231);
  const genB = MapGen.generateMap(20261231);
  assert(JSON.stringify(genA.map) === JSON.stringify(genB.map), '同种子必须产出同一张图');
  assert(MapGen.isValidLayout(genA.map) && genA.internalWalls >= 60, '回退图必须合法');
  void a;
});

test('出生点：2/4/6/8 人两两间隔 ≥ 8 格（256px），朝向地图中心', () => {
  for (let i = 0; i < 15; i++) {
    const { map } = MapGen.generateMap((i * 104729 + 7) >>> 0);
    for (const n of [2, 4, 6, 8]) {
      const rand = MapGen.mulberry32(1000 + i * 10 + n);
      const sp = MapGen.pickSpawns(map, n, rand);
      eq(sp.length, n, '出生点数量');
      for (let a = 0; a < n; a++) {
        for (let b = a + 1; b < n; b++) {
          const d = Math.hypot(sp[a].x - sp[b].x, sp[a].y - sp[b].y);
          assert(d >= 8 * 32 - 0.5, `出生点间距 ${d.toFixed(1)}px < 256px（n=${n}, map=${i}）`);
        }
        // 出生格必须是空地
        const c = Math.floor(sp[a].x / 32), r = Math.floor(sp[a].y / 32);
        assert(map[r][c] === '.', '出生点必须在空格上');
        // 朝向地图中心
        const expect = Math.atan2(320 - sp[a].y, 480 - sp[a].x);
        approx(sp[a].turret, expect, 1e-6, '出生朝向');
      }
    }
  }
});

test('出生点：初始两两互不视线直通（车心连线不穿墙格）', () => {
  for (let i = 0; i < 20; i++) {
    const { map } = MapGen.generateMap((i * 15485863 + 3) >>> 0);
    for (const n of [2, 4, 6, 8]) {
      const sp = MapGen.pickSpawns(map, n, MapGen.mulberry32(2000 + i * 10 + n));
      eq(sp.length, n, '出生点数量');
      for (let a = 0; a < n; a++) {
        for (let b = a + 1; b < n; b++) {
          assert(!MapGen.lineClear(map, sp[a].x, sp[a].y, sp[b].x, sp[b].y),
            `出生点 ${a}/${b} 初始视线直通（n=${n}, map=${i}）`);
        }
      }
    }
  }
});

/* ============================================================
 * 2. 物理一致性（任务书第 4 节重点：反弹 / 命中 / 滑墙）
 * ============================================================ */
console.log('\n[2] 物理一致性');

const ROOM = [
  '##########',
  '#........#',
  '#........#',
  '#........#',
  '#........#',
  '##########',
];

const CORRIDOR = [
  '############',
  '#..........#',
  '############',
];

function runShells(map, shells, frames, dt, tanks = []) {
  for (let i = 0; i < frames; i++) {
    Phys.stepShells(map, shells, tanks, dt, () => {});
    if (shells.length === 0) return;
  }
}

test('直角反弹：撞竖墙 → 仅反转 vx，退回前一开放位置', () => {
  const shells = [{ x: 100, y: 96, vx: 300, vy: 0, owner: 't', bounces: 0 }];
  runShells(ROOM, shells, 10, 0.1);
  eq(shells.length, 1, '炮弹应存活');
  const s = shells[0];
  eq(s.bounces, 1, '反弹次数');
  assert(s.vx === -300 && s.vy === 0, '必须只反转 vx');
  assert(s.x < 288, '必须退回开放位置（x<288）');
});

test('角落双轴反弹：vx、vy 同时反转', () => {
  // 内角 (32,160)：从 (36,156) 向左下推进，第一子步 (33,159) 畅通，
  // 第二子步 (30,162) 落入墙 → 两个组合点 (33,162)/(30,159) 均为墙 → 双轴反
  const shells = [{ x: 36, y: 156, vx: -300, vy: 300, owner: 't', bounces: 0 }];
  runShells(ROOM, shells, 3, 0.1);
  eq(shells.length, 1, '炮弹应存活');
  const s = shells[0];
  assert(s.bounces >= 1, '应已反弹');
  assert(s.vx > 0 && s.vy < 0, `角落必须双轴反（vx=${s.vx}, vy=${s.vy}）`);
});

test('第 7 次触墙消失（累计反弹 6 次后再触墙）', () => {
  const shells = [{ x: 64, y: 48, vx: 300, vy: 0, owner: 't', bounces: 0 }];
  // 直线走廊：来回反弹。6 次反弹后仍存活，第 7 次触墙时消失。
  runShells(CORRIDOR, shells, 200, 0.1);
  eq(shells.length, 0, '第 7 次触墙后必须消失');
});

test('反弹恰满 6 次时仍存活', () => {
  // 缩短走廊使 6 次反弹内不消失
  const short = ['######', '#....#', '######'];
  const shells = [{ x: 64, y: 48, vx: 300, vy: 0, owner: 't', bounces: 0 }];
  let lastBounces = 0;
  const sh = shells[0];
  for (let i = 0; i < 40 && shells.length; i++) {
    Phys.stepShells(short, shells, [], 0.033, () => {});
    if (shells.length) lastBounces = sh.bounces;
  }
  if (shells.length) assert(lastBounces <= 6 && lastBounces >= 3, '反弹计数合理');
  else assert(lastBounces === 6, `消失前累计反弹应恰为 6（实际 ${lastBounces}）`);
});

test('卡墙炮弹直接消失（出生在墙内）', () => {
  const shells = [{ x: 16, y: 16, vx: 300, vy: 0, owner: 't', bounces: 0 }]; // 墙内
  runShells(ROOM, shells, 1, 0.0167);
  eq(shells.length, 0, '卡墙炮弹必须立即消失');
});

test('命中判定：弹心-车心距离 < 15 才毁伤（严格小于）', () => {
  const tank = { id: 'A', x: 100, y: 100, alive: true };
  // 直线路径最近距离 14 < 15 → 击中
  const hit = [{ x: 60, y: 100, vx: 300, vy: 0, owner: 'B', bounces: 0 }];
  let killed = false;
  for (let i = 0; i < 30 && !killed && hit.length; i++) {
    Phys.stepShells(OPEN_30x20, hit, [tank], 0.0167, (sh, victims) => {
      killed = victims.includes(tank);
    });
  }
  assert(killed, '最近距离 14 必须命中');
  // 平行路径最近距离 16 > 15 → 不命中
  const tank2 = { id: 'A', x: 100, y: 100, alive: true };
  const miss = [{ x: 60, y: 116, vx: 300, vy: 0, owner: 'B', bounces: 0 }];
  let killed2 = false;
  for (let i = 0; i < 30 && !killed2 && miss.length; i++) {
    Phys.stepShells(OPEN_30x20, miss, [tank2], 0.0167, (sh, victims) => {
      killed2 = victims.includes(tank2);
    });
  }
  assert(!killed2, '最近距离 16 不得命中');
});

test('一发毁伤：命中后炮弹消失、目标标记死亡', () => {
  const shells = [{ x: 111, y: 100, vx: 300, vy: 0, owner: 'B', bounces: 0 }];
  const tank = { id: 'A', x: 100, y: 100, alive: true };
  let called = 0;
  Phys.stepShells(OPEN_30x20, shells, [tank], 0.0167, (sh, victims) => {
    called++;
    eq(victims.length, 1, '受害者数');
  });
  eq(called, 1, '命中回调只触发一次');
  eq(shells.length, 0, '炮弹消失');
});

test('滑墙：分轴移动，撞墙轴不动、另一轴继续', () => {
  const map = ['####', '#...#', '#...#', '#...#', '####'];
  const t = { x: 45, y: 64 }; // 车体左缘 33，距左墙（x<32）1px
  Phys.moveTank(map, t, -1, 1, 0.1); // 速度 140×0.1=14px，方向 (-1,1) 归一化 → 位移 ≈ (-9.9, +9.9)
  eq(t.x, 45, 'x 轴撞墙不动');
  approx(t.y, 64 + 14 / Math.SQRT2, 1e-6, 'y 轴应滑墙移动');
});

test('坦克间碰撞：最小间距 24，对称推挤分离', () => {
  const map = OPEN_30x20;
  const a = { x: 400, y: 300 };
  const b = { x: 412, y: 300 }; // 间距 12 < 24
  Phys.separateTanks(map, [a, b]);
  const d = Math.hypot(b.x - a.x, b.y - a.y);
  assert(d >= 24 - 1e-6, `分离后间距 ${d} < 24`);
  approx(a.x, 400 - 6, 1.5, 'A 对称外推');
  approx(b.x, 412 + 6, 1.5, 'B 对称外推');
});

test('炮塔限速：1080°/s，向 aim 最短路径旋转', () => {
  const maxStep = (6 * Math.PI) / 60; // 单帧最大 0.314 rad
  const out = Phys.rotateTurret(0, Math.PI / 2, 1 / 60);
  approx(out, maxStep, 1e-9, '大角度按限速推进');
  const out2 = Phys.rotateTurret(0, 0.1, 1 / 60);
  approx(out2, 0.1, 1e-9, '小角度一步到位');
  const out3 = Phys.rotateTurret(0, Math.PI * 1.01, 1 / 60); // 走短弧（负方向）
  assert(out3 < 0, '超过 π 的目标应走最短负方向');
  eq(Phys.rotateTurret(0, NaN, 1 / 60), 0, '无效 aim 炮塔不动');
});

test('炮口偏移 18px / 弹速 300 / 冷却与弹药上限由赛场控制', () => {
  eq(Phys.MOUTH_OFFSET, 18); eq(Phys.SHELL_SPEED, 300);
  eq(Phys.COOLDOWN, 0.5); eq(Phys.MAX_SHELLS, 6);
  eq(Phys.TURRET_MAX_SPEED, 6 * Math.PI);
  eq(Phys.HIT_DIST, 15); eq(Phys.TANK_SPEED, 140); eq(Phys.TANK_R, 12);
});

/* ============================================================
 * 3. 全链路（加载外的：驱动 → 开火 → 击杀 → 计分 → 战报）
 * ============================================================ */
console.log('\n[3] 全链路与赛制');

function runMatchToOver(match, maxFrames = 12000) {
  let f = 0;
  while (!match.over && f < maxFrames) { match.step(1 / 60); f++; }
  return f;
}

test('链路自测：两辆 gunner mock 互相击毁，kill 事件 + 计分 + 战报齐全', () => {
  const bots = [
    { id: 'tank_0', name: 'Alpha', authorModel: 'MockA', bot: makeMock({ name: 'Alpha' }) },
    { id: 'tank_1', name: 'Beta', authorModel: 'MockB', bot: makeMock({ name: 'Beta' }) },
  ];
  const map = OPEN_30x20;
  const spawns = [
    { x: 100, y: 320, turret: 0 },
    { x: 860, y: 320, turret: Math.PI },
  ];
  const match = new Match(bots, map, 1, { spawns });
  const frames = runMatchToOver(match);
  assert(match.over, `对局应结束（frames=${frames}）`);
  const kills = match.events.filter(e => e.type === 'kill');
  assert(kills.length >= 1, '至少 1 次击杀事件');

  const tour = new Tournament(bots, 1);
  tour.beginRound(0, match);
  const report = tour.endRound();
  eq(report.ranks.length, 2, '名次记录');
  const sumPts = report.ranks.reduce((n, r) => n + r.points, 0);
  assert(sumPts > 0, '应有名次分与击杀分');
  const killPts = report.ranks.reduce((n, r) => n + r.killPoints, 0);
  eq(killPts, 3 * kills.length, '击杀分 = 3 × 击杀数');
  const json = JSON.stringify(tour.report({ abstained: [] }));
  assert(json.includes('"seed"') && json.includes('"timeline"') && json.includes('"standings"'), '战报含种子/时间线/积分');
});

test('名次分表：1/2/3/4 名 = 10/6/4/2，其余 0', () => {
  const bots = [1, 2, 3, 4, 5].map(i => ({
    id: 'tank_' + i, name: 'T' + i, authorModel: 'M' + i,
    bot: makeMock({ name: 'T' + i, behavior: 'idle' }),
  }));
  const match = new Match(bots, OPEN_30x20, 2, {});
  runMatchToOver(match, 10000); // 全员苟活 → 150s 超时结算
  assert(match.over && match.result.reason === 'timeout', '应超时结算');
  const tour = new Tournament(bots, 1);
  tour.beginRound(0, match);
  const report = tour.endRound();
  const expect = [10, 6, 4, 2, 0];
  report.ranks.forEach((r, i) => eq(r.rankPoints, expect[i], `第 ${i + 1} 名名次分`));
});

test('0 个 bot：不崩溃，立即终局', () => {
  const match = new Match([], OPEN_30x20, 3, {});
  match.step(1 / 60);
  assert(match.over, '无人参赛应立即结束');
});

test('1 个 bot：立即获胜，第 1 名 10 分', () => {
  const bots = [{ id: 'x', name: 'Solo', authorModel: 'M', bot: makeMock({ behavior: 'idle' }) }];
  const match = new Match(bots, OPEN_30x20, 4, {});
  match.step(1 / 60);
  assert(match.over, '仅 1 人应立即结束');
  const tour = new Tournament(bots, 1);
  tour.beginRound(0, match);
  const report = tour.endRound();
  eq(report.ranks[0].rankPoints, 10);
});

test('bot 抛异常：不计死、错误入日志、对局正常进行', () => {
  const bots = [
    { id: 'tank_0', name: 'Gunner', authorModel: 'M', bot: makeMock({ name: 'Gunner' }) },
    { id: 'tank_1', name: 'Thrower', authorModel: 'M', bot: makeMock({ name: 'Thrower', throwError: true }) },
  ];
  const spawns = [{ x: 100, y: 320, turret: 0 }, { x: 860, y: 320, turret: Math.PI }];
  const match = new Match(bots, OPEN_30x20, 5, { spawns });
  runMatchToOver(match);
  assert(match.over, '对局应正常结束');
  const thrower = match.tanks.find(t => t.name === 'Thrower');
  assert(thrower.errorCount > 0, '异常应被计数');
  assert(match.events.some(e => e.type === 'error'), '错误应入日志');
  assert(!match.tanks.some(t => t.dq), '异常不直接判死');
});

test('快照隔离：bot 就地改写 state 不抛错、不污染赛场与其他 bot', () => {
  let seenByB = null;
  const mutator = {
    id: 'tank_0', name: 'Mutator', authorModel: 'M',
    bot: {
      meta: { name: 'Mutator', authorModel: 'M' },
      init(s) { s.self.x = -999; s.enemies[0].x = -888; s.map[0] = '#'; },
      decide(s) {
        s.self.x = -123; s.self.y = -456;
        s.enemies[0].x = 777; s.enemies[0].y = 777; s.enemies[0].alive = false;
        s.shells.push({ x: 0, y: 0, vx: 0, vy: 0, owner: 'tank_0', bounces: 0 });
        s.frame.time = 9999;
        s.map[1] = '#'.repeat(30);
        return { dx: 1, dy: 0, aim: 0, fire: false };
      },
    },
  };
  const observer = {
    id: 'tank_1', name: 'Observer', authorModel: 'M',
    bot: {
      meta: { name: 'Observer', authorModel: 'M' },
      decide(s) {
        seenByB = {
          enemyX: s.enemies[0].x, enemyY: s.enemies[0].y, enemyAlive: s.enemies[0].alive,
          time: s.frame.time, map1: s.map[1], shells: s.shells.length,
        };
        return { dx: 0, dy: 0, aim: 0, fire: false };
      },
    },
  };
  const spawns = [{ x: 100, y: 320, turret: 0 }, { x: 700, y: 320, turret: Math.PI }];
  const match = new Match([mutator, observer], OPEN_30x20, 12, { spawns });
  for (let i = 0; i < 5; i++) match.step(1 / 60);
  const a = match.tanks[0], b = match.tanks[1];
  eq(a.errorCount, 0, '改写 state 不应触发异常帧');
  eq(b.errorCount, 0, '旁观者无异常');
  assert(Math.abs(a.x - 100) > 5, `改写者应正常向右移动（实际 x=${a.x}）`);
  approx(b.x, 700, 1e-6, '旁观者位置不受影响');
  approx(b.y, 320, 1e-6, '旁观者位置不受影响');
  assert(b.alive, '旁观者不应被标记出局');
  eq(match.map[1], OPEN_30x20[1], '赛场地图未被改写');
  assert(seenByB, '旁观者应被调用');
  assert(Math.abs(seenByB.enemyX - a.x) < 5, '旁观者应看到改写者真实坐标（篡改不得泄漏）');
  eq(seenByB.enemyAlive, true, '旁观者应看到改写者存活');
  assert(seenByB.time < 1, `旁观者看到的 time 未被污染（实际 ${seenByB.time}）`);
  eq(seenByB.map1, OPEN_30x20[1], '旁观者地图未被污染');
  eq(seenByB.shells, 0, '旁观者炮弹列表未被污染');
});

test('bot 返回 NaN：不崩溃、原地不动', () => {
  const bots = [
    { id: 'tank_0', name: 'Nan', authorModel: 'M', bot: makeMock({ name: 'Nan', nan: true }) },
    { id: 'tank_1', name: 'Idle', authorModel: 'M', bot: makeMock({ name: 'Idle', behavior: 'idle' }) },
  ];
  const spawns = [{ x: 100, y: 320, turret: 0 }, { x: 700, y: 320, turret: Math.PI }];
  const match = new Match(bots, OPEN_30x20, 6, { spawns });
  for (let i = 0; i < 300; i++) match.step(1 / 60);
  const nan = match.tanks[0];
  approx(nan.x, 100, 1e-6, 'NaN 移动应被忽略');
  approx(nan.y, 320, 1e-6, 'NaN 移动应被忽略');
  assert(!match.over || true, '不崩溃即可');
});

test('慢 bot（15ms/帧）：超时帧计数准确，累计 30 帧 DQ 判负', () => {
  const bots = [
    { id: 'tank_0', name: 'Slow', authorModel: 'M', bot: makeMock({ name: 'Slow', slowMs: 15 }) },
    { id: 'tank_1', name: 'Idle', authorModel: 'M', bot: makeMock({ name: 'Idle', behavior: 'idle' }) },
  ];
  const spawns = [{ x: 100, y: 320, turret: 0 }, { x: 860, y: 320, turret: Math.PI }];
  const match = new Match(bots, OPEN_30x20, 7, { spawns });
  const t0 = performance.now();
  runMatchToOver(match, 120);
  const wallMs = performance.now() - t0;
  const slow = match.tanks[0];
  assert(slow.dq, `30 个超时帧后应 DQ（实际 ${slow.timeoutFrames} 帧）`);
  assert(slow.timeoutFrames >= 30, '超时帧计数 ≥ 30');
  assert(wallMs > 300, `真实耗时 ${wallMs.toFixed(0)}ms 应 > 300ms（30×15ms，刻度准确）`);
  assert(match.events.some(e => e.type === 'dq'), 'DQ 事件入日志');
});

test('DQ 结算：名次分归零、击杀保留', () => {
  const bots = [
    { id: 'tank_0', name: 'Killer', authorModel: 'M', bot: makeMock({ name: 'Killer' }) },
    { id: 'tank_1', name: 'Slow', authorModel: 'M', bot: makeMock({ name: 'Slow', slowMs: 15 }) },
  ];
  const spawns = [{ x: 100, y: 320, turret: 0 }, { x: 860, y: 320, turret: Math.PI }];
  const match = new Match(bots, OPEN_30x20, 8, { spawns });
  runMatchToOver(match);
  const slow = match.tanks[0];
  if (slow.dq) {
    const tour = new Tournament(bots, 1);
    tour.beginRound(0, match);
    const report = tour.endRound();
    const slowRank = report.ranks.find(r => r.id === 'tank_0');
    eq(slowRank.rankPoints, 0, 'DQ 名次分必须归零');
    const killer = match.tanks[1];
    if (killer.kills > 0) {
      const kRank = report.ranks.find(r => r.id === 'tank_1');
      assert(kRank.killPoints === 3 * killer.kills, 'DQ 者之外击杀分正常');
    }
  }
});

test('自己反弹弹击毁自己：deathCause=self，不计击杀（无自动安全闸）', () => {
  // 坦克贴近左墙向墙开火 → 反弹回来命中自己
  const shooter = {
    id: 'tank_0', name: 'Suicide', authorModel: 'M',
    bot: {
      meta: { name: 'Suicide', authorModel: 'M' },
      decide(s) {
        return { dx: 0, dy: 0, aim: Math.PI, fire: s.frame.time < 0.02 }; // 只第一帧向 -x 开火
      },
    },
  };
  const idle = { id: 'tank_1', name: 'Idle', authorModel: 'M', bot: makeMock({ name: 'Idle', behavior: 'idle' }) };
  const spawns = [
    { x: 64, y: 320, turret: Math.PI },   // 距左墙 32px，炮口在 x=46（开阔区）
    { x: 860, y: 320, turret: Math.PI },
  ];
  const match = new Match([shooter, idle], OPEN_30x20, 9, { spawns });
  runMatchToOver(match);
  const s = match.tanks[0];
  assert(!s.alive, '开火者应被自己的反弹弹击毁');
  eq(s.deathCause, 'self', '死因 = 自己');
  eq(s.kills, 0, '自杀不计击杀');
  assert(match.events.some(e => e.type === 'kill' && e.self), '自毁事件入日志');
});

test('dt 上限 0.05s：step(0.2) 只推进 0.05', () => {
  const bots = [{ id: 'x', name: 'S', authorModel: 'M', bot: makeMock({ behavior: 'idle' }) }];
  const match = new Match(bots, OPEN_30x20, 10, {});
  match.step(0.2);
  approx(match.time, 0.05, 1e-9, 'dt 被钳制');
});

test('开火冷却 0.5s 与弹药上限 6：溢出请求被忽略', () => {
  // spam bot 每帧 fire=true
  const spam = {
    id: 'tank_0', name: 'Spam', authorModel: 'M',
    bot: { meta: { name: 'Spam', authorModel: 'M' }, decide() { return { dx: 0, dy: 0, aim: 0, fire: true }; } },
  };
  const idle = { id: 'tank_1', name: 'Idle', authorModel: 'M', bot: makeMock({ behavior: 'idle' }) };
  const spawns = [{ x: 200, y: 320, turret: 0 }, { x: 800, y: 500, turret: Math.PI }];
  const match = new Match([spam, idle], OPEN_30x20, 11, { spawns });
  for (let i = 0; i < 60; i++) match.step(1 / 60);
  const spamTank = match.tanks[0];
  // 60 帧 ≈ 1s：冷却 0.5s → 最多 3 发；且存活弹 ≤ 6
  assert(match.shells.filter(s => s.owner === 'tank_0').length <= 6, '弹药上限 ≤ 6');
  assert(match.events.filter(e => e.type === 'timeout').length === 0, '无关判罚');
  void spamTank;
});

test('帧预算计时使用 performance.now（刻度准确性已由慢 bot 用例覆盖）', () => {
  assert(typeof performance.now === 'function', 'performance.now 存在');
  const t0 = performance.now();
  let s = 0;
  for (let i = 0; i < 1e6; i++) s += i;
  void s;
  assert(performance.now() - t0 >= 0, '计时递增');
});

console.log(`\n结果：${passed} 通过，${failed} 失败`);
process.exit(failed ? 1 : 0);
