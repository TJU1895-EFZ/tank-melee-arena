/* ============================================================
 * 赛场模块 1/6：地图生成器
 * 规格来源：ARENA_TASK.md 第 3 节 / BOT_BRIEF.md 2.2（公开契约）
 *  - 30 列 × 20 行，格子 32px，逻辑世界 960×640 px，'#'=墙 '.'=空
 *  - 边界一圈全墙；所有空格全连通；无死路（每个空格 ≥2 个空格邻居）
 *  - 内部墙（非边界墙格）≥ 60
 *  - 180° 点对称（公平性）
 *  - 生成失败重试若干次后回退到固定种子生成的默认对称地图（确定性）
 *  - 出生点：边缘区采样，两两间隔尽量 ≥8 格，且初始互不视线直通（硬约束）
 * ============================================================ */
(function (global) {
  'use strict';

  const COLS = 30;
  const ROWS = 20;
  const CELL = 32;

  /* ---------- 确定性 PRNG（mulberry32） ---------- */
  function mulberry32(seed) {
    let a = seed >>> 0;
    return function () {
      a |= 0; a = (a + 0x6D2B79F5) | 0;
      let t = Math.imul(a ^ (a >>> 15), 1 | a);
      t = (t + Math.imul(t ^ (t >>> 7), 61 | t)) ^ t;
      return ((t ^ (t >>> 14)) >>> 0) / 4294967296;
    };
  }

  /* ---------- 基础工具 ---------- */
  function blankMap() {
    const rows = [];
    for (let r = 0; r < ROWS; r++) {
      rows.push(r === 0 || r === ROWS - 1
        ? '#'.repeat(COLS)
        : '#' + '.'.repeat(COLS - 2) + '#');
    }
    return rows;
  }

  function isWallCell(map, c, r) {
    if (r < 0 || r >= map.length) return true;
    const row = map[r];
    if (c < 0 || c >= row.length) return true;
    return row.charCodeAt(c) === 35; // '#'
  }

  function setCell(map, c, r, ch) {
    map[r] = map[r].slice(0, c) + ch + map[r].slice(c + 1);
  }

  function openNeighborCount(map, c, r) {
    let n = 0;
    if (!isWallCell(map, c + 1, r)) n++;
    if (!isWallCell(map, c - 1, r)) n++;
    if (!isWallCell(map, c, r + 1)) n++;
    if (!isWallCell(map, c, r - 1)) n++;
    return n;
  }

  /* 所有空格全连通（BFS 洪水填充） */
  function isConnected(map) {
    let start = null;
    let total = 0;
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        if (!isWallCell(map, c, r)) { total++; if (!start) start = [c, r]; }
      }
    }
    if (!start) return false;
    const seen = new Set([start[0] + ',' + start[1]]);
    const queue = [start];
    while (queue.length) {
      const [c, r] = queue.pop();
      const nb = [[c + 1, r], [c - 1, r], [c, r + 1], [c, r - 1]];
      for (const [nc, nr] of nb) {
        if (isWallCell(map, nc, nr)) continue;
        const key = nc + ',' + nr;
        if (!seen.has(key)) { seen.add(key); queue.push([nc, nr]); }
      }
    }
    return seen.size === total;
  }

  /* 无死路：每个空格至少 2 个空格邻居 */
  function hasNoDeadEnds(map) {
    for (let r = 1; r < ROWS - 1; r++) {
      for (let c = 1; c < COLS - 1; c++) {
        if (!isWallCell(map, c, r) && openNeighborCount(map, c, r) < 2) return false;
      }
    }
    return true;
  }

  function isValidLayout(map) {
    return isConnected(map) && hasNoDeadEnds(map);
  }

  /* 内部墙 = 不在边界一圈上的墙格数量（审计口径见 README） */
  function countInternalWalls(map) {
    let n = 0;
    for (let r = 1; r < ROWS - 1; r++) {
      for (let c = 1; c < COLS - 1; c++) {
        if (map[r][c] === '#') n++;
      }
    }
    return n;
  }

  /* 180° 点对称校验 */
  function isPointSymmetric(map) {
    for (let r = 0; r < ROWS; r++) {
      for (let c = 0; c < COLS; c++) {
        if (map[r][c] !== map[ROWS - 1 - r][COLS - 1 - c]) return false;
      }
    }
    return true;
  }

  /* ---------- 生成算法 ----------
   * 从全空地图出发，按 180° 点对称成对投放内部墙；
   * 每放一对就全量校验（连通 + 无死路），不合法则回退该对。
   * 目标内部墙数 96（远高于规格下限 60）。
   */
  function tryGenerate(seed, targetWalls) {
    const rand = mulberry32(seed >>> 0);
    const map = blankMap();

    // 候选半区（COLS=30 为偶数，无自对称格；(c,r) 与 (29-c,19-r) 成对）
    const cands = [];
    for (let c = 1; c <= COLS / 2 - 1; c++) {
      for (let r = 1; r <= ROWS - 2; r++) cands.push([c, r]);
    }
    for (let i = cands.length - 1; i > 0; i--) {
      const j = (rand() * (i + 1)) | 0;
      const t = cands[i]; cands[i] = cands[j]; cands[j] = t;
    }

    let walls = 0;
    for (const [c, r] of cands) {
      if (walls >= targetWalls) break;
      const mc = COLS - 1 - c, mr = ROWS - 1 - r;
      setCell(map, c, r, '#');
      setCell(map, mc, mr, '#');
      if (!isValidLayout(map)) {
        setCell(map, c, r, '.');
        setCell(map, mc, mr, '.');
      } else {
        walls += 2;
      }
    }

    if (isValidLayout(map) && walls >= 60 && isPointSymmetric(map)) {
      return { map, walls };
    }
    return null;
  }

  /* 对外入口：generateMap(seed) → { map, seed, internalWalls, fallback }
   * 首选指定种子；连续失败则换派生种子重试；全部失败回退
   * 固定种子序列生成的默认地图（确定性，每次运行得到同一张）。
   */
  function generateMap(seed) {
    for (let attempt = 0; attempt < 8; attempt++) {
      const s = ((seed >>> 0) + attempt * 0x9E3779B9) >>> 0;
      const res = tryGenerate(s, 96);
      if (res) return { map: res.map, seed: s, internalWalls: res.walls, fallback: false };
    }
    for (let s = 20261231; s < 20261231 + 1000; s++) {
      const res = tryGenerate(s, 96);
      if (res) return { map: res.map, seed: s, internalWalls: res.walls, fallback: true };
    }
    throw new Error('地图生成失败：连回退种子也未产出合法地图（不应发生）');
  }

  /* ---------- 视线判定（出生点用） ----------
   * 车心连线视线直通 = 两车心之间的线段不穿过任何墙格。
   * 用网格步进（DDA）逐格检查；恰好擦过格角时两侧邻格都检查（保守判定，
   * 与先查 A→B 还是 B→A 无关）。
   */
  function lineClear(map, x1, y1, x2, y2) {
    let cx = Math.floor(x1 / CELL), cy = Math.floor(y1 / CELL);
    const ex = Math.floor(x2 / CELL), ey = Math.floor(y2 / CELL);
    if (isWallCell(map, cx, cy) || isWallCell(map, ex, ey)) return false;
    const dx = x2 - x1, dy = y2 - y1;
    const stepX = dx > 0 ? 1 : (dx < 0 ? -1 : 0);
    const stepY = dy > 0 ? 1 : (dy < 0 ? -1 : 0);
    const tDX = dx !== 0 ? Math.abs(CELL / dx) : Infinity;
    const tDY = dy !== 0 ? Math.abs(CELL / dy) : Infinity;
    let tMX = dx !== 0 ? (((dx > 0 ? cx + 1 : cx) * CELL) - x1) / dx : Infinity;
    let tMY = dy !== 0 ? (((dy > 0 ? cy + 1 : cy) * CELL) - y1) / dy : Infinity;
    const EPS = 1e-9;
    let guard = 0;
    while ((cx !== ex || cy !== ey) && ++guard < 4 * (COLS + ROWS)) {
      if (tMX < tMY - EPS) { cx += stepX; tMX += tDX; }
      else if (tMY < tMX - EPS) { cy += stepY; tMY += tDY; }
      else {
        if (isWallCell(map, cx + stepX, cy) || isWallCell(map, cx, cy + stepY)) return false;
        cx += stepX; cy += stepY; tMX += tDX; tMY += tDY;
      }
      if (isWallCell(map, cx, cy)) return false;
    }
    return true;
  }

  /* ---------- 出生点 ----------
   * 候选：地图边缘区（到边界的环距 ≤ 3 的空格）。
   * 硬约束：任意两辆出生即互不视线直通（BOT_BRIEF.md 2.2 的公开承诺；
   *         以车心连线不穿墙格为准，距离放宽时视线约束不放宽）。
   * 软约束：两两间隔 ≥ 8 格（256px），极端情况逐级放宽到 3 格。
   * 做法：洗牌候选 → 随机起点 + 最远点采样（只在"对其他已选点均无视线"的
   * 候选里挑间隔最远的）；一轮凑不齐就换洗牌重来；边缘区仍不够则放宽到
   * 全部空格。出生朝向指向地图中心。
   */
  function pickSpawns(map, n, rand) {
    if (!rand) rand = mulberry32(0xC0FFEE);
    const cx = (COLS * CELL) / 2, cy = (ROWS * CELL) / 2;
    const centerOf = (cell) => cell * CELL + CELL / 2;

    function edgePool() {
      const pool = [];
      for (let r = 1; r < ROWS - 1; r++) {
        for (let c = 1; c < COLS - 1; c++) {
          if (map[r][c] === '.' && Math.min(c, COLS - 1 - c, r, ROWS - 1 - r) <= 3) pool.push([c, r]);
        }
      }
      return pool;
    }
    function allOpenPool() {
      const pool = [];
      for (let r = 1; r < ROWS - 1; r++) {
        for (let c = 1; c < COLS - 1; c++) if (map[r][c] === '.') pool.push([c, r]);
      }
      return pool;
    }
    function seesPicked(picked, cell) {
      const x = centerOf(cell[0]), y = centerOf(cell[1]);
      for (const p of picked) {
        if (lineClear(map, x, y, centerOf(p[0]), centerOf(p[1]))) return true;
      }
      return false;
    }
    /* 单轮尝试：洗牌后随机起点 + 最远点采样（只在"对其余已选点均无视线"的候选里
     * 挑间隔最远的）；在给定间隔目标下凑不齐 n 个则返回 null（换洗牌重来）。
     */
    function attempt(pool, gapTarget) {
      for (let i = pool.length - 1; i > 0; i--) {
        const j = (rand() * (i + 1)) | 0;
        const t = pool[i]; pool[i] = pool[j]; pool[j] = t;
      }
      if (!pool.length) return n === 0 ? [] : null;
      const picked = [pool[0]];
      while (picked.length < n) {
        let best = null, bestD = -1;
        for (const cell of pool) {
          let dmin = Infinity, same = false;
          for (const p of picked) {
            if (p[0] === cell[0] && p[1] === cell[1]) { same = true; break; }
            const d = Math.hypot(cell[0] - p[0], cell[1] - p[1]);
            if (d < dmin) dmin = d;
          }
          if (same || dmin < gapTarget) continue;
          if (seesPicked(picked, cell)) continue;
          if (dmin > bestD) { bestD = dmin; best = cell; }
        }
        if (!best) return null;
        picked.push(best);
      }
      return picked;
    }
    // 先按间隔 ≥8 格多轮尝试；凑不齐才逐级放宽（7.5 → 3），每级再试几轮
    function search(pool) {
      for (let t = 0; t < 24; t++) {
        const r = attempt(pool, 8);
        if (r) return r;
      }
      for (let gap = 7.5; gap >= 3; gap -= 0.5) {
        for (let t = 0; t < 4; t++) {
          const r = attempt(pool, gap);
          if (r) return r;
        }
      }
      return null;
    }

    let picked = search(edgePool());
    if (!picked) picked = search(allOpenPool());
    if (!picked) { // 理论上不可达：兜底退回纯最远点采样（不保证视线）
      const pool = edgePool();
      picked = pool.slice(0, Math.min(n, pool.length));
    }

    return picked.map(([c, r]) => {
      const x = c * CELL + CELL / 2, y = r * CELL + CELL / 2;
      return { x, y, turret: Math.atan2(cy - y, cx - x) };
    });
  }

  const API = {
    COLS, ROWS, CELL,
    mulberry32, generateMap, pickSpawns, lineClear,
    isWallCell, isConnected, hasNoDeadEnds,
    countInternalWalls, isPointSymmetric, isValidLayout,
  };

  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  else global.ArenaMap = API;
})(typeof globalThis !== 'undefined' ? globalThis : this);
