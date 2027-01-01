/* ============================================================
 * 赛场模块 2/6：物理模拟
 * 规格来源：ARENA_TASK.md 第 4 节 / BOT_BRIEF.md 第 3 节（公开契约，逐条一致）
 *
 * 逻辑坐标系：x 向右、y 向下；角度弧度制，0=+x，π/2=+y（屏幕下方）。
 *
 *  | 格子 32px | 坦克半径 12 / 速度 140 | 圆vs墙 分轴滑墙 |
 *  | 坦克间距 24，对称推挤，推不进墙该侧不动 |
 *  | 炮口偏移 18 | 炮弹半径 3 / 速度 300，3px 子步 |
 *  | 命中：弹心-车心距离 < 15（严格小于），一发毁伤 |
 *  | 反弹：镜面 ≤6 次，第 7 次触墙消失；轴判定用
 *    (前一位置x, 当前位置y) / (当前位置x, 前一位置y) 组合点；
 *    角落双反；退回前一开放位置；卡墙直接消失 |
 *  | 冷却 0.5s | 自己名下存活弹 ≤6，超限开火忽略 |
 *  | 炮塔 ≤ 6π rad/s（1080°/s）限速转向 |
 *  无自动安全闸：炮弹可击中包括主人在内的任何坦克。
 * ============================================================ */
(function (global) {
  'use strict';

  const CELL = 32;
  const TANK_R = 12;
  const TANK_SPEED = 140;
  const MOUTH_OFFSET = 18;
  const SHELL_R = 3;
  const SHELL_SPEED = 300;
  const HIT_DIST = 15;            // 严格小于（12 + 3）
  const MAX_BOUNCES = 6;          // 累计反弹上限，第 7 次触墙消失
  const COOLDOWN = 0.5;
  const MAX_SHELLS = 6;           // 自己名下同时存活炮弹上限
  const TURRET_MAX_SPEED = 6 * Math.PI; // 1080°/s
  const TANK_MIN_GAP = 24;        // 坦克间最小间距（不可重叠）

  /* ---------- 墙格查询 ---------- */
  function isWallCell(map, c, r) {
    if (r < 0 || r >= map.length) return true;
    const row = map[r];
    if (c < 0 || c >= row.length) return true;
    return row.charCodeAt(c) === 35; // '#'
  }

  /* 像素点所在格是否为墙（弹心进入墙格的判定口径） */
  function isWallAt(map, x, y) {
    return isWallCell(map, Math.floor(x / CELL), Math.floor(y / CELL));
  }

  /* 圆 vs 墙格：对包围盒覆盖到的每个墙格取矩形最近点，距离 < r 即碰撞 */
  function circleHitsWall(map, x, y, r) {
    const minC = Math.floor((x - r) / CELL), maxC = Math.floor((x + r) / CELL);
    const minR = Math.floor((y - r) / CELL), maxR = Math.floor((y + r) / CELL);
    for (let cr = minR; cr <= maxR; cr++) {
      for (let cc = minC; cc <= maxC; cc++) {
        if (!isWallCell(map, cc, cr)) continue;
        const rx0 = cc * CELL, ry0 = cr * CELL;
        const qx = x < rx0 ? rx0 : (x > rx0 + CELL ? rx0 + CELL : x);
        const qy = y < ry0 ? ry0 : (y > ry0 + CELL ? ry0 + CELL : y);
        const dx = x - qx, dy = y - qy;
        if (dx * dx + dy * dy < r * r) return true;
      }
    }
    return false;
  }

  /* ---------- 坦克移动：分轴滑墙（先 x 后 y，撞墙该轴不动） ---------- */
  function moveTank(map, tank, dx, dy, dt) {
    if (!isFinite(dx) || !isFinite(dy)) return;
    const len = Math.hypot(dx, dy);
    if (len <= 1e-9) return;
    const scale = (TANK_SPEED * dt) / len;
    const mx = dx * scale, my = dy * scale;
    if (mx !== 0 && !circleHitsWall(map, tank.x + mx, tank.y, TANK_R)) tank.x += mx;
    if (my !== 0 && !circleHitsWall(map, tank.x, tank.y + my, TANK_R)) tank.y += my;
  }

  /* ---------- 坦克间碰撞：圆 vs 圆，最小间距 24，对称推挤 ----------
   * 推不进墙（或推不动）的那一侧保持不动；多轮迭代收敛。
   */
  function tryPush(map, tank, mx, my) {
    if (mx === 0 && my === 0) return false;
    let moved = false;
    if (mx !== 0 && !circleHitsWall(map, tank.x + mx, tank.y, TANK_R)) { tank.x += mx; moved = true; }
    if (my !== 0 && !circleHitsWall(map, tank.x, tank.y + my, TANK_R)) { tank.y += my; moved = true; }
    return moved;
  }

  function separateTanks(map, tanks) {
    for (let iter = 0; iter < 4; iter++) {
      let moved = false;
      for (let i = 0; i < tanks.length; i++) {
        for (let j = i + 1; j < tanks.length; j++) {
          const a = tanks[i], b = tanks[j];
          let dx = b.x - a.x, dy = b.y - a.y;
          let d = Math.hypot(dx, dy);
          if (d >= TANK_MIN_GAP) continue;
          if (d < 1e-9) { dx = 1; dy = 0; d = 1; } // 完全重合：沿 +x 拆开
          const overlap = (TANK_MIN_GAP - d) / 2;
          const nx = dx / d, ny = dy / d;
          if (tryPush(map, a, -nx * overlap, -ny * overlap)) moved = true;
          if (tryPush(map, b, nx * overlap, ny * overlap)) moved = true;
        }
      }
      if (!moved) break;
    }
  }

  /* ---------- 炮塔：向 aim 限速旋转（最短角路径） ---------- */
  function normalizeAngle(a) {
    a = a % (2 * Math.PI);
    if (a > Math.PI) a -= 2 * Math.PI;
    if (a < -Math.PI) a += 2 * Math.PI;
    return a;
  }

  function rotateTurret(cur, aim, dt) {
    if (!isFinite(aim)) return cur; // 无效 aim：炮塔不动
    const diff = normalizeAngle(aim - cur);
    const maxStep = TURRET_MAX_SPEED * dt;
    const step = diff > maxStep ? maxStep : (diff < -maxStep ? -maxStep : diff);
    return normalizeAngle(cur + step);
  }

  /* ---------- 开火（无自动安全闸） ----------
   * 由赛场先检查冷却与弹药上限，再调用本函数出膛。
   * 炮口 = 车心 + 炮塔方向 × 18px。
   */
  function spawnShell(shells, tank) {
    const c = Math.cos(tank.turret), s = Math.sin(tank.turret);
    shells.push({
      x: tank.x + c * MOUTH_OFFSET,
      y: tank.y + s * MOUTH_OFFSET,
      vx: c * SHELL_SPEED,
      vy: s * SHELL_SPEED,
      owner: tank.id,
      bounces: 0,
    });
  }

  /* ---------- 炮弹推进（3px 子步） ----------
   * 每子步顺序：① 坦克命中判定（严格 < 15，可多杀同帧成立）→ ② 墙反弹。
   * 反弹轴判定（与契约逐字一致）：
   *   x 畅通 = (前一位置x, 当前位置y) 组合点不是墙 → 反 vx；
   *   否则 y 畅通 = (当前位置x, 前一位置y) 组合点不是墙 → 反 vy；
   *   否则（角落）双轴同时反；
   *   反弹后退回前一开放位置；退回后仍在墙内（卡墙）→ 直接消失。
   * 累计反弹 ≥6 后再触墙 → 消失（第 7 次触墙）。
   */
  function stepShells(map, shells, aliveTanks, dt, onHit) {
    const dist = SHELL_SPEED * dt;
    const n = Math.max(1, Math.ceil(dist / 3)); // 每子步 ≤ 3px
    const sub = dist / n;

    for (let si = shells.length - 1; si >= 0; si--) {
      const sh = shells[si];
      let dead = false;

      for (let k = 0; k < n && !dead; k++) {
        const px = sh.x, py = sh.y;
        const ux = sh.vx / SHELL_SPEED, uy = sh.vy / SHELL_SPEED;
        sh.x += ux * sub;
        sh.y += uy * sub;

        // ① 坦克命中（含发射者本人——没有安全闸）
        const victims = [];
        for (const t of aliveTanks) {
          if (!t.alive) continue;
          const dx = sh.x - t.x, dy = sh.y - t.y;
          if (dx * dx + dy * dy < HIT_DIST * HIT_DIST) victims.push(t);
        }
        if (victims.length > 0) {
          onHit(sh, victims);
          dead = true;
          break;
        }

        // ② 墙
        if (isWallAt(map, sh.x, sh.y)) {
          if (sh.bounces >= MAX_BOUNCES) { dead = true; break; } // 第 7 次触墙消失
          const xOpen = !isWallAt(map, px, sh.y);
          const yOpen = !isWallAt(map, sh.x, py);
          if (xOpen) { sh.vx = -sh.vx; sh.bounces++; }
          else if (yOpen) { sh.vy = -sh.vy; sh.bounces++; }
          else { sh.vx = -sh.vx; sh.vy = -sh.vy; sh.bounces++; }
          sh.x = px; sh.y = py; // 退回前一开放位置
          if (isWallAt(map, sh.x, sh.y)) { dead = true; break; } // 卡墙消失
        }
      }

      if (dead) {
        const idx = shells.indexOf(sh);
        if (idx >= 0) shells.splice(idx, 1);
      }
    }
  }

  const API = {
    CELL, TANK_R, TANK_SPEED, MOUTH_OFFSET, SHELL_R, SHELL_SPEED,
    HIT_DIST, MAX_BOUNCES, COOLDOWN, MAX_SHELLS,
    TURRET_MAX_SPEED, TANK_MIN_GAP,
    isWallCell, isWallAt, circleHitsWall,
    moveTank, separateTanks, rotateTurret, spawnShell, stepShells,
    normalizeAngle,
  };

  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  else global.ArenaPhys = API;
})(typeof globalThis !== 'undefined' ? globalThis : this);
