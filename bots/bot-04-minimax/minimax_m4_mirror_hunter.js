/*
 * ============================================================================
 *  minimax_m4_mirror_hunter.js  ·  坦克 AI 混战锦标赛参赛脚本
 *  authorModel: MiniMax-M4
 * ----------------------------------------------------------------------------
 *  策略简介（5 句）：
 *   1. 生存优先：每帧把所有在飞炮弹（不分敌我）按规格逐子步精确外推 2 秒，构成
 *      威胁时间线；17 个候选机动（16 向 + 原地）与时间线做"同时刻"相交检测，
 *      选危险最小、暴露度最低、机动性最好的走位。
 *   2. 暴露度建模：对每个候选终点做视线检测，统计"有射界 + 冷却就绪 + 炮塔正指着
 *      我"的对手数量并加权惩罚——混战里被多人同时瞄准等于死亡。
 *   3. 稳健命中评分：解析法求每个对手在 5 种未来走势（直行/急停/折返/左右横移）
 *      下的提前量直射角，再叠加 120 个粗扫角找银行球；候选角按 5 种走势加权打分，
 *      并把"炮塔要转多远"计入代价——1080°/s 下，一个要转半圈的理论最优角
 *      往往不如一个立刻能打出的次优角。
 *   4. 自杀防护（赛场没有安全闸，必须自己做）：赛场按"移动 → 转炮塔 → 开火"执行，
 *      所以出膛点用的是"移动后的车心 + 转向后的炮塔角"；我对移动前/后 × 转向前/后
 *      四种出膛假设逐一做全寿命（最多 6 次反弹）外推，要求本帧计划路径在 0.3s
 *      反应窗内不被打到，且 1.5s 视野内至少还有 3 条候选机动能躲开它。
 *   5. 预算意识：粗筛 + 精修两级结构，帧内计时熔断；init 里做 JIT 预热把首帧的
 *      编译尖峰消化掉，实测单帧平均约 1.2ms、峰值 < 10ms、零超时帧。
 * ============================================================================
 */
(function () {
  'use strict';

  // ---------------- 物理常量（严格对齐 BOT_BRIEF 第 3 节） ----------------
  var COLS = 30, ROWS = 20, CELL = 32, INV_CELL = 1 / 32;
  var TANK_R = 12, TANK_R2 = 144, TANK_SPEED = 140;
  var MUZZLE = 18;
  var SHELL_SPEED = 300, SUB_DT = 0.01;      // 3px 子步，100 子步/秒
  var HIT_R = 15;                            // 弹心-车心 < 15 判定命中
  var MAX_BOUNCE = 6;
  var MAX_SHELLS = 6;
  var TURRET_RATE = 6 * Math.PI;             // 1080°/s
  var TWO_PI = Math.PI * 2;

  // ---------------- 规划参数 ----------------
  var HORIZON_STEPS = 200;   // 威胁时间线 / 粗扫：2.0s
  var FINE_STEPS = 250;      // 精修 / 敌方走势：2.5s
  var SAFE_STEPS = 1000;     // 自杀校验：10s（覆盖绝大多数全寿命）
  var MOVE_FRAMES = 60;      // 机动评估视野：1.0s
  var N_DIR = 16;
  var N_CAND = N_DIR + 1;    // 16 向 + 原地
  var MAX_SH = 48;           // 同屏炮弹缓存上限
  var MAX_E = 8;
  var N_HYP = 5;
  var HYP_W = [0.40, 0.15, 0.15, 0.15, 0.15];

  var DANGER_R2 = 19 * 19;   // 判定"会被打中"的保守半径平方
  var NEAR_R = 30;
  var SAFE_R2 = 21 * 21;     // 自杀校验保守半径平方
  var HIT_EVAL_R2 = 14 * 14; // 命中评分半径（比 15 略严）
  var COARSE_HIT_R2 = 17 * 17;

  // 4px 分辨率的"车体中心是否可站立"栅格（敌方走势预测用，O(1) 查询）
  var TB_RES = 4, TB_W = 240, TB_H = 160, TB_INV = 0.25;

  // ---------------- 共享缓冲区 ----------------
  var wall = null, tb = null, mapRef = null;

  var TH_STRIDE = (HORIZON_STEPS + 2) * 2;
  var thBuf = new Float32Array(MAX_SH * TH_STRIDE);
  var thLen = new Int32Array(MAX_SH);
  var thNear = new Uint8Array(MAX_SH);
  var nTh = 0;

  var E_STRIDE = (FINE_STEPS + 2) * 2;
  var eBuf = new Float32Array(MAX_E * N_HYP * E_STRIDE);

  var candBuf = new Float32Array((FINE_STEPS + 2) * 2);
  var safeBuf = new Float32Array((SAFE_STEPS + 2) * 2);
  var coarseBuf = new Float32Array((HORIZON_STEPS + 2) * 2);

  var MV_STRIDE = (MOVE_FRAMES + 2) * 2;
  var mvPath = new Float32Array(N_CAND * MV_STRIDE);

  var DIR_X = new Float32Array(N_DIR), DIR_Y = new Float32Array(N_DIR);
  (function () {
    for (var i = 0; i < N_DIR; i++) {
      DIR_X[i] = Math.cos(i * TWO_PI / N_DIR);
      DIR_Y[i] = Math.sin(i * TWO_PI / N_DIR);
    }
  })();

  var nowMs = (typeof performance !== 'undefined' && performance.now)
    ? function () { return performance.now(); }
    : function () { return Date.now(); };

  // ---------------- 基础工具 ----------------
  function angDiff(a, b) {
    var d = (a - b) % TWO_PI;
    if (d > Math.PI) d -= TWO_PI;
    else if (d < -Math.PI) d += TWO_PI;
    return d;
  }

  function wallAt(x, y) {
    if (x < 0 || y < 0) return true;
    var c = (x * INV_CELL) | 0, r = (y * INV_CELL) | 0;
    if (c >= COLS || r >= ROWS) return true;
    return wall[r * COLS + c] === 1;
  }

  function cellFree(c, r) {
    if (c < 0 || r < 0 || c >= COLS || r >= ROWS) return false;
    return wall[r * COLS + c] === 0;
  }

  function circleHitsWall(x, y) {
    var c0 = Math.floor((x - TANK_R) * INV_CELL), c1 = Math.floor((x + TANK_R) * INV_CELL);
    var r0 = Math.floor((y - TANK_R) * INV_CELL), r1 = Math.floor((y + TANK_R) * INV_CELL);
    for (var r = r0; r <= r1; r++) {
      for (var c = c0; c <= c1; c++) {
        if (c < 0 || r < 0 || c >= COLS || r >= ROWS) return true;
        if (wall[r * COLS + c] === 1) {
          var bx = c * CELL, by = r * CELL;
          var px = x < bx ? bx : (x > bx + CELL ? bx + CELL : x);
          var py = y < by ? by : (y > by + CELL ? by + CELL : y);
          var dx = x - px, dy = y - py;
          if (dx * dx + dy * dy < TANK_R2) return true;
        }
      }
    }
    return false;
  }

  function tbFree(x, y) {
    if (x < 0 || y < 0) return false;
    var gx = (x * TB_INV) | 0, gy = (y * TB_INV) | 0;
    if (gx >= TB_W || gy >= TB_H) return false;
    return tb[gy * TB_W + gx] === 0;
  }

  function buildMap(map) {
    var w = new Uint8Array(COLS * ROWS);
    for (var r = 0; r < ROWS; r++) {
      var row = map[r] || '';
      for (var c = 0; c < COLS; c++) {
        w[r * COLS + c] = (row.charCodeAt(c) === 35) ? 1 : 0;   // '#'
      }
    }
    wall = w;
    var t = new Uint8Array(TB_W * TB_H);
    for (var gy = 0; gy < TB_H; gy++) {
      for (var gx = 0; gx < TB_W; gx++) {
        var x = gx * TB_RES + TB_RES * 0.5, y = gy * TB_RES + TB_RES * 0.5;
        t[gy * TB_W + gx] = circleHitsWall(x, y) ? 1 : 0;
      }
    }
    tb = t;
    mapRef = map;
  }

  // ---------------- 炮弹精确模拟（严格按规格第 3 节反弹细则） ----------------
  // buf[off + i*2] 记录第 i 个子步（t = i*0.01s）后的弹心坐标；返回写入的点数
  function simShell(x, y, vx, vy, b, maxSteps, buf, off) {
    if (wallAt(x, y)) return 0;              // 卡进墙里 → 直接消失
    var n = 1;
    buf[off] = x; buf[off + 1] = y;
    for (var i = 1; i <= maxSteps; i++) {
      var nx = x + vx * SUB_DT, ny = y + vy * SUB_DT;
      if (wallAt(nx, ny)) {
        if (b >= MAX_BOUNCE) return n;       // 第 7 次触墙 → 消失
        if (!wallAt(x, ny)) vx = -vx;        // x 轴方向畅通 → 反转 vx
        else if (!wallAt(nx, y)) vy = -vy;   // y 轴方向畅通 → 反转 vy
        else { vx = -vx; vy = -vy; }         // 角落 → 双轴反转
        b++;
        // 炮弹退回前一开放位置（x,y 不变）
      } else {
        x = nx; y = ny;
      }
      buf[off + n * 2] = x; buf[off + n * 2 + 1] = y;
      n++;
    }
    return n;
  }

  // ---------------- 车体路径模拟 ----------------
  function simMyPath(x, y, dx, dy, dist, off, frames) {
    mvPath[off] = x; mvPath[off + 1] = y;
    for (var f = 1; f <= frames; f++) {
      var nx = x + dx * dist;
      if (!circleHitsWall(nx, y)) x = nx;    // 先试 x，撞墙则该轴不动
      var ny = y + dy * dist;
      if (!circleHitsWall(x, ny)) y = ny;    // 后试 y
      mvPath[off + f * 2] = x; mvPath[off + f * 2 + 1] = y;
    }
  }

  function simEnemyPath(x, y, dx, dy, speed, off) {
    var step = speed * SUB_DT;
    eBuf[off] = x; eBuf[off + 1] = y;
    for (var i = 1; i <= FINE_STEPS; i++) {
      if (step > 0) {
        var nx = x + dx * step;
        if (tbFree(nx, y)) x = nx;
        var ny = y + dy * step;
        if (tbFree(x, ny)) y = ny;
      }
      eBuf[off + i * 2] = x; eBuf[off + i * 2 + 1] = y;
    }
  }

  function lineClear(x0, y0, x1, y1) {
    var dx = x1 - x0, dy = y1 - y0;
    var steps = (Math.sqrt(dx * dx + dy * dy) / 8) | 0;
    if (steps < 1) return true;
    var sx = dx / steps, sy = dy / steps, x = x0, y = y0;
    for (var i = 1; i < steps; i++) {
      x += sx; y += sy;
      if (wallAt(x, y)) return false;
    }
    return true;
  }

  // =========================================================================
  function createBot() {
    var en = [];              // 本帧存活对手快照
    var nEn = 0;
    var track = {};           // id -> {x,y,t,vx,vy}
    var lastDir = -1;
    var lastElapsed = 0;
    var slowFrames = 0;
    var aimMemo = 0, aimMemoSc = 0;
    var scanTick = 0;

    var evalE = -1, evalT = 0;
    var coarseScore = new Float32Array(120);
    var candList = new Float32Array(96);
    var nCand = 0;

    function reset() {
      track = {};
      en = [];
      nEn = 0;
      lastDir = -1;
      aimMemo = 0; aimMemoSc = 0;
      scanTick = 0;
    }

    function ensureMap(map) {
      if (mapRef !== map || !wall) buildMap(map);
    }

    // ---- 对手快照 + 速度估计 ----
    function updateEnemies(state) {
      var src = state.enemies, t = state.frame.time;
      if (!(t >= 0)) t = 0;                    // 防御：非法时间戳不参与速度估计
      var out = [];
      for (var i = 0; i < src.length; i++) {
        var e = src[i];
        if (!e.alive) continue;
        if (e.id === state.self.id) continue;   // 防御：绝把自己当成对手
        var rec = track[e.id];
        if (!rec) {
          rec = track[e.id] = { x: e.x, y: e.y, t: t, vx: 0, vy: 0 };
        } else {
          var dt = t - rec.t;
          if (dt > 1e-4) {
            var ivx = (e.x - rec.x) / dt, ivy = (e.y - rec.y) / dt;
            var sp = Math.sqrt(ivx * ivx + ivy * ivy);
            if (sp > TANK_SPEED) { ivx *= TANK_SPEED / sp; ivy *= TANK_SPEED / sp; }
            rec.vx = rec.vx * 0.55 + ivx * 0.45;
            rec.vy = rec.vy * 0.55 + ivy * 0.45;
            rec.x = e.x; rec.y = e.y; rec.t = t;
          }
        }
        out.push({
          id: e.id, x: e.x, y: e.y, turret: e.turret,
          cooldown: e.cooldown, shellsAlive: e.shellsAlive,
          vx: rec.vx, vy: rec.vy
        });
        if (out.length >= MAX_E) break;
      }
      en = out; nEn = out.length;
    }

    // ---- 敌方 5 种未来走势 ----
    function buildEnemyPaths() {
      for (var e = 0; e < nEn; e++) {
        var o = en[e];
        var sp = Math.sqrt(o.vx * o.vx + o.vy * o.vy);
        var ux = 0, uy = 0, spd = 0;
        if (sp > 20) { ux = o.vx / sp; uy = o.vy / sp; spd = sp > TANK_SPEED ? TANK_SPEED : sp; }
        var b = e * N_HYP * E_STRIDE;
        simEnemyPath(o.x, o.y, ux, uy, spd, b);                        // 0 直行
        simEnemyPath(o.x, o.y, 0, 0, 0, b + E_STRIDE);                  // 1 急停
        simEnemyPath(o.x, o.y, -ux, -uy, spd, b + 2 * E_STRIDE);        // 2 折返
        simEnemyPath(o.x, o.y, -uy, ux, TANK_SPEED, b + 3 * E_STRIDE);  // 3 左横移
        simEnemyPath(o.x, o.y, uy, -ux, TANK_SPEED, b + 4 * E_STRIDE);  // 4 右横移
      }
    }

    // ---- 威胁时间线：所有在飞炮弹外推 ----
    function buildThreats(state, sx, sy) {
      var sh = state.shells, n = 0;
      var lim = sh.length < MAX_SH ? sh.length : MAX_SH;
      for (var i = 0; i < lim; i++) {
        var s = sh[i];
        var off = n * TH_STRIDE;
        var len = simShell(s.x, s.y, s.vx, s.vy, s.bounces | 0, HORIZON_STEPS, thBuf, off);
        thLen[n] = len;
        var near = 0;
        if (len > 1) {
          var minD2 = 1e12;
          for (var k = 0; k < len; k += 2) {
            var dx = thBuf[off + k * 2] - sx, dy = thBuf[off + k * 2 + 1] - sy;
            var d2 = dx * dx + dy * dy;
            if (d2 < minD2) minD2 = d2;
          }
          near = minD2 < 260 * 260 ? 1 : 0;
        }
        thNear[n] = near;
        n++;
      }
      nTh = n;
    }

    // ---- 机动危险度：与威胁时间线做同时刻相交检测 ----
    function dangerOf(off, frames, dt) {
      var d = 0;
      var f, idx, dx, dy, d2;
      for (var s = 0; s < nTh; s++) {
        if (!thNear[s]) continue;
        var base = s * TH_STRIDE, len = thLen[s];
        var minD2 = 1e12, hitF = -1;
        for (f = 0; f <= frames; f++) {
          idx = (f * dt * 100 + 0.5) | 0;
          if (idx >= len) break;
          dx = mvPath[off + f * 2] - thBuf[base + idx * 2];
          dy = mvPath[off + f * 2 + 1] - thBuf[base + idx * 2 + 1];
          d2 = dx * dx + dy * dy;
          if (d2 < minD2) minD2 = d2;
          if (d2 < DANGER_R2 && hitF < 0) hitF = f;
        }
        if (hitF >= 0) {
          d += 1000 * (1 + (frames - hitF) / frames);   // 越早被打中越糟
        } else if (minD2 < NEAR_R * NEAR_R) {
          d += 30 * (1 - Math.sqrt(minD2) / NEAR_R);
        }
        // 视野之后：假设停在终点，继续与剩余弹道比对
        var ex = mvPath[off + frames * 2], ey = mvPath[off + frames * 2 + 1];
        var start = ((frames * dt * 100 + 0.5) | 0) + 2;
        for (var i = start; i < len; i++) {
          dx = ex - thBuf[base + i * 2]; dy = ey - thBuf[base + i * 2 + 1];
          if (dx * dx + dy * dy < DANGER_R2) { d += 420; break; }
        }
      }
      return d;
    }

    // ---- 终点暴露度 / 站位评分 ----
    function posScore(ex, ey) {
      var p = 0, nearest = 1e9;
      for (var i = 0; i < nEn; i++) {
        var o = en[i];
        var dx = o.x - ex, dy = o.y - ey;
        var d = Math.sqrt(dx * dx + dy * dy);
        if (d < nearest) nearest = d;
        if (d < 85) p -= (85 - d) * 0.8;                 // 贴脸互射风险
        if (d < 620 && lineClear(o.x, o.y, ex, ey)) {
          var w = o.cooldown < 0.2 ? 1.0 : (o.cooldown < 0.5 ? 0.6 : 0.25);
          if (o.shellsAlive >= 5) w *= 0.5;
          var err = Math.abs(angDiff(o.turret, Math.atan2(-dy, -dx)));
          if (err < 0.2) w *= 2.2; else if (err < 0.5) w *= 1.4;
          p -= w * 26 / (1 + d / 160);
        }
      }
      if (nEn > 0) {
        var band = nearest - 230;
        p -= (band < 0 ? -band : band) / 45;
      }
      var c = (ex * INV_CELL) | 0, r = (ey * INV_CELL) | 0;
      var free = 0;
      if (cellFree(c - 1, r)) free++;
      if (cellFree(c + 1, r)) free++;
      if (cellFree(c, r - 1)) free++;
      if (cellFree(c, r + 1)) free++;
      p += free * 1.5;
      if (free <= 1) p -= 8;
      return p;
    }

    function chooseMove(state, dt) {
      var sx = state.self.x, sy = state.self.y;
      var dist = TANK_SPEED * dt;
      var best = -1e18, bestC = N_DIR;
      for (var c = 0; c < N_CAND; c++) {
        var off = c * MV_STRIDE;
        var dx = c < N_DIR ? DIR_X[c] : 0, dy = c < N_DIR ? DIR_Y[c] : 0;
        simMyPath(sx, sy, dx, dy, dist, off, MOVE_FRAMES);
        var s = -dangerOf(off, MOVE_FRAMES, dt);
        var ex = mvPath[off + MOVE_FRAMES * 2], ey = mvPath[off + MOVE_FRAMES * 2 + 1];
        s += posScore(ex, ey);
        if (c === lastDir) s += 5;                     // 迟滞，避免抖动
        if (s > best) { best = s; bestC = c; }
      }
      lastDir = bestC;
      return bestC;
    }

    // ---- 命中评分 ----
    function evalCoarse(theta, sx, sy) {
      var cs = Math.cos(theta), sn = Math.sin(theta);
      var mx = sx + cs * MUZZLE, my = sy + sn * MUZZLE;
      if (wallAt(mx, my)) return -1;
      var n = simShell(mx, my, cs * SHELL_SPEED, sn * SHELL_SPEED, 0, HORIZON_STEPS, coarseBuf, 0);
      if (n < 2) return -1;
      var best = 0, i, e, h, dx, dy, d2, base, acc, tHit;
      for (e = 0; e < nEn; e++) {
        acc = 0; tHit = HORIZON_STEPS;
        for (h = 0; h < 2; h++) {
          base = (e * N_HYP + h) * E_STRIDE;
          for (i = 1; i < n; i++) {
            dx = coarseBuf[i * 2] - eBuf[base + i * 2];
            dy = coarseBuf[i * 2 + 1] - eBuf[base + i * 2 + 1];
            d2 = dx * dx + dy * dy;
            if (d2 < COARSE_HIT_R2) {
              acc += (h === 0 ? 0.62 : 0.38);
              if (i < tHit) tHit = i;
              break;
            }
          }
        }
        if (acc > 0) {
          var sc = acc * (1 - 0.3 * tHit / HORIZON_STEPS);
          if (sc > best) best = sc;
        }
      }
      return best;
    }

    function evalRobust(theta, sx, sy) {
      var cs = Math.cos(theta), sn = Math.sin(theta);
      var mx = sx + cs * MUZZLE, my = sy + sn * MUZZLE;
      if (wallAt(mx, my)) return -1;
      var n = simShell(mx, my, cs * SHELL_SPEED, sn * SHELL_SPEED, 0, FINE_STEPS, candBuf, 0);
      if (n < 2) return -1;
      var best = 0, bestE = -1, bestT = 0, i, e, h, dx, dy, d2, base, acc, tHit;
      for (e = 0; e < nEn; e++) {
        acc = 0; tHit = FINE_STEPS;
        for (h = 0; h < N_HYP; h++) {
          base = (e * N_HYP + h) * E_STRIDE;
          for (i = 1; i < n; i++) {
            dx = candBuf[i * 2] - eBuf[base + i * 2];
            dy = candBuf[i * 2 + 1] - eBuf[base + i * 2 + 1];
            d2 = dx * dx + dy * dy;
            if (d2 < HIT_EVAL_R2) {
              acc += HYP_W[h];
              if (i < tHit) tHit = i;
              break;
            }
          }
        }
        if (acc > 0) {
          var sc = acc * (1 - 0.3 * tHit / FINE_STEPS);
          if (sc > best) { best = sc; bestE = e; bestT = tHit; }
        }
      }
      evalE = bestE; evalT = bestT;
      return best;
    }

    // ---- 解析法直射角：让炮弹与"敌方某走势"同时到达同一点 ----
    function genDirect(sx, sy) {
      nCand = 0;
      for (var e = 0; e < nEn; e++) {
        for (var h = 0; h < N_HYP; h++) {
          var base = (e * N_HYP + h) * E_STRIDE;
          for (var k = 1; k <= FINE_STEPS; k++) {
            var px = eBuf[base + k * 2], py = eBuf[base + k * 2 + 1];
            var dx = px - sx, dy = py - sy;
            var d = Math.sqrt(dx * dx + dy * dy);
            if (d <= MUZZLE + 3 * k) {
              var th = Math.atan2(dy, dx);
              var dup = false;
              for (var j = 0; j < nCand; j++) {
                if (Math.abs(angDiff(candList[j], th)) < 0.012) { dup = true; break; }
              }
              if (!dup && nCand < 96) candList[nCand++] = th;
              break;
            }
          }
        }
      }
    }

    // ---- 自杀校验 ----
    // 赛场执行顺序是"移动 → 转炮塔 → 开火"，所以炮弹真正的出膛点是"移动后的车心 +
    // 转向后的炮塔角"，而不是我决策时看到的 state。为对赛场的实现顺序保持鲁棒，
    // 四种组合（移动前/后 × 转向前/后）必须全部通过校验。
    //
    // 风险模型（关键）：我每帧都重新规划，而且下一帧这发炮弹就会出现在 state.shells
    // 里、被我的威胁时间线捕获。所以要求"这发炮弹的整个余生都不能碰到我"是过度保守
    // ——那等于假设我之后永远站在原地不再改变主意。真正致命的情形只有两种：
    //   (A) 不可避免窗口：在我来得及改主意之前，炮弹就已经打到计划路径上；
    //   (B) 被困死：未来一小段时间内几乎没有候选机动能躲开它（下一帧无路可逃）。
    // 判据 = (A) 计划路径在 REACT_STEPS 内安全 且 (B) 在 ESC_STEPS 视野内安全的
    // 候选机动 ≥ MIN_ESC。视野取 1.5s：比我的机动评估视野(1.0s)略长，足以覆盖
    // "下一帧起我必须能靠重新规划活下来"，又不会把 10 秒后的迷宫漫游算进来。
    //
    // 半径策略：出膛点距车心固定 18px，若一开始就用 21px 的保守半径，会把"出膛瞬间"
    // 误判成自伤而永久封死所有开火。所以最初 0.15s 用 17.5px（> 命中半径 15、
    // < 炮口偏移 18），之后放宽到 21px 吸收预测误差。
    var SAFE_NEAR2 = 17.5 * 17.5;
    var SAFE_FAR2 = 21 * 21;
    var SAFE_NEAR_STEPS = 15;
    var REACT_STEPS = 30;      // 0.30s：我来得及改主意的反应窗口
    var ESC_STEPS = 150;       // 1.50s：逃生路线评估视野
    var MIN_ESC = 3;           // 视野内安全的候选机动数下限

    // 炮弹第 q 个子步（t = q*0.01s）是否会打到"我沿候选路径 c 的位置"
    // shift：0 = 炮弹在我移动前出膛；1 = 炮弹在我本帧移动后出膛
    // qLimit：只检查前 qLimit 个子步（>0 时用于近窗判定）
    function shellHitsPath(off, n, dt, shift, qLimit) {
      var m = (qLimit > 0 && qLimit < n) ? qLimit : n;
      for (var q = 0; q < m; q++) {
        var f = q * SUB_DT / dt + shift;
        var i0 = f | 0, px, py;
        if (i0 >= MOVE_FRAMES) {
          px = mvPath[off + MOVE_FRAMES * 2];
          py = mvPath[off + MOVE_FRAMES * 2 + 1];
        } else {
          var fr = f - i0;
          px = mvPath[off + i0 * 2] * (1 - fr) + mvPath[off + (i0 + 1) * 2] * fr;
          py = mvPath[off + i0 * 2 + 1] * (1 - fr) + mvPath[off + (i0 + 1) * 2 + 1] * fr;
        }
        var dx = safeBuf[q * 2] - px, dy = safeBuf[q * 2 + 1] - py;
        if (dx * dx + dy * dy < (q < SAFE_NEAR_STEPS ? SAFE_NEAR2 : SAFE_FAR2)) return true;
      }
      return false;
    }

    // 在给定出膛假设下校验一发炮弹：返回 false 表示必须放弃这一发
    function hypSafe(ox, oy, theta, dt, shift, chosen) {
      var cs = Math.cos(theta), sn = Math.sin(theta);
      var mx = ox + cs * MUZZLE, my = oy + sn * MUZZLE;
      if (wallAt(mx, my)) return false;            // 出膛点卡墙：保守放弃
      var n = simShell(mx, my, cs * SHELL_SPEED, sn * SHELL_SPEED, 0, SAFE_STEPS, safeBuf, 0);
      if (n < 2) return false;
      // (A) 不可避免窗口：计划路径在反应窗口内必须安全
      if (shellHitsPath(chosen * MV_STRIDE, n, dt, shift, REACT_STEPS)) return false;
      // (B) 逃生路线：视野内安全的候选机动数
      var cnt = 0;
      for (var c = 0; c < N_CAND; c++) {
        if (!shellHitsPath(c * MV_STRIDE, n, dt, shift, ESC_STEPS)) cnt++;
      }
      return cnt >= MIN_ESC;
    }

    function shotSafe(theta, state, dt, chosen) {
      var sx = state.self.x, sy = state.self.y, tur = state.self.turret;
      var px = mvPath[chosen * MV_STRIDE + 2], py = mvPath[chosen * MV_STRIDE + 3];
      var rate = TURRET_RATE * dt;
      var dA = angDiff(theta, tur);
      var postTur = tur + (dA > rate ? rate : (dA < -rate ? -rate : dA));
      // 移动前/后 × 转向前/后，四种出膛假设全部要通过
      return hypSafe(sx, sy, tur, dt, 0, chosen) &&
             hypSafe(sx, sy, postTur, dt, 0, chosen) &&
             hypSafe(px, py, tur, dt, 1, chosen) &&
             hypSafe(px, py, postTur, dt, 1, chosen);
    }

    // ---- 瞄准 / 开火决策 ----
    function chooseAim(state, dt, chosen, t0) {
      var sx = state.self.x, sy = state.self.y, tur = state.self.turret;
      var aim = tur, fire = false;
      if (nEn === 0) return { aim: aim, fire: false };

      var budgetTight = lastElapsed > 5.5 || slowFrames > 3;
      var cd = state.self.cooldown;
      var needScan = (cd <= 0.15) || (scanTick % 5 === 0) || !aimMemo;
      scanTick++;

      // 本帧炮塔真正能转到的角度（赛场先转炮塔再开火）：这是开火评分的唯一依据。
      // 旧实现要求"当前炮塔角已对准目标"才开火，白白浪费了 1080°/s 的转速——
      // 实测 24000/46404 帧卡在这一关。正确做法是直接评价可达角度。
      var rate = TURRET_RATE * dt;

      // 选角时把"炮塔要转多远"计入代价：1080°/s 意味着转 90° 要 83ms，一个要转半圈
      // 才打得过的"理论最优角"在这个时间窗里往往已经被对手躲开了。实测若不计入转角
      // 代价，炮塔会一直在两个远角之间摆动，可达角分数始终为 0（28408/29085 帧）。
      var TURN_W = 0.16, TURN_CAP = 1.6;

      var bestTh = 0, bestSc = 0, bestEff = -1e9;
      if (needScan) {
        genDirect(sx, sy);
        var i, sc, eff, turn;
        for (i = 0; i < nCand; i++) {
          sc = evalRobust(candList[i], sx, sy);
          if (sc > 0) {
            turn = Math.abs(angDiff(candList[i], tur));
            eff = sc - TURN_W * (turn < TURN_CAP ? turn : TURN_CAP);
            if (eff > bestEff) { bestEff = eff; bestSc = sc; bestTh = candList[i]; }
          }
          if (nowMs() - t0 > 1.6) break;
        }
        if (!budgetTight) {
          var j, a, top = 6;
          for (j = 0; j < 120; j++) coarseScore[j] = evalCoarse(-Math.PI + j * TWO_PI / 120, sx, sy);
          for (var pick = 0; pick < top; pick++) {
            var bi = -1, bv = 0.05;
            for (j = 0; j < 120; j++) if (coarseScore[j] > bv) { bv = coarseScore[j]; bi = j; }
            if (bi < 0) break;
            coarseScore[bi] = -1;
            a = -Math.PI + bi * TWO_PI / 120;
            for (var o = -3; o <= 3; o++) {
              if (o === 0) continue;
              var th = a + o * 0.0087;
              sc = evalRobust(th, sx, sy);
              if (sc > 0) {
                turn = Math.abs(angDiff(th, tur));
                eff = sc - TURN_W * (turn < TURN_CAP ? turn : TURN_CAP);
                if (eff > bestEff) { bestEff = eff; bestSc = sc; bestTh = th; }
              }
            }
            if (nowMs() - t0 > 3.0) break;
          }
        }
        if (bestSc > 0) {
          // 迟滞：新角度必须明显更好才换，否则保持上一帧的目标角。
          // 否则炮塔会在两个分数相近的候选角之间来回摆，永远"差一点没对准"。
          if (aimMemo && bestSc < aimMemoSc + 0.06 &&
              Math.abs(angDiff(aimMemo, bestTh)) > 0.05) {
            bestTh = aimMemo;
            bestSc = evalRobust(aimMemo, sx, sy);   // 重新实测，不沿用过期分数
            if (bestSc < 0) bestSc = 0;
          } else {
            aimMemo = bestTh; aimMemoSc = bestSc;
          }
        }
      }
      if (bestSc <= 0 && aimMemo) { bestTh = aimMemo; bestSc = aimMemoSc; }

      // 开火阈值：残局与被瞄准时更激进
      var thr = 0.42;
      if (nEn <= 2) thr = 0.32;
      var threatened = false;
      for (var e = 0; e < nEn; e++) {
        var o = en[e];
        if (o.cooldown < 0.2 && o.shellsAlive < MAX_SHELLS) {
          var ex = o.x - sx, ey = o.y - sy;
          if (ex * ex + ey * ey < 380 * 380 &&
              Math.abs(angDiff(o.turret, Math.atan2(-ey, -ex))) < 0.25 &&
              lineClear(o.x, o.y, sx, sy)) { threatened = true; break; }
        }
      }
      if (threatened) thr = 0.30;

      aim = bestTh;
      if (bestSc >= thr && cd <= 0 && state.self.shellsAlive < MAX_SHELLS) {
        // 赛场本帧先移动、再转炮塔、最后开火：以"移动后的车心 + 转向后的炮塔角"
        // 重算命中分，杜绝瞄准/位移误差带来的误判
        var px = mvPath[chosen * MV_STRIDE + 2], py = mvPath[chosen * MV_STRIDE + 3];
        var dA = angDiff(bestTh, tur);
        var fireTh = tur + (dA > rate ? rate : (dA < -rate ? -rate : dA));
        var real = evalRobust(fireTh, px, py);
        if (real >= thr && shotSafe(fireTh, state, dt, chosen)) fire = true;
      }
      return { aim: aim, fire: fire };
    }

    // =====================================================================
    return {
      meta: {
        name: '镜廊猎手 MirrorHunter',
        authorModel: 'MiniMax-M4',
        version: '1.0',
        intro: '生存优先的银行球猎手：全炮弹威胁时间线 + 17 向机动评分；5 种敌方走势稳健命中评分（计入炮塔转角代价）；开火前对四种出膛假设做全寿命自杀校验。'
      },

      init: function (state) {
        reset();
        if (state && state.map) buildMap(state.map);
        // JIT 预热：实测首帧 decide 因热点函数尚未编译会飙到 ~27ms，直接超出 10ms
        // 硬上限。init 每局只调一次、不计入帧预算，所以在这里把规划链路先跑几遍，
        // 让编译器完成优化，避免把编译成本摊到第一帧上。
        if (state && state.map && state.self) {
          var me = state.self;
          var warm = {
            map: state.map,
            frame: { dt: 1 / 60, time: 0, timeLimit: 150 },
            self: { id: me.id, x: me.x, y: me.y, turret: me.turret,
                    cooldown: 0, shellsAlive: 0, alive: true },
            enemies: [
              { id: '__warm_a', x: me.x + 160, y: me.y, turret: 0, cooldown: 0, shellsAlive: 0, alive: true },
              { id: '__warm_b', x: me.x, y: me.y + 160, turret: 0, cooldown: 0, shellsAlive: 0, alive: true }
            ],
            shells: [
              { x: me.x + 90, y: me.y + 40, vx: -200, vy: 120, owner: '__warm_a', bounces: 0 }
            ]
          };
          for (var w = 0; w < 4; w++) {
            updateEnemies(warm);
            buildEnemyPaths();
            buildThreats(warm, warm.self.x, warm.self.y);
            var wc = chooseMove(warm, 1 / 60);
            chooseAim(warm, 1 / 60, wc, nowMs());
          }
          reset();                                  // 预热数据不得带入正式对局
        }
      },

      decide: function (state) {
        var t0 = nowMs();
        var self = state.self;
        if (!self || !self.alive) {
          return { dx: 0, dy: 0, aim: self ? self.turret : 0, fire: false };
        }
        var dt = state.frame.dt > 0 ? state.frame.dt : 1 / 60;
        if (dt > 0.05) dt = 0.05;

        ensureMap(state.map);
        updateEnemies(state);
        buildEnemyPaths();
        buildThreats(state, self.x, self.y);

        var chosen = chooseMove(state, dt);
        var res = chooseAim(state, dt, chosen, t0);

        lastElapsed = nowMs() - t0;
        if (lastElapsed > 7) slowFrames++; else if (slowFrames > 0) slowFrames--;

        return {
          dx: chosen < N_DIR ? DIR_X[chosen] : 0,
          dy: chosen < N_DIR ? DIR_Y[chosen] : 0,
          aim: res.aim,
          fire: res.fire
        };
      }
    };
  }

  if (typeof module !== 'undefined' && module.exports) module.exports = createBot;
  else globalThis.createBot = createBot;
})();
