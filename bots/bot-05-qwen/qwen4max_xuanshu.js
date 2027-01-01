/* ============================================================================
 * 玄枢 · Qwen4-Max 参赛坦克（bot-05-qwen）
 * ----------------------------------------------------------------------------
 * 策略说明（3~5 句）：
 * 1. 生存为底：每帧把全场所有存活炮弹按赛场精确物理（3px 子步、镜面反弹≤6 次）
 *    推进成时间线，与 17 条候选机动路径做同时刻相交评分，同时避开敌人"转炮+冷却+
 *    弹程"构成的潜在火力线，绝不站在别人的枪口上。
 * 2. 银行球为牙：两级弹道搜索——先对目标做速度前置的直接拦截解算，失败后做全圆
 *    粗扫（7.5°）+ 精修（1.5°），最多 6 次反弹绕墙击杀；炮塔转速成本计入评分。
 * 3. 开火前把"炮弹全寿命 + 本帧选定移动路径"做同时刻自伤校验，任何可能反弹回
 *    自己的射击一律拒绝——赛场没有安全闸，我自己就是安全闸。
 * 4. 混战博弈：优先打被第三方火力牵制、炮口背对我的目标，避开已被他人炮弹锁定
 *    的"将死"目标以免浪费射击；残局（≤2 敌）切换掠食模式主动压上抢击杀。
 * 5. 预算管理：重搜索每 5~6 帧一次并带实时耗时熔断，普通帧只做轻量校验，
 *    平均帧耗时远低于 5ms 契约。
 * ==========================================================================*/
(function () {
  'use strict';

  // ---- 赛场物理常量（与 BOT_BRIEF 第 3 节逐字一致）----
  var CELL = 32, COLS = 30, ROWS = 20, W = 960, H = 640;
  var TANK_R = 12, TANK_SPD = 140, MUZZLE = 18;
  var SHELL_SPD = 300, SUB = 0.01;           // 3px 子步 = 100 子步/秒
  var HIT_R = 15, HIT_R2 = 225;              // 12 + 3
  var MAX_B = 6;                             // 第 7 次触墙消失
  var TURRET_RATE = 6 * Math.PI;             // 1080°/s
  var TWO_PI = Math.PI * 2;

  function now() {
    return (typeof performance !== 'undefined' && performance.now)
      ? performance.now() : Date.now();
  }
  // 返回 b-a 的最短角差（-π..π）
  function angDiff(a, b) {
    var d = (b - a) % TWO_PI;
    if (d > Math.PI) d -= TWO_PI;
    if (d < -Math.PI) d += TWO_PI;
    return d;
  }

  function createBot() {
    // ---- 地图缓存 ----
    var walls = null, distF = null, mapRef = null;
    // ---- 对手建模 ----
    var mem = Object.create(null); // id -> {vx,vy,px,py}
    var targetId = null, solution = null;
    var lastSearchFrame = -99, frameCount = 0;
    var lastDX = 0, lastDY = 0;
    var selfNow = null;

    // ---- 炮弹时间线缓冲（每 0.01s 一个采样点，最长 2s）----
    var SMASK = 16, SHOR = 200, SSTRIDE = SHOR + 1;
    var tsX = new Float64Array(SMASK * SSTRIDE);
    var tsY = new Float64Array(SMASK * SSTRIDE);
    var tsLen = new Int32Array(SMASK);
    var tsOwner = new Array(SMASK);
    var tsCount = 0;

    // ---- 机动路径缓冲（17 候选 × 61 点，dt=0.02s，共 1.2s）----
    var NCAND = 17, PSTEPS = 60, PDT = 0.02, PSTRIDE = PSTEPS + 1;
    var pX = new Float64Array(NCAND * PSTRIDE);
    var pY = new Float64Array(NCAND * PSTRIDE);
    var dirX = new Float64Array(NCAND), dirY = new Float64Array(NCAND);
    for (var di = 0; di < 16; di++) {
      dirX[di] = Math.cos(di * TWO_PI / 16);
      dirY[di] = Math.sin(di * TWO_PI / 16);
    }
    dirX[16] = 0; dirY[16] = 0; // 候选 16 = 停

    // ================= 地图 =================
    function buildMap(map) {
      mapRef = map;
      walls = new Uint8Array(COLS * ROWS);
      for (var r = 0; r < ROWS; r++) {
        var row = map[r] || '';
        for (var c = 0; c < COLS; c++) {
          walls[r * COLS + c] = row.charAt(c) === '#' ? 1 : 0;
        }
      }
      // 多源 BFS：每格到最近墙的近似距离（px），用于"开阔度"评分
      distF = new Int16Array(COLS * ROWS);
      var queue = new Int32Array(COLS * ROWS), qh = 0, qt = 0;
      for (var i = 0; i < COLS * ROWS; i++) {
        if (walls[i]) { distF[i] = 0; queue[qt++] = i; }
        else distF[i] = -1;
      }
      while (qh < qt) {
        var cur = queue[qh++];
        var cc = cur % COLS, cr = (cur / COLS) | 0;
        var nd = distF[cur] + 32;
        if (cc > 0 && distF[cur - 1] < 0) { distF[cur - 1] = nd; queue[qt++] = cur - 1; }
        if (cc < COLS - 1 && distF[cur + 1] < 0) { distF[cur + 1] = nd; queue[qt++] = cur + 1; }
        if (cr > 0 && distF[cur - COLS] < 0) { distF[cur - COLS] = nd; queue[qt++] = cur - COLS; }
        if (cr < ROWS - 1 && distF[cur + COLS] < 0) { distF[cur + COLS] = nd; queue[qt++] = cur + COLS; }
      }
    }
    function isWall(x, y) {
      if (x < 0 || y < 0 || x >= W || y >= H) return true;
      return walls[((y / CELL) | 0) * COLS + ((x / CELL) | 0)] === 1;
    }
    // 圆 vs 墙格（与赛场一致的最近点判定）
    function circleWall(x, y, r) {
      if (x - r < 0 || x + r > W || y - r < 0 || y + r > H) return true;
      var c0 = ((x - r) / CELL) | 0, c1 = ((x + r) / CELL) | 0;
      var r0 = ((y - r) / CELL) | 0, r1 = ((y + r) / CELL) | 0;
      var r2 = r * r;
      for (var rr = r0; rr <= r1; rr++) {
        for (var cc = c0; cc <= c1; cc++) {
          if (walls[rr * COLS + cc]) {
            var cx = Math.max(cc * CELL, Math.min(x, cc * CELL + CELL));
            var cy = Math.max(rr * CELL, Math.min(y, rr * CELL + CELL));
            var dx = x - cx, dy = y - cy;
            if (dx * dx + dy * dy < r2) return true;
          }
        }
      }
      return false;
    }
    // 视线检测：8px 采样（格 32px，不会漏墙）
    function los(x0, y0, x1, y1) {
      var dx = x1 - x0, dy = y1 - y0;
      var d = Math.sqrt(dx * dx + dy * dy);
      var n = Math.ceil(d / 8);
      for (var i = 1; i < n; i++) {
        var t = i / n;
        if (isWall(x0 + dx * t, y0 + dy * t)) return false;
      }
      return true;
    }

    // ================= 炮弹时间线 =================
    function buildShellTrajectories(state) {
      var sx = selfNow.x, sy = selfNow.y;
      var list = [];
      for (var i = 0; i < state.shells.length; i++) {
        var s = state.shells[i];
        var dx = s.x - sx, dy = s.y - sy;
        var d2 = dx * dx + dy * dy;
        if (d2 < 720 * 720) list.push({ s: s, d2: d2 });
      }
      list.sort(function (a, b) { return a.d2 - b.d2; });
      tsCount = Math.min(SMASK, list.length);
      for (var k = 0; k < tsCount; k++) {
        var sh = list[k].s, base = k * SSTRIDE;
        var x = sh.x, y = sh.y, vx = sh.vx, vy = sh.vy, b = sh.bounces | 0;
        tsX[base] = x; tsY[base] = y;
        var n = 1;
        for (var step = 0; step < SHOR; step++) {
          var nx = x + vx * SUB, ny = y + vy * SUB;
          if (isWall(nx, ny)) {
            if (b >= MAX_B) break;                 // 第 7 次触墙 → 消失
            if (!isWall(x, ny)) vx = -vx;          // x 轴畅通 → 反转 vx
            else if (!isWall(nx, y)) vy = -vy;     // 否则 y 轴畅通 → 反转 vy
            else { vx = -vx; vy = -vy; }           // 角落 → 双轴反转
            b++;
            if (isWall(x, y)) break;               // 卡进墙里 → 消失
            // 退回前一开放位置（本采样点记为前一位置）
          } else { x = nx; y = ny; }
          tsX[base + n] = x; tsY[base + n] = y; n++;
        }
        tsLen[k] = n;
        tsOwner[k] = sh.owner;
      }
    }

    // ================= 精确弹道追踪 =================
    // e/tv：目标当前位置与估计速度；pathIdx>=0 时做自伤安全校验。
    function traceShot(x0, y0, ang, e, tv, maxSteps, pathIdx) {
      var x = x0, y = y0;
      var vx = Math.cos(ang) * SHELL_SPD, vy = Math.sin(ang) * SHELL_SPD;
      var b = 0, hitT = -1, unsafe = false;
      var ex0 = e ? e.x : 0, ey0 = e ? e.y : 0;
      var evx = tv ? tv.vx : 0, evy = tv ? tv.vy : 0;
      var sx = selfNow.x, sy = selfNow.y;
      var pbase = pathIdx >= 0 ? pathIdx * PSTRIDE : 0;
      for (var i = 1; i <= maxSteps; i++) {
        var nx = x + vx * SUB, ny = y + vy * SUB;
        if (isWall(nx, ny)) {
          if (b >= MAX_B) break;
          if (!isWall(x, ny)) vx = -vx;
          else if (!isWall(nx, y)) vy = -vy;
          else { vx = -vx; vy = -vy; }
          b++;
          if (isWall(x, y)) break;
        } else { x = nx; y = ny; }
        var t = i * SUB;
        if (e) {
          var ex = ex0 + evx * t, ey = ey0 + evy * t;
          var hx = x - ex, hy = y - ey;
          if (hx * hx + hy * hy < HIT_R2) { hitT = t; break; }
        }
        if (pathIdx >= 0) {
          // 快速回弹（已反弹且 0.8s 内回到本车附近）→ 危险
          if (b > 0 && t < 0.8) {
            var rx = x - sx, ry = y - sy;
            if (rx * rx + ry * ry < 484) { unsafe = true; break; }
          }
          if (t >= 0.06 && t <= 1.2) {
            // 与既定移动路径同时刻相交（20px 裕度）
            var j = Math.round(t / PDT);
            if (j > PSTEPS) j = PSTEPS;
            var px = pX[pbase + j], py = pY[pbase + j];
            var dx2 = x - px, dy2 = y - py;
            if (dx2 * dx2 + dy2 * dy2 < 400) { unsafe = true; break; }
          } else if (t > 1.2) {
            // 路径之外假设可能停在原地（17px 裕度）
            var ax = x - sx, ay = y - sy;
            if (ax * ax + ay * ay < 289) { unsafe = true; break; }
          }
        }
      }
      return { hitT: hitT, unsafe: unsafe, bounces: b };
    }

    // ================= 对手建模 =================
    function updateEnemies(state, dt) {
      for (var i = 0; i < state.enemies.length; i++) {
        var e = state.enemies[i];
        var m = mem[e.id];
        if (!m) {
          mem[e.id] = { vx: 0, vy: 0, px: e.x, py: e.y };
          continue;
        }
        if (!e.alive) { m.vx = 0; m.vy = 0; m.px = e.x; m.py = e.y; continue; }
        var ivx = (e.x - m.px) / dt, ivy = (e.y - m.py) / dt;
        var isp = Math.sqrt(ivx * ivx + ivy * ivy);
        if (isp > 160) { ivx *= 160 / isp; ivy *= 160 / isp; }
        m.vx = 0.65 * m.vx + 0.35 * ivx;
        m.vy = 0.65 * m.vy + 0.35 * ivy;
        var sp = Math.sqrt(m.vx * m.vx + m.vy * m.vy);
        if (sp > TANK_SPD) { m.vx *= TANK_SPD / sp; m.vy *= TANK_SPD / sp; }
        m.px = e.x; m.py = e.y;
      }
    }
    // 该目标是否已被场上炮弹（0.5s 内）锁定——避免浪费射击
    function isDoomed(e) {
      var m = mem[e.id];
      var vx = m ? m.vx : 0, vy = m ? m.vy : 0;
      for (var k = 0; k < tsCount; k++) {
        if (tsOwner[k] === e.id) continue;
        var base = k * SSTRIDE;
        var lim = Math.min(tsLen[k], 50);
        for (var i = 0; i < lim; i++) {
          var t = i * SUB;
          var dx = tsX[base + i] - (e.x + vx * t);
          var dy = tsY[base + i] - (e.y + vy * t);
          if (dx * dx + dy * dy < HIT_R2) return true;
        }
      }
      return false;
    }

    // ================= 目标选择 =================
    function pickTarget(state, alive) {
      if (!alive.length) { targetId = null; solution = null; return; }
      var sx = selfNow.x, sy = selfNow.y;
      var best = null, bs = -1e9;
      for (var i = 0; i < alive.length; i++) {
        var e = alive[i];
        var dx = e.x - sx, dy = e.y - sy;
        var d = Math.sqrt(dx * dx + dy * dy);
        var s = -d * 0.03;
        if (los(sx, sy, e.x, e.y)) s += 45;
        s -= Math.abs(angDiff(selfNow.turret, Math.atan2(dy, dx))) * 8;
        var theirAim = Math.abs(angDiff(e.turret, Math.atan2(-dy, -dx)));
        if (theirAim > 1.1) s += 18;                       // 炮口背对我 = 分心
        if (theirAim < 0.35 && e.cooldown < 0.3) s += 14;  // 正威胁我 = 优先拔除
        if (e.shellsAlive >= 6) s += 8;                    // 弹药满载，暂时打不出
        if (isDoomed(e)) s -= 300;                         // 别人马上收掉，不抢
        if (s > bs) { bs = s; best = e.id; }
      }
      if (best !== targetId) { targetId = best; solution = null; }
    }

    // ================= 机动决策 =================
    function tankBlock(x, y, alive) {
      for (var i = 0; i < alive.length; i++) {
        var dx = x - alive[i].x, dy = y - alive[i].y;
        if (dx * dx + dy * dy < 529) return true; // 23px：车体互相阻挡
      }
      return false;
    }

    function chooseMovement(state, alive, t0) {
      var sx = selfNow.x, sy = selfNow.y;
      var time = state.frame.time;
      var tgt = null;
      for (var i = 0; i < alive.length; i++) if (alive[i].id === targetId) tgt = alive[i];
      var endgame = alive.length <= 2;
      var bestIdx = 16, bestScore = -1e18;

      for (var c = 0; c < NCAND; c++) {
        var dx = dirX[c], dy = dirY[c];
        var base = c * PSTRIDE;
        var x = sx, y = sy;
        pX[base] = x; pY[base] = y;
        // 路径模拟：分轴滑墙 + 车体阻挡
        for (var j = 1; j <= PSTEPS; j++) {
          if (dx !== 0 || dy !== 0) {
            var nx = x + dx * TANK_SPD * PDT;
            if (!circleWall(nx, y, TANK_R) && !tankBlock(nx, y, alive)) x = nx;
            var ny = y + dy * TANK_SPD * PDT;
            if (!circleWall(x, ny, TANK_R) && !tankBlock(x, ny, alive)) y = ny;
          }
          pX[base + j] = x; pY[base + j] = y;
        }
        var pen = 0;
        // 1) 全场炮弹时间线 × 路径同时刻相交
        for (var k = 0; k < tsCount; k++) {
          var sb = k * SSTRIDE, len = tsLen[k];
          for (var jj = 1; jj <= PSTEPS; jj++) {
            var si = jj * 2; // 0.02s 路径步 ↔ 0.01s 炮弹步
            if (si >= len) break;
            var ddx = pX[base + jj] - tsX[sb + si];
            var ddy = pY[base + jj] - tsY[sb + si];
            var d2 = ddx * ddx + ddy * ddy;
            if (d2 < 900) {
              var tt = jj * PDT;
              if (d2 < HIT_R2) pen += 3200 * (1 - tt / 2) + 600;
              else pen += (900 - d2) / 900 * 420 / (0.25 + tt);
            }
          }
        }
        // 2) 敌人潜在火力线（转炮时间 + 冷却 + 弹程，且视线畅通）
        if (now() - t0 < 6.5) {
          for (var q = 0; q < 2; q++) {
            var pj = q === 0 ? PSTEPS : 30;
            var px = pX[base + pj], py = pY[base + pj];
            for (var ei = 0; ei < alive.length; ei++) {
              var e = alive[ei];
              var ex = px - e.x, ey = py - e.y;
              var ed2 = ex * ex + ey * ey;
              if (ed2 > 520 * 520) continue;
              var ed = Math.sqrt(ed2);
              var aimDiff = Math.abs(angDiff(e.turret, Math.atan2(ey, ex)));
              var ready = aimDiff / TURRET_RATE + Math.max(0, e.cooldown);
              var flight = ed / SHELL_SPD;
              if (ready + flight < 1.15 && los(e.x, e.y, px, py)) {
                pen += (1.15 - ready - flight) * 240 * (1 - ed / 620);
                if (aimDiff < 0.09 && e.cooldown < 0.15) pen += 420;
              }
            }
          }
        }
        // 3) 地形：开阔度、死角
        var ex2 = pX[base + PSTEPS], ey2 = pY[base + PSTEPS];
        var cell = ((ey2 / CELL) | 0) * COLS + ((ex2 / CELL) | 0);
        var clear = distF[cell];
        if (clear < 48) pen += (48 - clear) * 3.2;
        var wc = 0, ec = (ex2 / CELL) | 0, er = (ey2 / CELL) | 0;
        for (var wr = er - 1; wr <= er + 1; wr++) {
          for (var wcc = ec - 1; wcc <= ec + 1; wcc++) {
            if (wr < 0 || wcc < 0 || wr >= ROWS || wcc >= COLS || walls[wr * COLS + wcc]) wc++;
          }
        }
        if (wc >= 6) pen += 140;
        if (wc >= 7) pen += 200;
        // 4) 与敌距离：太近反应不及，太远打不着
        for (var si2 = 0; si2 < alive.length; si2++) {
          var ee = alive[si2];
          var ddx2 = ex2 - ee.x, ddy2 = ey2 - ee.y;
          var dd = Math.sqrt(ddx2 * ddx2 + ddy2 * ddy2);
          if (dd < 95) pen += (95 - dd) * 5.5;
          else if (dd > 430) pen += (dd - 430) * 0.4;
        }
        // 5) 进攻几何：对目标有视线；残局压上
        if (tgt) {
          if (los(ex2, ey2, tgt.x, tgt.y)) pen -= 55;
          if (endgame) {
            var td = Math.sqrt((ex2 - tgt.x) * (ex2 - tgt.x) + (ey2 - tgt.y) * (ey2 - tgt.y));
            pen += td * 0.10;
          }
        }
        // 6) 终点机动自由度
        var free = 0;
        for (var m = 0; m < 8; m++) {
          var ma = m * TWO_PI / 8;
          if (!circleWall(ex2 + Math.cos(ma) * 18, ey2 + Math.sin(ma) * 18, TANK_R)) free++;
        }
        pen -= free * 7;
        // 7) 平滑与不可预测性
        pen -= (dx * lastDX + dy * lastDY) * 22;
        pen -= 10 * Math.sin(time * 1.9 + c * 2.399);

        var score = -pen;
        if (score > bestScore) { bestScore = score; bestIdx = c; }
      }
      lastDX = dirX[bestIdx]; lastDY = dirY[bestIdx];
      return { dx: dirX[bestIdx], dy: dirY[bestIdx], idx: bestIdx };
    }

    // ================= 开火决策 =================
    function solveDirect(self, e, tv) {
      var dx0 = e.x - self.x, dy0 = e.y - self.y;
      var d0 = Math.sqrt(dx0 * dx0 + dy0 * dy0);
      if (d0 < 1) return null;
      var t = d0 / SHELL_SPD;
      for (var it = 0; it < 3; it++) {
        var px = e.x + tv.vx * t, py = e.y + tv.vy * t;
        if (isWall(px, py)) { px = e.x; py = e.y; }
        var ang = Math.atan2(py - self.y, px - self.x);
        var mx = self.x + Math.cos(ang) * MUZZLE;
        var my = self.y + Math.sin(ang) * MUZZLE;
        if (!isWall(mx, my)) {
          var r = traceShot(mx, my, ang, e, tv, 240, -1);
          if (r.hitT > 0) return { angle: ang, hitT: r.hitT };
        }
        t = Math.min(2.2, Math.sqrt((px - self.x) * (px - self.x) + (py - self.y) * (py - self.y)) / SHELL_SPD);
      }
      if (tv.vx * tv.vx + tv.vy * tv.vy < 400) {
        var ang2 = Math.atan2(dy0, dx0);
        var mx2 = self.x + Math.cos(ang2) * MUZZLE;
        var my2 = self.y + Math.sin(ang2) * MUZZLE;
        if (!isWall(mx2, my2)) {
          var r2 = traceShot(mx2, my2, ang2, e, tv, 240, -1);
          if (r2.hitT > 0) return { angle: ang2, hitT: r2.hitT };
        }
      }
      return null;
    }

    function heavySearch(self, e, tv, move, t0) {
      var best = null;
      function consider(ang) {
        var mx = self.x + Math.cos(ang) * MUZZLE;
        var my = self.y + Math.sin(ang) * MUZZLE;
        if (isWall(mx, my)) return;
        var r = traceShot(mx, my, ang, e, tv, 220, -1);
        if (r.hitT > 0) {
          var turn = Math.abs(angDiff(self.turret, ang)) / TURRET_RATE;
          var sc = r.hitT + 0.12 * r.bounces + turn * 0.5;
          if (!best || sc < best.sc) best = { ang: ang, sc: sc };
        }
      }
      for (var k = 0; k < 48; k++) {
        consider(k * TWO_PI / 48);
        if ((k & 7) === 7 && now() - t0 > 4.2) break;
      }
      if (best) {
        var base = best.ang;
        for (var a = -7; a <= 7; a++) {
          if (now() - t0 > 4.6) break;
          consider(base + a * 0.02618); // ±10.5°，1.5° 粒度
        }
        var mx = self.x + Math.cos(best.ang) * MUZZLE;
        var my = self.y + Math.sin(best.ang) * MUZZLE;
        var rf = traceShot(mx, my, best.ang, e, tv, 240, move.idx);
        if (rf.hitT > 0 && !rf.unsafe) {
          solution = { angle: best.ang, tid: targetId, kind: 1, born: frameCount, hitT: rf.hitT };
        }
      }
    }

    function fireControl(state, alive, move, t0) {
      var self = selfNow;
      var tgt = null;
      for (var i = 0; i < alive.length; i++) if (alive[i].id === targetId) tgt = alive[i];
      if (!tgt) { solution = null; return { aim: self.turret, fire: false }; }
      var tv = mem[tgt.id] || { vx: 0, vy: 0 };

      var direct = solveDirect(self, tgt, tv);
      if (direct) {
        solution = { angle: direct.angle, tid: targetId, kind: 0, born: frameCount, hitT: direct.hitT };
      } else {
        if (solution && solution.tid === targetId && solution.kind === 1 && frameCount % 6 === 0) {
          var mx0 = self.x + Math.cos(solution.angle) * MUZZLE;
          var my0 = self.y + Math.sin(solution.angle) * MUZZLE;
          var rv = traceShot(mx0, my0, solution.angle, tgt, tv, 230, -1);
          if (rv.hitT < 0) solution = null;
        }
        if ((!solution || solution.tid !== targetId) &&
            frameCount - lastSearchFrame >= 5 && now() - t0 < 3.2) {
          heavySearch(self, tgt, tv, move, t0);
          lastSearchFrame = frameCount;
        }
      }

      var aim;
      if (solution) aim = solution.angle;
      else {
        var dd = Math.sqrt((tgt.x - self.x) * (tgt.x - self.x) + (tgt.y - self.y) * (tgt.y - self.y));
        var tl = dd / SHELL_SPD;
        aim = Math.atan2(tgt.y + tv.vy * tl - self.y, tgt.x + tv.vx * tl - self.x);
      }

      var fire = false;
      if (self.cooldown <= 0.02 && self.shellsAlive < 6 && solution) {
        var ang = self.turret; // 实际出膛方向 = 当前炮塔朝向
        var mx = self.x + Math.cos(ang) * MUZZLE;
        var my = self.y + Math.sin(ang) * MUZZLE;
        if (!isWall(mx, my)) {
          var r = traceShot(mx, my, ang, tgt, tv, 240, move.idx);
          if (r.hitT > 0 && !r.unsafe) fire = true;
        }
      }
      return { aim: aim, fire: fire };
    }

    // ================= 生命周期 =================
    function init(state) {
      buildMap(state.map);
      mem = Object.create(null);
      targetId = null; solution = null;
      lastSearchFrame = -99; frameCount = 0;
      lastDX = 0; lastDY = 0;
    }

    function decide(state) {
      var t0 = now();
      frameCount++;
      selfNow = state.self;
      if (!selfNow.alive) return { dx: 0, dy: 0, aim: selfNow.turret, fire: false };
      if (!walls || mapRef !== state.map) buildMap(state.map);
      var dt = Math.min(0.05, Math.max(0.001, state.frame.dt));
      updateEnemies(state, dt);
      var alive = [];
      for (var i = 0; i < state.enemies.length; i++) {
        if (state.enemies[i].alive) alive.push(state.enemies[i]);
      }
      buildShellTrajectories(state);
      if (frameCount % 6 === 1 || !targetId) pickTarget(state, alive);
      else {
        var still = false;
        for (var j = 0; j < alive.length; j++) if (alive[j].id === targetId) still = true;
        if (!still) pickTarget(state, alive);
      }
      var move = chooseMovement(state, alive, t0);
      var fc = fireControl(state, alive, move, t0);
      var dx = move.dx, dy = move.dy, aim = fc.aim;
      if (!isFinite(dx) || !isFinite(dy)) { dx = 0; dy = 0; }
      if (!isFinite(aim)) aim = selfNow.turret;
      return { dx: dx, dy: dy, aim: aim, fire: !!fc.fire };
    }

    return {
      meta: {
        name: '玄枢·千问',
        authorModel: 'Qwen4-Max',
        version: '1.0',
        intro: '生存为底、银行球为牙：全弹道威胁规避 + 两级弹道搜索 + 开火前全寿命自伤校验，残局掠食。'
      },
      init: init,
      decide: decide
    };
  }

  if (typeof module !== 'undefined' && module.exports) module.exports = createBot;
  else globalThis.createBot = createBot;
})();