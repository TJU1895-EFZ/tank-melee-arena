/**
 * MirrorReaper — 参赛坦克 AI（作者模型：Kimi K3.2 Flash）
 *
 * 策略说明：
 * 1. 生存优先：将所有存活炮弹与敌方潜在炮线按精确子步物理（3px 子步、镜面反弹、最多 6 次）
 *    投射到时空危险网格，配合圆-墙分轴滑墙模拟做 24+1 方向滚动时域路径规划，主动规避交叉火力。
 * 2. 银行球猎杀：1°~2° 粗扫 + 镜面虚像提示角 + 最优候选亚度级精修，结合炮塔转速提前量与敌方
 *    运动不确定度评估全弹道（含多次反弹）击杀概率，收益覆盖所有敌人（借刀杀人/一箭双雕）。
 * 3. 零自伤铁律：绝不向墙内炮口开火；候选弹道要求脱离车身后与静止自身保持 ≥38px 余量，开火前
 *    对“先转后射/先射后转”两种炮塔执行顺序分别做全寿命（4.8s）校验，并与 3 条典型本车移动路径
 *    做同时刻相交检查，同时让移动规划主动规避己方炮弹与待发弹道。
 * 4. 混战走位：用 BFS 战术目标场、视线遮挡位图、敌我距离甜区与交叉火力惩罚在掩体间机动，
 *    远距离拉扯、中距离银行球狙击，既抢击杀分也保名次分。
 */
(function () {
  'use strict';

  var PI = Math.PI;
  var TWO_PI = PI * 2;
  var HALF_PI = PI * 0.5;
  var TURN_RATE = 6 * PI;       // 1080 deg/s
  var TANK_SPEED = 140;
  var TANK_R = 12;
  var SHELL_SPEED = 300;
  var SUB_DT = 0.01;            // 3px / 300px/s
  var MUZZLE = 18;

  // 时空危险网格参数：16px 空间格，0.2s 时间桶，覆盖 3.0s
  var GW = 60, GH = 40;
  var NTIME = 24, TB = 0.1; // 0.1s 时间桶，共覆盖 2.4s
  var GRID_SIZE = GW * GH;
  var DANGER_SIZE = GRID_SIZE * NTIME;

  var OFFSETS_9 = [-0.036, -0.024, -0.014, -0.006, 0, 0.006, 0.014, 0.024, 0.036];

  // 24 方向 + 静止的移动候选
  var NDIR = 24;
  var DIR_COS = new Float64Array(NDIR);
  var DIR_SIN = new Float64Array(NDIR);
  for (var di = 0; di < NDIR; di++) {
    DIR_COS[di] = Math.cos((di / NDIR) * TWO_PI);
    DIR_SIN[di] = Math.sin((di / NDIR) * TWO_PI);
  }

  // 粗扫角度表：2.5° 步长 144 方向预计算三角函数
  var COARSE_C144 = new Float64Array(144), COARSE_S144 = new Float64Array(144);
  for (var ci = 0; ci < 144; ci++) { COARSE_C144[ci] = Math.cos(ci / 144 * TWO_PI); COARSE_S144[ci] = Math.sin(ci / 144 * TWO_PI); }

  // 时间置信与命中宽度查表（瞄准模拟按 step 索引）：越晚命中越容易被机动躲开
  var TC_LUT = new Float64Array(400);
  var INV_SIG2_LUT = new Float64Array(400);
  for (var ti = 0; ti < 400; ti++) {
    var tt = ti * SUB_DT;
    TC_LUT[ti] = 1 / (1 + Math.pow(tt / 1.15, 1.8));
    var sig = 13 + 7 * tt;
    INV_SIG2_LUT[ti] = 1 / (2 * sig * sig);
  }

  function wrapAngle(a) {
    while (a <= -PI) a += TWO_PI;
    while (a > PI) a -= TWO_PI;
    return a;
  }

  function angleDiff(a, b) {
    return wrapAngle(a - b);
  }

  function rotateToward(cur, target, maxStep) {
    var d = angleDiff(target, cur);
    if (d > maxStep) return wrapAngle(cur + maxStep);
    if (d < -maxStep) return wrapAngle(cur - maxStep);
    return wrapAngle(target);
  }

  function nowMs() {
    if (typeof performance !== 'undefined' && performance.now) return performance.now();
    return Date.now();
  }

  function createBot() {
    // ---------- 地图与预计算缓存 ----------
    var cachedMapHash = -1;
    function mapHashCode(mapArr) {
      var h = 2166136261 | 0;
      for (var y = 0; y < 20; y++) {
        var row = mapArr[y] || '';
        for (var x = 0; x < 30; x++) {
          h ^= row.charCodeAt(x) | 0;
          h = Math.imul(h, 16777619);
        }
      }
      return h | 0;
    }
    var walls = new Uint8Array(600);
    var openCells = new Int16Array(600);
    var openCount = 0;
    var cellClearance = new Float32Array(600);
    var cellOpenness = new Float32Array(600);
    var visBits = new Uint32Array(600 * 19); // 600 cells * ceil(600/32)=19 words

    // 复用的内存缓冲
    var danger = new Float32Array(DANGER_SIZE);
    var dangerStatic = new Uint8Array(GRID_SIZE); // 坦克不可站立/贴墙格标记（0=好，1=贴墙，2=重叠墙）
    var epredX = new Float32Array(8 * 32);
    var epredY = new Float32Array(8 * 32);
    var eBestP = new Float64Array(8);
    var simBestT = new Float64Array(8);
    var eThreat = new Float64Array(8);

    var prevEnemyX = new Float64Array(64); // 用简易哈希槽或按 id 存对象
    var enemyHist = Object.create(null);   // id -> {x,y,vx,vy}

    // BFS 缓冲
    var bfsDist = new Int16Array(600);
    var bfsQueue = new Int16Array(600);

    // 移动候选缓存
    var candPathX = new Float32Array(25 * 16);
    var candPathY = new Float32Array(25 * 16);
    var T_STEPS = [0.04, 0.08, 0.12, 0.17, 0.23, 0.30, 0.40, 0.52, 0.65, 0.80, 0.96, 1.12, 1.28, 1.45];

    // 内部状态
    var lastTime = -1;
    var frameCount = 0;
    var lockAngle = 0;
    var lockValid = false;
    var lockBornFrame = -100;
    var lockScore = 0;
    var bestGlobalAngle = 0;
    var bestGlobalScore = 0;
    var goalDist = new Int16Array(600);
    var goalCell = -1;
    var lastMoveX = 0, lastMoveY = 0;
    var fallbackMoveX = 1, fallbackMoveY = 0;
    var shotProbEst = 0;

    function resetMemory() {
      enemyHist = Object.create(null);
      lockValid = false;
      lockBornFrame = -100;
      lastMoveX = 0; lastMoveY = 0;
      goalCell = -1;
      lastTime = -1;
      frameCount = 0;
    }

    // 点是否处于墙格（越界视为墙）
    function isWallPoint(x, y) {
      if (x < 0 || x >= 960 || y < 0 || y >= 640) return true;
      return walls[(((y * 0.03125) | 0) * 30 + ((x * 0.03125) | 0))] === 1;
    }

    // 圆 vs 墙格碰撞检测（最近点距离 < r）
    function circleWall(cx, cy, r) {
      if (cx - r < 0 || cx + r > 960 || cy - r < 0 || cy + r > 640) return true;
      var x0 = ((cx - r) * 0.03125) | 0;
      var x1 = ((cx + r) * 0.03125) | 0;
      var y0 = ((cy - r) * 0.03125) | 0;
      var y1 = ((cy + r) * 0.03125) | 0;
      var rr = r * r;
      for (var gy = y0; gy <= y1; gy++) {
        var rowOff = gy * 30;
        var top = gy * 32, bot = top + 32;
        var ny = cy < top ? top : (cy > bot ? bot : cy);
        var dy = cy - ny;
        for (var gx = x0; gx <= x1; gx++) {
          if (walls[rowOff + gx]) {
            var left = gx * 32, right = left + 32;
            var nx = cx < left ? left : (cx > right ? right : cx);
            var dx = cx - nx;
            if (dx * dx + dy * dy < rr) return true;
          }
        }
      }
      return false;
    }

    // 圆心点精确到格子矩形的最短距离（用于贴墙惩罚）
    function wallClearance(cx, cy) {
      var x0 = (((cx - 48) * 0.03125) | 0);
      var x1 = (((cx + 48) * 0.03125) | 0);
      var y0 = (((cy - 48) * 0.03125) | 0);
      var y1 = (((cy + 48) * 0.03125) | 0);
      if (x0 < 0) x0 = 0; if (y0 < 0) y0 = 0;
      if (x1 > 29) x1 = 29; if (y1 > 19) y1 = 19;
      var best2 = 999999;
      for (var gy = y0; gy <= y1; gy++) {
        var off = gy * 30;
        for (var gx = x0; gx <= x1; gx++) {
          if (walls[off + gx]) {
            var nx = cx < gx * 32 ? gx * 32 : (cx > gx * 32 + 32 ? gx * 32 + 32 : cx);
            var ny = cy < gy * 32 ? gy * 32 : (cy > gy * 32 + 32 ? gy * 32 + 32 : cy);
            var dx = cx - nx, dy = cy - ny;
            var d2 = dx * dx + dy * dy;
            if (d2 < best2) best2 = d2;
          }
        }
      }
      return Math.sqrt(best2);
    }

    function cellIndexOf(x, y) {
      var gx = (x * 0.03125) | 0;
      var gy = (y * 0.03125) | 0;
      if (gx < 0) gx = 0; else if (gx > 29) gx = 29;
      if (gy < 0) gy = 0; else if (gy > 19) gy = 19;
      return gy * 30 + gx;
    }

    function hasLOSCells(c1, c2) {
      if (c1 === c2) return true;
      return (visBits[c1 * 19 + (c2 >> 5)] & (1 << (c2 & 31))) !== 0;
    }

    function hasLOS(x1, y1, x2, y2) {
      return hasLOSCells(cellIndexOf(x1, y1), cellIndexOf(x2, y2));
    }

    // 超级覆盖 Bresenham：检查两格中心连线经过的所有格子是否均为空地
    function lineCellsOpen(c0, c1) {
      var x0 = (c0 % 30) * 32 + 16, y0 = ((c0 / 30) | 0) * 32 + 16;
      var x1 = (c1 % 30) * 32 + 16, y1 = ((c1 / 30) | 0) * 32 + 16;
      var dx = x1 - x0, dy = y1 - y0;
      var steps = Math.max(Math.abs(dx), Math.abs(dy)) / 8 | 0;
      if (steps < 1) steps = 1;
      var sx = dx / steps, sy = dy / steps;
      var px = x0, py = y0;
      for (var i = 1; i <= steps; i++) {
        px += sx; py += sy;
        if (isWallPoint(px, py)) return false;
        // 对粗粒像素步做双点偏移检查，避免斜穿墙角漏检
        if (Math.abs(sx) > Math.abs(sy)) {
          if (isWallPoint(px, py - 5) && isWallPoint(px, py + 5)) return false;
        } else {
          if (isWallPoint(px - 5, py) && isWallPoint(px + 5, py)) return false;
        }
      }
      return !walls[c1];
    }

    function buildMap(mapArr) {
      cachedMapHash = mapHashCode(mapArr);
      walls.fill(0);
      openCount = 0;
      for (var y = 0; y < 20; y++) {
        var row = mapArr[y] || '';
        for (var x = 0; x < 30; x++) {
          var ch = row.charAt(x);
          var isW = (ch === '#' || ch === undefined || ch === '') ? 1 : 0;
          walls[y * 30 + x] = isW;
          if (!isW) openCells[openCount++] = y * 30 + x;
        }
      }
      // 外围兜底为墙（若地图边界不是墙，保证不出界）
      for (var gx = 0; gx < 30; gx++) { walls[gx] = 1; walls[19 * 30 + gx] = 1; }
      for (var gy = 0; gy < 20; gy++) { walls[gy * 30] = 1; walls[gy * 30 + 29] = 1; }

      // 清空 LOS 位图
      visBits.fill(0);

      // 预计算每格的贴墙净空与局部开阔度
      for (var idx = 0; idx < openCount; idx++) {
        var c = openCells[idx];
        var cx = (c % 30) * 32 + 16, cy = ((c / 30) | 0) * 32 + 16;
        var clr = wallClearance(cx, cy);
        cellClearance[c] = clr;
        var gx0 = c % 30, gy0 = (c / 30) | 0;
        var openN = 0;
        for (var oy = -2; oy <= 2; oy++) {
          var ny = gy0 + oy;
          if (ny < 0 || ny >= 20) continue;
          for (var ox = -2; ox <= 2; ox++) {
            var nx = gx0 + ox;
            if (nx < 0 || nx >= 30) continue;
            if (!walls[ny * 30 + nx]) openN++;
          }
        }
        cellOpenness[c] = openN / 25;
      }

      // 预计算格间可见性位图（对称填充）
      for (var a = 0; a < openCount; a++) {
        var ca = openCells[a];
        var base = ca * 19;
        visBits[base + (ca >> 5)] |= (1 << (ca & 31));
        for (var b = a + 1; b < openCount; b++) {
          var cb = openCells[b];
          // 距离超过 700px 也基本能覆盖，全量 Bresenham 也很快（对称减半）
          if (lineCellsOpen(ca, cb)) {
            visBits[base + (cb >> 5)] |= (1 << (cb & 31));
            visBits[cb * 19 + (ca >> 5)] |= (1 << (ca & 31));
          }
        }
      }

      // 静态危险底图（坦克碰撞与贴墙惩罚）：把每个 16px 子格中心做圆-墙检查
      dangerStatic.fill(0);
      for (var gy2 = 0; gy2 < GH; gy2++) {
        for (var gx2 = 0; gx2 < GW; gx2++) {
          var px = gx2 * 16 + 8, py = gy2 * 16 + 8;
          if (circleWall(px, py, 12.6)) dangerStatic[gy2 * GW + gx2] = 2;
          else if (circleWall(px, py, 14.5)) dangerStatic[gy2 * GW + gx2] = 1;
        }
      }
    }

    // 与赛场分轴滑墙一致的移动模拟（无分配，结果写入 simOutX/simOutY）
    var simOutX = 0, simOutY = 0;
    function simMoveInto(x, y, dx, dy, dist) {
      var len = Math.sqrt(dx * dx + dy * dy);
      if (len < 1e-6 || dist <= 0) { simOutX = x; simOutY = y; return; }
      var mx = (dx / len) * dist;
      var my = (dy / len) * dist;
      var n = ((dist * 0.15) | 0) + 1; // dist=5.6px 时 n=1；长步长自动细分
      var sx = mx / n, sy = my / n;
      for (var i = 0; i < n; i++) {
        var nx = x + sx;
        if (!circleWall(nx, y, 12)) x = nx;
        var ny = y + sy;
        if (!circleWall(x, ny, 12)) y = ny;
      }
      simOutX = x; simOutY = y;
    }

    // 向时空危险网格撒布一条弹道（支持初速度分量、起始时间、时长、强度、起始反弹数）
    // skipSec：前 skipSec 秒只推进不撒布（用于跳过己方炮弹刚出膛的近身段）
    function splatShellTraj(x, y, ux, uy, tStart, maxTime, strength, initBounces, skipSec) {
      var len = Math.sqrt(ux * ux + uy * uy);
      if (len < 1e-6) return;
      ux /= len; uy /= len;
      var sx = ux * 3, sy = uy * 3; // 每子步 3px
      var bounces = initBounces | 0;
      var totalSteps = (maxTime / SUB_DT) | 0;
      var skipSteps = skipSec ? (skipSec / SUB_DT) | 0 : 0;
      var maxGridT = NTIME * TB;

      for (var step = 0; step < totalSteps; step++) {
        var nx = x + sx, ny = y + sy;
        if (isWallPoint(nx, ny)) {
          if (bounces >= 6) return;
          bounces++;
          if (!isWallPoint(x, ny)) {
            ux = -ux; sx = -sx;
          } else if (!isWallPoint(nx, y)) {
            uy = -uy; sy = -sy;
          } else {
            ux = -ux; uy = -uy; sx = -sx; sy = -sy;
          }
        } else {
          x = nx; y = ny;
        }
        if (isWallPoint(x, y)) return;
        if (step < skipSteps) continue;

        // 绝对发生时间 = 起始延迟 + 已推进物理子步对应的真实时间（绝不错位）
        var t = tStart + (step + 1) * SUB_DT;
        if (t >= maxGridT) break;
        // 前 0.35s 逐子步撒布（3px 间距零空隙），之后每 2 子步（6px）撒布
        var relT = t - tStart;
        if (relT > 0.35 && (step & 1) !== 0) continue;

        var b0 = Math.floor(t / TB);
        if (b0 < 0) b0 = 0;
        if (b0 >= NTIME) break;
        var bPrev = b0 - 1;
        var bNext = b0 + 1;
        var hasPrev = bPrev >= 0, hasNext = bNext < NTIME;

        var gx = (x * 0.0625) | 0;
        var gy = (y * 0.0625) | 0;
        if (gx < 1 || gx >= GW - 1 || gy < 1 || gy >= GH - 1) continue;

        var base0 = b0 * GRID_SIZE;
        var baseP = hasPrev ? bPrev * GRID_SIZE : base0;
        var baseN = hasNext ? bNext * GRID_SIZE : base0;

        // 本格全量写入（真实致死半径仅 15px），相邻时间桶 0.28 形成时间晕轮防跨桶漏报
        var c0 = gy * GW + gx;
        danger[base0 + c0] += strength;
        if (hasPrev) danger[baseP + c0] += strength * 0.28;
        if (hasNext) danger[baseN + c0] += strength * 0.28;
      }
    }

    // 查询 (x, y, t) 处的危险值：按真实命中半径加权的 3x3 邻域取最大；时间上取插值与本桶较大者
    // 空间核：中心 1.0，正交邻格 0.42，对角邻格 0.18 → 有效高危半径约 18~22px，不会在走廊里误涂大片假危险
    function queryDanger(x, y, t) {
      var gx = (x * 0.0625) | 0;
      var gy = (y * 0.0625) | 0;
      if (gx < 1) gx = 1; else if (gx >= GW - 1) gx = GW - 2;
      if (gy < 1) gy = 1; else if (gy >= GH - 1) gy = GH - 2;
      var tbPos = t / TB;
      var b0 = Math.floor(tbPos);
      var frac = tbPos - b0;
      if (b0 < 0) { b0 = 0; frac = 0; }
      if (b0 >= NTIME - 1) { b0 = NTIME - 2; frac = 1; }
      var base0 = b0 * GRID_SIZE;
      var base1 = (b0 + 1) * GRID_SIZE;
      var max0 = 0, max1 = 0;
      for (var yy = -1; yy <= 1; yy++) {
        var ro2 = (gy + yy) * GW + gx;
        var wy = yy === 0 ? 1.0 : 0.42;
        for (var xx = -1; xx <= 1; xx++) {
          var w = wy * (xx === 0 ? 1.0 : 0.42);
          var idx = ro2 + xx;
          var v0 = danger[base0 + idx] * w;
          if (v0 > max0) max0 = v0;
          var v1 = danger[base1 + idx] * w;
          if (v1 > max1) max1 = v1;
        }
      }
      var lerp = max0 + (max1 - max0) * frac;
      return lerp > max0 ? lerp : max0;
    }

    function buildDangerGrid(state, self, enemies, shells, tNow) {
      danger.fill(0);

      // 1) 场上所有存活炮弹（最高优先级，含我们自己的）
      for (var i = 0; i < shells.length; i++) {
        var s = shells[i];
        if (!s) continue;
        var bnc = s.bounces || 0;
        if (bnc > 6) continue;
        var wShell = (s.owner === self.id) ? 2.0 : 1.5;
        splatShellTraj(s.x, s.y, s.vx, s.vy, 0, 2.6, wShell, bnc);
      }

      // 2) 敌方潜在开火威胁：沿当前炮塔朝向 + 直接对准我方附近的角度
      var sx = self.x, sy = self.y;
      for (var j = 0; j < enemies.length; j++) {
        var e = enemies[j];
        if (!e || !e.alive) continue;
        var dx = sx - e.x, dy = sy - e.y;
        var dist2 = dx * dx + dy * dy;
        if (dist2 > 680 * 680) continue;
        var cd = e.cooldown > 0 ? e.cooldown : 0;
        var dist = Math.sqrt(dist2);

        // 炮管当前指向的弹道（敌人可能正在瞄我们或别人，都是真实风险）
        var ux = Math.cos(e.turret), uy = Math.sin(e.turret);
        var mx = e.x + ux * MUZZLE, my = e.y + uy * MUZZLE;
        if (!isWallPoint(mx, my)) {
          var alignUs = Math.abs(angleDiff(e.turret, Math.atan2(dy, dx)));
          var w = alignUs < 0.25 ? 0.42 : (alignUs < 0.7 ? 0.26 : 0.13);
          splatShellTraj(mx, my, ux, uy, cd, 2.3, w, 0);
        }

        // 直接瞄准我方（考虑炮塔转速可达时间）的扇面威胁
        if (dist < 520) {
          var angToUs = Math.atan2(dy, dx);
          var turnNeed = Math.abs(angleDiff(angToUs, e.turret)) / TURN_RATE;
          var t0 = cd > turnNeed ? cd : turnNeed;
          var wAim = dist < 280 ? 0.3 : 0.2;
          for (var k = -1; k <= 1; k++) {
            var a = angToUs + k * 0.075;
            var ca = Math.cos(a), sa = Math.sin(a);
            var mxx = e.x + ca * MUZZLE, myy = e.y + sa * MUZZLE;
            if (!isWallPoint(mxx, myy)) {
              splatShellTraj(mxx, myy, ca, sa, t0, 2.1, wAim, 0);
            }
          }
        }
      }
    }

    // 生成敌方预测位置采样表（每 0.1s 一个点，考虑速度衰减与墙体阻挡）
    function buildEnemyPredictions(enemies, tTurn) {
      var n = 0;
      for (var i = 0; i < enemies.length; i++) {
        var e = enemies[i];
        if (!e || !e.alive) continue;
        var hist = enemyHist[e.id];
        var vx = 0, vy = 0;
        if (hist) { vx = hist.vx; vy = hist.vy; }
        // 限制速度估计上限
        var sp = Math.sqrt(vx * vx + vy * vy);
        if (sp > 150) { vx = vx * 150 / sp; vy = vy * 150 / sp; }
        var ex0 = e.x, ey0 = e.y;
        var base = n * 32;
        for (var s = 0; s < 32; s++) {
          var t = s * 0.1 + tTurn;
          // 位移因子：t=0 处斜率恰为 1（即时匹配当前速度），随后平滑收敛（模拟对手变向躲避）
          var factor = (1 - Math.exp(-t * 1.4)) / 1.4;
          var px = ex0 + vx * factor;
          var py = ey0 + vy * factor;
          if (isWallPoint(px, py)) {
            if (!isWallPoint(px, ey0)) py = ey0;
            else if (!isWallPoint(ex0, py)) px = ex0;
            else { px = ex0; py = ey0; }
          }
          epredX[base + s] = px;
          epredY[base + s] = py;
        }
        n++;
        if (n >= 8) break;
      }
      return n;
    }

    // 完整瞄准弹道仿真：返回该角度的期望击杀得分（0~100+），并记录最佳命中详情
    var simBestEnemyIdx = -1;
    var simBestHitT = 0;
    var simKillProb = 0;
    var simMinSelfD = 999;

    function simAimShot(mx0, my0, ux, uy, selfX, selfY, maxT, enemyCount, turnSteps, collectDetail) {
      if (isWallPoint(mx0, my0)) return 0;
      var x = mx0, y = my0;
      var sx = ux * 3, sy = uy * 3;
      var bounces = 0;
      var totalSteps = (maxT / SUB_DT) | 0;
      if (totalSteps > 390) totalSteps = 390;

      // eBestP 这里暂存每个敌人的最小距离平方（bestD2），eBestT 存对应步号
      for (var e = 0; e < enemyCount; e++) { eBestP[e] = 1e12; }
      var eBestT = simBestT;
      var leftBody = false;

      // 每 2 个子步（6px）采样一次位置做距离评估；反弹子步也计入，无漏检风险（命中半径 15px）
      for (var step = 0; step < totalSteps; step++) {
        var nx = x + sx, ny = y + sy;
        if (isWallPoint(nx, ny)) {
          if (bounces >= 6) break;
          bounces++;
          if (!isWallPoint(x, ny)) {
            ux = -ux; sx = -sx;
          } else if (!isWallPoint(nx, y)) {
            uy = -uy; sy = -sy;
          } else {
            ux = -ux; uy = -uy; sx = -sx; sy = -sy;
          }
        } else {
          x = nx; y = ny;
        }
        if (isWallPoint(x, y)) break;

        // 自身安全校验（6px 步长下每 2 子步查一次足够灵敏，留 36px 大余量）
        if ((step & 1) === 0) {
          var dsx = x - selfX, dsy = y - selfY;
          var dSelf2 = dsx * dsx + dsy * dsy;
          if (!leftBody) {
            if (dSelf2 >= 2304) leftBody = true;
            else if (dSelf2 < 324 || step > 28) return 0;
          } else if (dSelf2 < 1296) {
            return 0;
          }

          if (step >= 2) {
            var si = ((step + turnSteps) * 0.1) | 0;
            if (si > 31) si = 31;
            for (var i = 0; i < enemyCount; i++) {
              var b = i * 32 + si;
              var dx = x - epredX[b], dy = y - epredY[b];
              var d2 = dx * dx + dy * dy;
              if (d2 < eBestP[i]) {
                eBestP[i] = d2;
                eBestT[i] = step;
              }
            }
          }
        }
      }

      var missAll = 1;
      var bestI = -1, bestP = 0;
      for (var j = 0; j < enemyCount; j++) {
        var dMin2 = eBestP[j];
        if (dMin2 < 3600) {
          var st = eBestT[j];
          var pj = TC_LUT[st] * Math.exp(-dMin2 * INV_SIG2_LUT[st]);
          if (pj > 0.95) pj = 0.95;
          eBestP[j] = pj;
          missAll *= (1 - pj);
          if (pj > bestP) { bestP = pj; bestI = j; }
        } else {
          eBestP[j] = 0;
        }
      }
      var killP = 1 - missAll;
      simKillProb = killP;
      simBestEnemyIdx = bestI;
      return killP * 100;
    }

    // 收集候选角度并评估（粗扫 + 精确提示角）
    var hintAngles = new Float64Array(512);
    var hintCount = 0;

    function addHintAngle(a) {
      if (hintCount < 512) {
        hintAngles[hintCount++] = wrapAngle(a);
      }
    }

    // 维护前 K 名候选（固定数组，无分配）
    var TOPK = 14;
    var topAngles = new Float64Array(TOPK);
    var topScores = new Float64Array(TOPK);

    function pushTopK(ang, score) {
      // 找最低位或空位
      var minIdx = 0, minVal = topScores[0];
      for (var i = 1; i < TOPK; i++) {
        if (topScores[i] < minVal) { minVal = topScores[i]; minIdx = i; }
      }
      if (score > minVal) {
        topScores[minIdx] = score;
        topAngles[minIdx] = wrapAngle(ang);
      }
    }

    function runAimSearch(state, self, enemies, budgetDeadline) {
      // 活跃敌人紧凑列表（最多 7 个）用于模拟
      scratchEnemies.length = 0;
      for (var i = 0; i < enemies.length; i++) {
        if (enemies[i] && enemies[i].alive) scratchEnemies.push(enemies[i]);
      }
      var activeE = scratchEnemies;
      var eCount = buildEnemyPredictions(activeE, 0); // turnSteps 后面按角度偏移处理
      if (eCount === 0) {
        bestGlobalScore = 0;
        shotProbEst = 0;
        return self.turret;
      }

      // 注意：buildEnemyPredictions 以 tTurn=0 生成 32 个采样；在模拟中用 turnSteps 平移索引
      hintCount = 0;
      topScores.fill(0);
      topAngles.fill(0);
      var mx = self.x, my = self.y;

      // 精确直射提示角（含一点提前量补偿）
      for (var j = 0; j < eCount; j++) {
        var e = activeE[j];
        var leadT = Math.sqrt((e.x - mx) * (e.x - mx) + (e.y - my) * (e.y - my)) / SHELL_SPEED;
        var h = enemyHist[e.id];
        var tx = e.x + (h ? h.vx * leadT * 0.55 : 0);
        var ty = e.y + (h ? h.vy * leadT * 0.55 : 0);
        var baseAng = Math.atan2(ty - my, tx - mx);
        addHintAngle(baseAng);
        addHintAngle(baseAng + 0.012);
        addHintAngle(baseAng - 0.012);

        // 1 次反弹镜面虚像提示：只对真实墙格表面做镜像（竖直面 x=k*32，水平面 y=k*32），候选少而准
        var minWX = Math.max(1, ((Math.min(mx, e.x) - 160) * 0.03125) | 0);
        var maxWX = Math.min(28, ((Math.max(mx, e.x) + 160) * 0.03125) | 0);
        var minWY = Math.max(1, ((Math.min(my, e.y) - 160) * 0.03125) | 0);
        var maxWY = Math.min(18, ((Math.max(my, e.y) + 160) * 0.03125) | 0);
        for (var wxi = minWX; wxi <= maxWX && hintCount < 110; wxi++) {
          for (var wyi = minWY; wyi <= maxWY && hintCount < 110; wyi++) {
            if (!walls[wyi * 30 + wxi]) continue;
            // 左/右竖直墙面（镜面另一侧必须是空地）
            if (wxi > 1 && !walls[wyi * 30 + wxi - 1] && mx < wxi * 32) {
              var exL = 2 * (wxi * 32) - e.x;
              if (exL > 32 && exL < 928) addHintAngle(Math.atan2(e.y - my, exL - mx));
            }
            if (wxi < 28 && !walls[wyi * 30 + wxi + 1] && mx > (wxi + 1) * 32) {
              var exR = 2 * ((wxi + 1) * 32) - e.x;
              if (exR > 32 && exR < 928) addHintAngle(Math.atan2(e.y - my, exR - mx));
            }
            // 上/下水平墙面
            if (wyi > 1 && !walls[(wyi - 1) * 30 + wxi] && my < wyi * 32) {
              var eyT = 2 * (wyi * 32) - e.y;
              if (eyT > 32 && eyT < 608) addHintAngle(Math.atan2(eyT - my, e.x - mx));
            }
            if (wyi < 18 && !walls[(wyi + 1) * 30 + wxi] && my > (wyi + 1) * 32) {
              var eyB = 2 * ((wyi + 1) * 32) - e.y;
              if (eyB > 32 && eyB < 608) addHintAngle(Math.atan2(eyB - my, e.x - mx));
            }
          }
        }
      }

      var turret = self.turret;
      var bestAng = lockValid ? lockAngle : turret;
      var bestSc = -1;
      var maxT = 2.85;

      // 1) 粗扫：固定 144 方向（2.5° 步长），工作量恒定；每 32 条做一次紧急时间断点检查
      var cArrC = COARSE_C144, cArrS = COARSE_S144;
      var cLimit = 144;
      for (var ci2 = 0; ci2 < cLimit; ci2++) {
        if ((ci2 & 31) === 31 && nowMs() > budgetDeadline) break;
        var ca = cArrC[ci2], sa = cArrS[ci2];
        var a = ci2 * (TWO_PI / cLimit);
        var mmx = mx + ca * MUZZLE, mmy = my + sa * MUZZLE;
        var turnT = Math.abs(angleDiff(a, turret)) / TURN_RATE;
        var turnSteps = Math.round(turnT * 100);
        var sc = simAimShot(mmx, mmy, ca, sa, mx, my, maxT, eCount, turnSteps, false);
        if (sc > 0) {
          // 偏好接近当前炮塔朝向与已有锁定角（减少甩枪振荡）
          var tDiff = Math.abs(angleDiff(a, turret));
          var lDiff = lockValid ? Math.abs(angleDiff(a, lockAngle)) : 10;
          var bonus = (tDiff < 0.12 ? 1.8 : 0) + (lDiff < 0.12 ? 2.5 : 0) - tDiff * 1.5;
          sc += bonus;
          pushTopK(a, sc);
          if (sc > bestSc) { bestSc = sc; bestAng = a; }
        }
      }

      // 2) 提示角评估（固定全量，仅保留 6ms 极端超时保险以保证结果可复现）
      var hLimit = nowMs() < budgetDeadline ? hintCount : Math.min(hintCount, 36);
      for (var hI = 0; hI < hLimit; hI++) {
        if ((hI & 15) === 15 && nowMs() > budgetDeadline) break;
        var ha = hintAngles[hI];
        var hc = Math.cos(ha), hs = Math.sin(ha);
        var hmx = mx + hc * MUZZLE, hmy = my + hs * MUZZLE;
        var hTurnT = Math.abs(angleDiff(ha, turret)) / TURN_RATE;
        var hsc = simAimShot(hmx, hmy, hc, hs, mx, my, maxT, eCount, Math.round(hTurnT * 100), false);
        if (hsc > 0) {
          var htDiff = Math.abs(angleDiff(ha, turret));
          var hlDiff = lockValid ? Math.abs(angleDiff(ha, lockAngle)) : 10;
          hsc += (htDiff < 0.12 ? 1.8 : 0) + (hlDiff < 0.12 ? 2.5 : 0) - htDiff * 1.5;
          pushTopK(ha, hsc);
          if (hsc > bestSc) { bestSc = hsc; bestAng = ha; }
        }
      }

      // 3) 对 Top-K 候选做局部精修（±2.2°）+ 锁定角邻域精修
      var offsets = OFFSETS_9;
      var topKUse = nowMs() < budgetDeadline ? TOPK : 6;
      for (var k = 0; k < topKUse; k++) {
        if (topScores[k] <= 0) continue;
        var ka = topAngles[k];
        for (var o = 0; o < 9; o++) {
          if (o === 4) continue; // 原角已算过
          var ra = wrapAngle(ka + offsets[o]);
          var rc = Math.cos(ra), rs = Math.sin(ra);
          var rmx = mx + rc * MUZZLE, rmy = my + rs * MUZZLE;
          var rtDiff = Math.abs(angleDiff(ra, turret));
          var rlDiff = lockValid ? Math.abs(angleDiff(ra, lockAngle)) : 10;
          var rTurnT = rtDiff / TURN_RATE;
          var rsc = simAimShot(rmx, rmy, rc, rs, mx, my, maxT, eCount, Math.round(rTurnT * 100), false);
          if (rsc > 0) {
            rsc += (rtDiff < 0.12 ? 1.8 : 0) + (rlDiff < 0.12 ? 2.5 : 0) - rtDiff * 1.5;
            if (rsc > bestSc) { bestSc = rsc; bestAng = ra; }
          }
        }
        if (budgetDeadline && nowMs() > budgetDeadline) break;
      }

      // 4) 围绕当前锁定角做局部跟踪精修（±4°，步长 0.25°），平滑咬住移动目标
      var localBestA = lockAngle, localBestS = -1;
      var stillInBudget = nowMs() < budgetDeadline;
      if (lockValid && stillInBudget) {
        for (var lo = -16; lo <= 16; lo++) {
          var la = wrapAngle(lockAngle + lo * 0.0043636);
          var lc = Math.cos(la), ls = Math.sin(la);
          var lmx = mx + lc * MUZZLE, lmy = my + ls * MUZZLE;
          var lTurnT = Math.abs(angleDiff(la, turret)) / TURN_RATE;
          var lsc = simAimShot(lmx, lmy, lc, ls, mx, my, maxT, eCount, Math.round(lTurnT * 100), false);
          if (lsc > 0) {
            lsc += 2.2 - Math.abs(angleDiff(la, turret)) * 1.2 - Math.abs(lo) * 0.015;
            if (lsc > localBestS) { localBestS = lsc; localBestA = la; }
          }
        }
      }

      bestGlobalAngle = bestAng;
      bestGlobalScore = Math.max(0, bestSc);

      // 锁定逻辑：现有锁定仍有效且不被全局最优大幅超越时，平滑跟踪锁定角；否则切换新锁定
      if (lockValid && frameCount - lockBornFrame <= 28 && localBestS > 0 && !(bestSc > localBestS * 1.25 + 4)) {
        lockAngle = localBestA;
        lockScore = localBestS;
      } else if (bestSc > 0) {
        // 新锁定再对 bestAng 做一次 ±1°（步长 0.1°）精细收敛，保证炮塔对准最优解
        var fineA = bestAng, fineS = bestSc;
        var fMax = nowMs() < budgetDeadline ? 10 : 0;
        for (var fo = -fMax; fo <= fMax; fo++) {
          if (fo === 0) continue;
          var fa = wrapAngle(bestAng + fo * 0.0017453); // 0.1°
          var fc = Math.cos(fa), fs = Math.sin(fa);
          var fmx = mx + fc * MUZZLE, fmy = my + fs * MUZZLE;
          var ftT = Math.abs(angleDiff(fa, turret)) / TURN_RATE;
          var fsc = simAimShot(fmx, fmy, fc, fs, mx, my, maxT, eCount, Math.round(ftT * 100), false);
          if (fsc > 0) {
            fsc += 1.0 - Math.abs(angleDiff(fa, turret)) * 1.5 - Math.abs(fo) * 0.005;
            if (fsc > fineS) { fineS = fsc; fineA = fa; }
          }
        }
        lockAngle = fineA;
        lockScore = fineS;
        lockBornFrame = frameCount;
        lockValid = true;
      } else {
        lockValid = false;
      }

      // 评估当前锁定角的实际命中概率（不额外加瞄准偏好分）
      if (lockValid) {
        var lcF = Math.cos(lockAngle), lsF = Math.sin(lockAngle);
        var ltF = Math.abs(angleDiff(lockAngle, turret)) / TURN_RATE;
        simAimShot(mx + lcF * MUZZLE, my + lsF * MUZZLE, lcF, lsF, mx, my, maxT, eCount, Math.round(ltF * 100), true);
        shotProbEst = simKillProb;
      } else {
        shotProbEst = 0;
      }
      return lockValid ? lockAngle : bestGlobalAngle;
    }

    // 在指定角度模拟“炮弹全寿命 vs 多种自车移动路径”的精确相交检查
    // 同时校验命中收益是否仍然达标。返回 true 表示开火安全且值得。
    var V_SAMPLES = 124, V_SDT = 0.04; // 4.88s 覆盖炮弹几乎全寿命
    var vLastMX = 99, vLastMY = 99, vPathFrame = -1;
    var vPathX = new Float64Array(3 * V_SAMPLES);
    var vPathY = new Float64Array(3 * V_SAMPLES);
    var scratchEnemies = [];

    function verifyFireAngle(angle, self, enemies, moveX, moveY, dt, minProb) {
      var ux = Math.cos(angle), uy = Math.sin(angle);
      var mx = self.x + ux * MUZZLE, my = self.y + uy * MUZZLE;
      if (isWallPoint(mx, my)) return false;

      // 预生成我方位置时间线（若与上次调用同一移动向量则直接复用，一帧内多次校验零重复计算）
      if (moveX !== vLastMX || moveY !== vLastMY || vPathFrame !== frameCount) {
        vLastMX = moveX; vLastMY = moveY; vPathFrame = frameCount;
        for (var m = 0; m < 3; m++) {
          var px = self.x, py = self.y;
          vPathX[m * V_SAMPLES] = px;
          vPathY[m * V_SAMPLES] = py;
          for (var s = 1; s < V_SAMPLES; s++) {
            var tt = (s - 1) * V_SDT;
            var mdx = 0, mdy = 0;
            if (m === 0 && tt < 1.45) { mdx = moveX; mdy = moveY; }
            else if (m === 1 && tt < 0.6) { mdx = -moveX; mdy = -moveY; }
            else if (m === 2) {
              if (tt < 0.5) { mdx = moveX; mdy = moveY; }
              else if (tt < 1.3) { mdx = -moveY; mdy = moveX; }
            }
            simMoveInto(px, py, mdx, mdy, TANK_SPEED * V_SDT);
            px = simOutX; py = simOutY;
            vPathX[m * V_SAMPLES + s] = px;
            vPathY[m * V_SAMPLES + s] = py;
          }
        }
      }

      // 预生成敌方位置预测（炮塔已就位）
      scratchEnemies.length = 0;
      for (var i = 0; i < enemies.length; i++) {
        if (enemies[i] && enemies[i].alive) scratchEnemies.push(enemies[i]);
      }
      var eCount = buildEnemyPredictions(scratchEnemies, 0);

      // 模拟炮弹全寿命（最多 6 次反弹或 4.8s）
      var x = mx, y = my;
      var sx = ux * 3, sy = uy * 3;
      var bounces = 0;
      var maxSteps = 480;
      var leftBody = false;
      for (var e = 0; e < eCount; e++) eBestP[e] = 1e12;

      for (var step = 0; step < maxSteps; step++) {
        var nx = x + sx, ny = y + sy;
        if (isWallPoint(nx, ny)) {
          if (bounces >= 6) break;
          bounces++;
          if (!isWallPoint(x, ny)) { ux = -ux; sx = -sx; }
          else if (!isWallPoint(nx, y)) { uy = -uy; sy = -sy; }
          else { ux = -ux; uy = -uy; sx = -sx; sy = -sy; }
        } else {
          x = nx; y = ny;
        }
        if (isWallPoint(x, y)) break;

        var t = (step + 1) * SUB_DT;
        // 自身静止安全（炮口出膛 48px 后才启用 38px 余量检查）
        var dsx = x - self.x, dsy = y - self.y;
        var dSelf2 = dsx * dsx + dsy * dsy;
        if (!leftBody) {
          if (dSelf2 >= 2304) leftBody = true;
          else if (dSelf2 < 324 || step > 28) return false;
        } else if (dSelf2 < 1444) {
          return false;
        }

        // 我方多路径同时刻相交校验（覆盖炮弹全寿命前 4.88s，每 0.02s 检查一次）
        if (step % 2 === 0) {
          var si2 = Math.round(t / V_SDT);
          if (si2 >= V_SAMPLES) si2 = V_SAMPLES - 1;
          var minSafe2 = t < 0.12 ? 306 : 676; // 26px 路径余量
          for (var m2 = 0; m2 < 3; m2++) {
            var px2 = vPathX[m2 * V_SAMPLES + si2], py2 = vPathY[m2 * V_SAMPLES + si2];
            var pdx = x - px2, pdy = y - py2;
            if (pdx * pdx + pdy * pdy < minSafe2) return false;
          }
        }

        // 敌方命中统计：先记最小距离平方，循环外再统一算 exp
        if (step >= 2 && (step & 1) === 0) {
          var esi = ((t * 10) | 0);
          if (esi > 31) esi = 31;
          for (var i2 = 0; i2 < eCount; i2++) {
            var b = i2 * 32 + esi;
            var edx = x - epredX[b], edy = y - epredY[b];
            var ed2 = edx * edx + edy * edy;
            if (ed2 < eBestP[i2]) {
              eBestP[i2] = ed2;
              simBestT[i2] = step < 400 ? step : 399;
            }
          }
        }
      }

      var missAll = 1;
      for (var j = 0; j < eCount; j++) {
        if (eBestP[j] < 3600) {
          var pj = TC_LUT[simBestT[j]] * Math.exp(-eBestP[j] * INV_SIG2_LUT[simBestT[j]]);
          if (pj > 0.95) pj = 0.95;
          missAll *= (1 - pj);
        }
      }
      return (1 - missAll) >= minProb;
    }

    // 计算 1D BFS 到战术目标格的距离场（用于迷宫内导航不脱困）
    function computeGoalField(self, enemies) {
      goalDist.fill(3000);
      // 选主目标敌人：距离我们适中、威胁或脆弱性综合
      var target = null, bestTScore = -1e9;
      for (var i = 0; i < enemies.length; i++) {
        var e = enemies[i];
        if (!e || !e.alive) continue;
        var d = Math.hypot(e.x - self.x, e.y - self.y);
        var sc = -Math.abs(d - 260) * 0.02;
        if (d < 200) sc += 4; // 近敌优先处理或拉开
        if (sc > bestTScore) { bestTScore = sc; target = e; }
      }
      if (!target) {
        goalCell = -1;
        return;
      }

      // 在目标周围挑选甜区狙击位：距离 200~360，少受交叉火力，开阔度适中（预分配数组零 GC）
      goalSrcN = 0;
      for (var k = 0; k < openCount; k++) {
        var c = openCells[k];
        if (dangerStatic[cellIdxToGrid(c)] === 2) continue;
        var cx = (c % 30) * 32 + 16, cy = ((c / 30) | 0) * 32 + 16;
        var tdx = cx - target.x, tdy = cy - target.y;
        var dt = Math.sqrt(tdx * tdx + tdy * tdy);
        if (dt < 170 || dt > 380) continue;
        var score = -Math.abs(dt - 270) * 0.03 + cellOpenness[c] * 6;
        var visCount = 0;
        for (var j = 0; j < enemies.length; j++) {
          var en = enemies[j];
          if (!en || !en.alive) continue;
          if (hasLOSCells(c, cellIndexOf(en.x, en.y))) visCount++;
        }
        score -= visCount >= 2 ? visCount * 5.0 : visCount * 2.0;
        if (visCount === 1) score += 3;
        var sdx = cx - self.x, sdy = cy - self.y;
        score -= Math.sqrt(sdx * sdx + sdy * sdy) * 0.004;
        goalSrcC[goalSrcN] = c;
        goalSrcS[goalSrcN] = score;
        goalSrcN++;
      }
      if (goalSrcN === 0) {
        goalCell = -1;
        return;
      }
      // 取前 6 个最佳目标格做多源 BFS
      var picked = 0;
      for (var ui = 0; ui < goalSrcN; ui++) goalUsed[ui] = 0;
      var head = 0, tail = 0;
      for (var round = 0; round < 6 && picked < goalSrcN; round++) {
        var bestIdx = -1, bestS = -1e9;
        for (var s = 0; s < goalSrcN; s++) {
          if (!goalUsed[s] && goalSrcS[s] > bestS) { bestS = goalSrcS[s]; bestIdx = s; }
        }
        if (bestIdx < 0) break;
        goalUsed[bestIdx] = 1;
        var gc = goalSrcC[bestIdx];
        bfsQueue[tail++] = gc;
        goalDist[gc] = 0;
        picked++;
      }

      while (head < tail) {
        var cur = bfsQueue[head++];
        var nd = goalDist[cur] + 1;
        var cx0 = cur % 30, cy0 = (cur / 30) | 0;
        // 4 邻域 + 对角（避免穿墙：对角要求两邻格均非墙）
        for (var dir = 0; dir < 8; dir++) {
          var ox = dir === 0 ? 1 : dir === 1 ? -1 : dir === 2 ? 0 : dir === 3 ? 0 : dir === 4 ? 1 : dir === 5 ? 1 : dir === 6 ? -1 : -1;
          var oy = dir === 0 ? 0 : dir === 1 ? 0 : dir === 2 ? 1 : dir === 3 ? -1 : dir === 4 ? 1 : dir === 5 ? -1 : dir === 6 ? 1 : -1;
          var nx = cx0 + ox, ny = cy0 + oy;
          if (nx < 1 || nx >= 29 || ny < 1 || ny >= 19) continue;
          var nc = ny * 30 + nx;
          if (walls[nc]) continue;
          if (ox !== 0 && oy !== 0) {
            if (walls[cy0 * 30 + nx] || walls[ny * 30 + cx0]) continue;
          }
          if (cellClearance[nc] < 14) continue;
          if (nd < goalDist[nc]) {
            goalDist[nc] = nd;
            bfsQueue[tail++] = nc;
          }
        }
      }
    }

    function cellIdxToGrid(c) {
      // 32px 地图格中心对应的 16px 危险网格索引
      var gx = (c % 30) * 2, gy = ((c / 30) | 0) * 2;
      return gy * GW + gx;
    }

    var planOutX = 0, planOutY = 0;
    var goalSrcC = new Int16Array(600);
    var goalSrcS = new Float64Array(600);
    var goalUsed = new Uint8Array(600);
    var goalSrcN = 0;
    function planMovement(state, self, enemies, turretAim, probEst, dt) {
      var moveSteps = 14; // 非均匀时间步，近时密（0.04s 起），远时疏（到 1.45s）
      var bestScore = -1e18;
      var bestDX = 0, bestDY = 0;

      // 如果要准备开火，把即将发射的弹道（跳过最初 0.18s 炮口近身段）也放进危险网格，避免走位撞上自己的反弹球
      if (probEst > 0.08 && (self.cooldown <= 0.25 || self.shellsAlive < 2)) {
        var sc = Math.cos(turretAim), ss = Math.sin(turretAim);
        var mmx = self.x + sc * MUZZLE, mmy = self.y + ss * MUZZLE;
        if (!isWallPoint(mmx, mmy)) {
          splatShellTraj(mmx, mmy, sc, ss, Math.max(0, self.cooldown), 2.1, 0.9, 0, 0.18);
        }
      }

      var selfCell = cellIndexOf(self.x, self.y);

      for (var cand = 0; cand < NDIR + 1; cand++) {
        var dx = cand < NDIR ? DIR_COS[cand] : 0;
        var dy = cand < NDIR ? DIR_SIN[cand] : 0;

        var px = self.x, py = self.y;
        var risk = 0;
        var stuckCount = 0;
        var wallHug = 0;
        var baseIdx = cand * 16;
        var prevT = 0;

        for (var s = 0; s < moveSteps; s++) {
          var t = T_STEPS[s];
          var dtS = t - prevT;
          prevT = t;
          simMoveInto(px, py, dx, dy, TANK_SPEED * dtS);
          var nx2 = simOutX, ny2 = simOutY;
          var moved = Math.sqrt((nx2 - px) * (nx2 - px) + (ny2 - py) * (ny2 - py));
          if ((dx !== 0 || dy !== 0) && moved < dtS * TANK_SPEED * 0.45) stuckCount++;
          px = nx2; py = ny2;
          candPathX[baseIdx + s] = px;
          candPathY[baseIdx + s] = py;

          // 危险网格查询
          var d = queryDanger(px, py, t);
          var tw = 2.0 - t * 0.65;
          risk += (d * 110 + d * d * 170) * tw;

          // 贴墙偏好（仅作微小的走廊居中偏好，绝不能盖过弹道危险！）
          var gx16 = (px * 0.0625) | 0, gy16 = (py * 0.0625) | 0;
          if (gx16 < 0 || gx16 >= GW || gy16 < 0 || gy16 >= GH) {
            wallHug += 50;
          } else {
            var dsVal = dangerStatic[gy16 * GW + gx16];
            if (dsVal === 2) wallHug += 2.2;
            else if (dsVal === 1) wallHug += 0.35;
          }
        }

        // 真正顶墙受阻给明显惩罚（sliding 正常滑墙不算顶死）
        risk += (stuckCount > 5 ? (stuckCount - 5) * 10 : 0) + wallHug;

        // 评估路径中途与末端的真实模拟位置上的战术指标
        var tac = 0;
        for (var si = 0; si < 3; si++) {
          var sIdx = si === 0 ? 5 : (si === 1 ? 9 : 13);
          var qx = candPathX[baseIdx + sIdx];
          var qy = candPathY[baseIdx + sIdx];
          var wTac = si === 2 ? 1.2 : 0.7;
          var tacStep = 0;

          var nearestD = 9999;
          var crossfire = 0;
          var aimExposure = 0;

          for (var eI = 0; eI < enemies.length; eI++) {
            var e = enemies[eI];
            if (!e || !e.alive) continue;
            var h = enemyHist[e.id];
            var tAhead = T_STEPS[sIdx];
            var ex = e.x + (h ? h.vx * tAhead : 0);
            var ey = e.y + (h ? h.vy * tAhead : 0);
            var edx = qx - ex, edy = qy - ey;
            var distE = Math.sqrt(edx * edx + edy * edy);
            if (distE < nearestD) nearestD = distE;

            if (distE < 560) {
              var seen = hasLOS(qx, qy, ex, ey);
              if (seen) {
                crossfire++;
                if (distE < 380) {
                  // 敌方炮塔是否指向这个位置
                  var angEnemyToQ = Math.atan2(qy - ey, qx - ex);
                  var ad = Math.abs(angleDiff(e.turret, angEnemyToQ));
                  if (ad < 0.32) {
                    aimExposure += (0.32 - ad) / 0.32 * (e.cooldown < 0.2 ? 2.2 : 1.0) * (distE < 220 ? 1.5 : 1);
                  }
                }
              }
            }
          }

          // 距离甜区：避免贴脸(<120)，也不宜过远(>520)；200~360 最佳
          if (nearestD < 9998) {
            if (nearestD < 110) tacStep -= (110 - nearestD) * 0.16;
            else if (nearestD < 200) tacStep -= (200 - nearestD) * 0.025;
            else if (nearestD <= 360) tacStep += 3.0;
            else if (nearestD > 540) tacStep -= (nearestD - 540) * 0.015;

            // 交叉火力惩罚：被 2 个以上敌人直视极易被集火秒杀；1 个直视可接受
            if (crossfire >= 2) tacStep -= (crossfire - 1) * 24.0;
            else if (crossfire === 1) tacStep += 1.5; // 至少能打到一个目标
            else tacStep += 2.0; // 无视线覆盖 = 掩体保护（可从容发银行球）
            tacStep -= aimExposure * 6.5;
          }

          // 贴墙/贴角机动余量：车心与墙面净距 < 20px 时闪避空间狭小且银行球易弹脸
          var clr = wallClearance(qx, qy);
          if (clr < 20) tacStep -= (20 - clr) * 2.2;

          tac += tacStep * wTac;
        }

        // BFS 战术目标场引导（朝甜区狙击位平滑移动，防卡局部角落）
        var endCell = cellIndexOf(px, py);
        var gHere = goalDist[selfCell], gEnd = goalDist[endCell];
        var navBonus = 0;
        if (gHere < 200 && gEnd < 200) {
          navBonus = (gHere - gEnd) * 1.1 - Math.min(gEnd, 40) * 0.06;
        }

        // 方向承诺/动量：显著惩罚来回掉头，避免在上下两个“都安全”方向间抖动原地抵消
        var mom = 0;
        if (cand === NDIR) {
          mom = -3.0; // 轻微偏好主动机动而非原地发呆
        } else if (lastMoveX !== 0 || lastMoveY !== 0) {
          var dot = dx * lastMoveX + dy * lastMoveY;
          mom = (dot - 1) * 6.0 - (dot < -0.3 ? 5.0 : 0);
        }

        var total = -risk + tac + navBonus + mom;
        if (total > bestScore) {
          bestScore = total;
          bestDX = dx;
          bestDY = dy;
        }
      }

      // 归一化（24 方向本身单位长度，cand=NDIR 时为 0）
      var bl = Math.sqrt(bestDX * bestDX + bestDY * bestDY);
      if (bl > 1e-6) { bestDX /= bl; bestDY /= bl; }
      planOutX = bestDX; planOutY = bestDY;
      return null;
    }

    function fallbackDecision(state, self, enemies, shells) {
      // 异常兜底：向远离最近炮弹/敌人的方向短移，不开火，炮塔保持
      var mx = 0, my = 0;
      for (var i = 0; i < shells.length; i++) {
        var s = shells[i];
        var dx = self.x - s.x, dy = self.y - s.y;
        var d2 = dx * dx + dy * dy;
        if (d2 < 90000 && d2 > 1) {
          var inv = 1 / d2;
          mx += dx * inv * 30000; my += dy * inv * 30000;
        }
      }
      for (var j = 0; j < enemies.length; j++) {
        var e = enemies[j];
        if (!e || !e.alive) continue;
        var ex = self.x - e.x, ey = self.y - e.y;
        var ed2 = ex * ex + ey * ey;
        if (ed2 < 62500 && ed2 > 1) { mx += ex / ed2 * 800; my += ey / ed2 * 800; }
      }
      if (mx === 0 && my === 0) { mx = fallbackMoveX; my = fallbackMoveY; }
      var len = Math.hypot(mx, my);
      if (len < 1e-6) { mx = 1; my = 0; len = 1; }
      fallbackMoveX = mx / len; fallbackMoveY = my / len;
      return { dx: fallbackMoveX, dy: fallbackMoveY, aim: self.turret, fire: false };
    }

    function updateEnemyHistory(enemies, dt, isNewRound) {
      for (var i = 0; i < enemies.length; i++) {
        var e = enemies[i];
        if (!e || !e.alive) {
          if (e && enemyHist[e.id]) enemyHist[e.id].vx = 0, enemyHist[e.id].vy = 0;
          continue;
        }
        var h = enemyHist[e.id];
        if (!h || isNewRound) {
          enemyHist[e.id] = { x: e.x, y: e.y, vx: 0, vy: 0 };
          continue;
        }
        if (dt > 0) {
          var rawVx = (e.x - h.x) / dt;
          var rawVy = (e.y - h.y) / dt;
          var sp = Math.sqrt(rawVx * rawVx + rawVy * rawVy);
          if (sp < 220) {
            h.vx = h.vx * 0.55 + rawVx * 0.45;
            h.vy = h.vy * 0.55 + rawVy * 0.45;
          }
        }
        h.x = e.x; h.y = e.y;
      }
    }

    function coreDecide(state, tStartMs) {
      var self = state.self;
      if (!self || !self.alive) return { dx: 0, dy: 0, aim: self ? self.turret : 0, fire: false };
      var mapArr = state.map || [];
      if (mapHashCode(mapArr) !== cachedMapHash) buildMap(mapArr);

      var dt = (state.frame && state.frame.dt > 0) ? Math.min(state.frame.dt, 0.05) : 1 / 60;
      var time = (state.frame && typeof state.frame.time === 'number') ? state.frame.time : 0;
      var isNewRound = (time < lastTime - 0.01) || (time < 0.3 && lastTime > 1.0);
      lastTime = time;
      if (isNewRound) resetMemory();
      frameCount++;

      var enemies = state.enemies || [];
      var shells = state.shells || [];
      updateEnemyHistory(enemies, dt, isNewRound);

      // 1) 危险网格（所有存活炮弹 + 敌方潜在火力）
      buildDangerGrid(state, self, enemies, shells, time);
      var afterDanger = nowMs();

      // 2) 瞄准搜索（固定工作量为主，4.2ms 紧急刹车防外部卡顿叠加超时）
      var budgetDeadline = tStartMs + 4.2;
      var desiredAim = runAimSearch(state, self, enemies, budgetDeadline);

      // 3) 战术导航场（每 18 帧更新一次或目标丢失时）
      if (frameCount % 18 === 1 || goalDist[cellIndexOf(self.x, self.y)] >= 2900) {
        computeGoalField(self, enemies);
      }

      // 4) 走位规划（同时纳入己方待发弹道）
      planMovement(state, self, enemies, desiredAim, shotProbEst, dt);
      var mdx = planOutX, mdy = planOutY;
      lastMoveX = mdx; lastMoveY = mdy;

      // 5) 开火判定与双重顺序校验
      var fire = false;
      var aimOut = desiredAim;
      var shellsAlive = self.shellsAlive || 0;
      var cooldown = self.cooldown || 0;
      if (lockValid && shellsAlive < 6 && cooldown <= 0.02) {
        var maxTurn = TURN_RATE * dt;
        var turretA = self.turret; // 先发射后转炮塔
        var turretB = rotateToward(self.turret, aimOut, maxTurn); // 先转炮塔后发射
        var diffB = Math.abs(angleDiff(turretB, aimOut));
        // 只有炮塔已基本就位（两种顺序下出膛角接近）才考虑开火
        if (diffB < 0.018 || Math.abs(angleDiff(turretA, aimOut)) < 0.018) {
          var minProb = shellsAlive >= 4 ? 0.25 : (shellsAlive >= 2 ? 0.18 : 0.14);
          // 紧急自卫：近处敌人且炮塔正对着我们时，稍微放宽射击门槛以抢先手
          for (var ei = 0; ei < enemies.length; ei++) {
            var e = enemies[ei];
            if (!e || !e.alive) continue;
            var d2 = (e.x - self.x) * (e.x - self.x) + (e.y - self.y) * (e.y - self.y);
            if (d2 < 260 * 260) {
              var ad = Math.abs(angleDiff(e.turret, Math.atan2(self.y - e.y, self.x - e.x)));
              if (ad < 0.25 && minProb > 0.14) minProb = 0.14;
            }
          }

          var okA = verifyFireAngle(turretA, self, enemies, mdx, mdy, dt, minProb);
          var okB = (Math.abs(angleDiff(turretA, turretB)) < 1e-6) ? okA
            : verifyFireAngle(turretB, self, enemies, mdx, mdy, dt, minProb);
          if (okA && okB) {
            fire = true;
          } else if (shotProbEst > 0.22 && shellsAlive < 4) {
            // 原规划移动方向与己方出膛弹道冲突：用危险网格选出较安全的垂直侧移方向，只对它做一次精确校验
            var perpX = -mdy, perpY = mdx;
            if (mdx === 0 && mdy === 0) { perpX = 1; perpY = 0; }
            var pl = Math.sqrt(perpX * perpX + perpY * perpY) || 1;
            perpX /= pl; perpY /= pl;
            var rPlus = 0, rMinus = 0;
            for (var qs = 1; qs <= 4; qs++) {
              var qd = qs * 0.12;
              rPlus += queryDanger(self.x + perpX * TANK_SPEED * qd, self.y + perpY * TANK_SPEED * qd, qd);
              rMinus += queryDanger(self.x - perpX * TANK_SPEED * qd, self.y - perpY * TANK_SPEED * qd, qd);
            }
            var sgnBest = rPlus <= rMinus ? 1 : -1;
            var tx = perpX * sgnBest, ty = perpY * sgnBest;
            if (verifyFireAngle(turretA, self, enemies, tx, ty, dt, minProb + 0.03)) {
              var okB2 = (Math.abs(angleDiff(turretA, turretB)) < 1e-6) ? true
                : verifyFireAngle(turretB, self, enemies, tx, ty, dt, minProb + 0.03);
              if (okB2) {
                mdx = tx; mdy = ty;
                lastMoveX = mdx; lastMoveY = mdy;
                fire = true;
              }
            }
          }
        }
      }

      return { dx: mdx, dy: mdy, aim: aimOut, fire: fire };
    }

    function probEstHighButBlocked(p) { return p > 0.22; }
    function selfCellIdx(self) { return cellIndexOf(self.x, self.y); }

    return {
      meta: {
        name: 'MirrorReaper',
        authorModel: 'Kimi K3.2 Flash',
        version: '1.0',
        intro: '时空危险网格闪避 + 镜面银行球猎杀 + 全寿命零自伤校验：活得久，也打得狠。'
      },
      init: function (state) {
        resetMemory();
        if (state && state.map) buildMap(state.map);
        if (state && state.enemies) updateEnemyHistory(state.enemies, 1 / 60, true);
        // JIT 全链路预热：用合成迷宫+假敌人+假炮弹在 init 中完整跑 coreDecide，消除开局首帧编译尖刺
        try {
          var wMap = [];
          for (var wy = 0; wy < 20; wy++) {
            var chars = [];
            for (var wx = 0; wx < 30; wx++) {
              chars.push((wx === 0 || wy === 0 || wx === 29 || wy === 19 || (wx % 5 === 0 && wy % 4 !== 2)) ? '#' : '.');
            }
            wMap.push(chars.join(''));
          }
          for (var w = 0; w < 32; w++) {
            var wSelf = { id: '__me', x: 180.37 + (w % 5) * 1.13, y: 300.29 + (w % 3) * 0.71, turret: w * 0.3, cooldown: 0.05, shellsAlive: w % 4, alive: true };
            var wEnemies = [
              { id: '__w1', x: 320.43 + w * 0.7, y: 200.51, turret: 1.0 + w * 0.1, cooldown: 0.2, shellsAlive: 1, alive: true },
              { id: '__w2', x: 640.13, y: 440.67 - w * 0.5, turret: 2.5 - w * 0.05, cooldown: 0.4, shellsAlive: 2, alive: w % 3 !== 0 }
            ];
            var wShells = [
              { x: 260.61, y: 280.13 + w * 3.1, vx: 221.3, vy: 202.4, owner: '__w1', bounces: 1 },
              { x: 400.27, y: 200.89, vx: -211.7, vy: 213.2, owner: '__me', bounces: w % 6 }
            ];
            coreDecide({ map: wMap, frame: { dt: 1 / 60, time: w * (1 / 60), timeLimit: 150 }, self: wSelf, enemies: wEnemies, shells: wShells }, nowMs());
          }
          // 预热后再清空所有内部记忆与地图缓存标记，确保正式局从零干净开始
          resetMemory();
          cachedMapHash = -1;
          if (state && state.map) buildMap(state.map);
          if (state && state.enemies) updateEnemyHistory(state.enemies, 1 / 60, true);
        } catch (we) {
          resetMemory();
          if (state && state.map) buildMap(state.map);
        }
      },
      decide: function (state) {
        var t0 = nowMs();
        try {
          return coreDecide(state, t0);
        } catch (err) {
          try {
            if (state && state.self) {
              return fallbackDecision(state, state.self, state.enemies || [], state.shells || []);
            }
          } catch (e2) { /* ignore */ }
          return { dx: 0, dy: 0, aim: state && state.self ? state.self.turret : 0, fire: false };
        }
      }
    };
  }

  if (typeof module !== 'undefined' && module.exports) module.exports = createBot;
  else globalThis.createBot = createBot;
})();
