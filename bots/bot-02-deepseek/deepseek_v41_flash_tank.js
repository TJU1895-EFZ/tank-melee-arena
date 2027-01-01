/*
 * deepseek_v41_flash_tank.js — 「深闪·游隼」 / DeepSeek-V4.1-Flash
 *
 * 策略说明：
 * 1. 弹道预测完全按任务书物理参数实现：3px 子步、镜面反弹至多 6 次（第 7 次触墙消失）、
 *    角落双轴反转，并把炮塔转速上限与炮口偏移计入射击评分。
 * 2. 每帧用"锁定角局部跟随 + 直射提前量预瞄候选 + 1.5° 粗扫切片 + 近失精修"多级搜索求解
 *    命中角；用对手实测速度沿滑墙外推 3s 未来轨迹来打提前量（直射与银行球通用），
 *    粗扫分 4 帧扫完一圈，并设分段时间预算保证单帧耗时可控。
 * 3. 开火前做保守自伤校验：候选炮弹从炮口到命中后自然反弹死亡（最长约 32s 子步）的完整
 *    寿命内，凡进入自身 19px 安全半径即作废；并同时检查"先移动后开火/旧位置/旧炮塔角"
 *    四种顺序都不自伤，宁可不打也不自杀。
 * 4. 走位用 16 方向 + 停留评分：逐 0.02s 采样未来 1.2s，细数十余种轨迹——真实炮弹（含
 *    自己打出的）与冷却完毕敌人的炮口指向虚拟弹道；致命轨迹按最早致命时刻主导惩罚，
 *    近失距离排斥，叠加空场密度、方向惯性、随机漫游，以及距敌过远时开启的 BFS 狩猎梯度。
 * 5. 混战里优先保命抢名次：只有预测命中、炮塔已对齐且自伤校验全过的解才真正扣扳机。
 *    地图按内容哈希缓存解析；init 内 10 帧带合成炮弹的热机预热 JIT，降低首帧抖动。
 */
(function () {
  'use strict';

  var PI = Math.PI;
  var TAU = PI * 2;

  var CELL = 32;
  var INV_CELL = 1 / 32;
  var TANK_R = 12;
  var TANK_SPEED = 140;
  var MUZZLE = 18;
  var SHELL_SPEED = 300;
  var HIT_R2 = 15 * 15;
  var SUBSTEP = 0.01;
  var SAFE_R2 = 19 * 19;

  var PATH_DT = 0.02;
  var PATH_N = 151; // 3.0s enemy future path
  var SHOT_STEPS = 280; // 2.8s full shell life considered

  // movement planner: 0.02s sampling, 1.2s horizon; shell positions compared at k-1,k,k+1
  // samples to absorb sub-frame timing jitter between tank and shell updates.
  var MOVE_DT = 0.02;
  var MOVE_K = 60; // 1.2s
  var MT = MOVE_K + 1;
  var MOVE_STEP_DIST = TANK_SPEED * MOVE_DT;
  var SUBSTEPS_PER_SAMPLE = 2;
  var MAX_TRAJ = 96;
  var CHECK_R2 = 18.5 * 18.5;
  var NEAR_R = 38;
  var NEAR_R2 = NEAR_R * NEAR_R;

  var COARSE_STEP = PI / 120; // 1.5 deg
  var COARSE_TOTAL = 240;
  var SLICE = 60;

  var _perf = (typeof performance !== 'undefined' && performance &&
    typeof performance.now === 'function') ? performance : null;
  function nowMs() {
    return _perf ? _perf.now() : Date.now();
  }

  function angDiff(a, b) {
    var d = (a - b) % TAU;
    if (d > PI) d -= TAU;
    else if (d < -PI) d += TAU;
    return d;
  }

  // index into enemy path (step substep -> 0.01s -> path 0.02s)
  var pathIdx = new Int32Array(SHOT_STEPS + 4);
  for (var _s = 0; _s < pathIdx.length; _s++) {
    var _i = (_s + 2) >> 1;
    if (_i >= PATH_N) _i = PATH_N - 1;
    pathIdx[_s] = _i;
  }

  function createBot() {
    // ---------------- map ----------------
    var mapRef = null;
    var mapHash = 0;
    var mapCols = 30;
    var mapRows = 20;
    var mapW = 960;
    var mapH = 640;
    var wall = new Uint8Array(600);
    var openField = new Float32Array(600);

    // ---------------- enemy memory ----------------
    var recs = [];

    // ---------------- plan memory ----------------
    var lockedValid = false;
    var lockedAngle = 0;
    var lockedScore = 0;
    var sweepCursor = 0;

    var lastDirX = 0;
    var lastDirY = 0;
    var wanderX = 1;
    var wanderY = 0;
    var wanderTimer = 0;
    var huntActive = false;
    var huntOn = false;
    var gradX = 0;
    var gradY = 0;

    var seed = 0x2545f491;

    function rnd() {
      seed = (seed * 1664525 + 1013904223) >>> 0;
      return seed / 4294967296;
    }

    // ---------------- low level geometry ----------------
    function wallAt(x, y) {
      if (!(x >= 0 && y >= 0 && x < mapW && y < mapH)) return true;
      var c = (x * INV_CELL) | 0;
      var r = (y * INV_CELL) | 0;
      return wall[r * mapCols + c] !== 0;
    }

    function circleHitsWall(cx, cy, rad) {
      var r2 = rad * rad;
      var minC = ((cx - rad) * INV_CELL) | 0;
      var maxC = ((cx + rad) * INV_CELL) | 0;
      var minR = ((cy - rad) * INV_CELL) | 0;
      var maxR = ((cy + rad) * INV_CELL) | 0;
      if (minC < 0) minC = 0;
      if (minR < 0) minR = 0;
      if (maxC >= mapCols) maxC = mapCols - 1;
      if (maxR >= mapRows) maxR = mapRows - 1;
      for (var rr = minR; rr <= maxR; rr++) {
        var top = rr * CELL;
        var bot = top + CELL;
        var rowBase = rr * mapCols;
        for (var cc = minC; cc <= maxC; cc++) {
          if (wall[rowBase + cc] === 0) continue;
          var left = cc * CELL;
          var right = left + CELL;
          var nx = cx < left ? left : (cx > right ? right : cx);
          var ny = cy < top ? top : (cy > bot ? bot : cy);
          var dx = cx - nx;
          var dy = cy - ny;
          if (dx * dx + dy * dy < r2) return true;
        }
      }
      return false;
    }

    var mvX = 0;
    var mvY = 0;
    function moveXY(x, y, ux, uy, dist) {
      var nx = x + ux * dist;
      if (!circleHitsWall(nx, y, TANK_R)) x = nx;
      var ny = y + uy * dist;
      if (!circleHitsWall(x, ny, TANK_R)) y = ny;
      mvX = x;
      mvY = y;
    }

    function ensureMap(map) {
      if (map === mapRef) return;
      var h = 0;
      for (var i = 0; i < map.length; i++) {
        var row = map[i];
        for (var j = 0; j < row.length; j++) {
          h = (h * 33 + row.charCodeAt(j)) | 0;
        }
      }
      if (h === mapHash && mapRef !== null) {
        mapRef = map;
        return;
      }
      mapHash = h;
      parseMap(map);
      mapRef = map;
    }

    function parseMap(map) {
      mapRows = map.length;
      mapCols = map[0].length;
      mapW = mapCols * CELL;
      mapH = mapRows * CELL;
      var n = mapRows * mapCols;
      if (wall.length !== n) wall = new Uint8Array(n);
      for (var r = 0; r < mapRows; r++) {
        var row = map[r];
        var base = r * mapCols;
        for (var c = 0; c < mapCols; c++) {
          wall[base + c] = row.charCodeAt(c) === 35 ? 1 : 0;
        }
      }
      if (openField.length !== n) openField = new Float32Array(n);
      for (var r2 = 0; r2 < mapRows; r2++) {
        for (var c2 = 0; c2 < mapCols; c2++) {
          var idx = r2 * mapCols + c2;
          if (wall[idx]) { openField[idx] = 0; continue; }
          var cnt = 0;
          for (var dr = -2; dr <= 2; dr++) {
            var rr = r2 + dr;
            for (var dc = -2; dc <= 2; dc++) {
              var cc = c2 + dc;
              if (rr < 0 || cc < 0 || rr >= mapRows || cc >= mapCols) continue;
              if (!wall[rr * mapCols + cc]) cnt++;
            }
          }
          openField[idx] = cnt / 25;
        }
      }
      // new map -> forget plans & enemy tracking
      recs.length = 0;
      lockedValid = false;
      lockedScore = 0;
      lockedAngle = 0;
      sweepCursor = 0;
      nTraj = 0;
      lastDirX = 0;
      lastDirY = 0;
      wanderTimer = 0;
      huntActive = false;
      huntOn = false;
    }

    // ---------------- enemy records ----------------
    function getRec(id) {
      for (var i = 0; i < recs.length; i++) {
        if (recs[i].id === id) return recs[i];
      }
      if (recs.length >= 10) return null;
      var rec = {
        id: id,
        px: 0, py: 0, pt: -1,
        x: 0, y: 0,
        vx: 0, vy: 0, speed: 0,
        turret: 0, cooldown: 0, shellsAlive: 0, alive: false,
        pathX: new Float32Array(PATH_N),
        pathY: new Float32Array(PATH_N)
      };
      recs.push(rec);
      return rec;
    }

    function buildEnemyPath(rec) {
      var px = rec.pathX;
      var py = rec.pathY;
      var sp = rec.speed;
      px[0] = rec.x;
      py[0] = rec.y;
      if (sp < 18) {
        for (var i = 1; i < PATH_N; i++) { px[i] = rec.x; py[i] = rec.y; }
        return;
      }
      var ux = rec.vx / sp;
      var uy = rec.vy / sp;
      var x = rec.x;
      var y = rec.y;
      var dist = sp * PATH_DT;
      for (var j = 1; j < PATH_N; j++) {
        moveXY(x, y, ux, uy, dist);
        x = mvX; y = mvY;
        px[j] = x; py[j] = y;
      }
    }

    // ---------------- grid BFS: gradient toward a hunt target ----------------
    var bfsDist = new Int16Array(600);
    var bfsQueue = new Int16Array(600);

    function computeHuntGradient(tx, ty) {
      gradX = 0;
      gradY = 0;
      var tcol = (tx * INV_CELL) | 0;
      var trow = (ty * INV_CELL) | 0;
      if (tcol < 0 || trow < 0 || tcol >= mapCols || trow >= mapRows) return false;
      var n = mapCols * mapRows;
      if (bfsDist.length !== n) {
        bfsDist = new Int16Array(n);
        bfsQueue = new Int16Array(n);
      }
      var start = trow * mapCols + tcol;
      if (wall[start]) return false;
      for (var i = 0; i < n; i++) bfsDist[i] = -1;
      bfsDist[start] = 0;
      var head = 0;
      var tail = 0;
      bfsQueue[tail++] = start;
      while (head < tail) {
        var cur = bfsQueue[head++];
        var cr = (cur / mapCols) | 0;
        var cc = cur - cr * mapCols;
        var nd = bfsDist[cur] + 1;
        if (cc > 0) {
          var n1 = cur - 1;
          if (!wall[n1] && bfsDist[n1] < 0) { bfsDist[n1] = nd; bfsQueue[tail++] = n1; }
        }
        if (cc < mapCols - 1) {
          var n2 = cur + 1;
          if (!wall[n2] && bfsDist[n2] < 0) { bfsDist[n2] = nd; bfsQueue[tail++] = n2; }
        }
        if (cr > 0) {
          var n3 = cur - mapCols;
          if (!wall[n3] && bfsDist[n3] < 0) { bfsDist[n3] = nd; bfsQueue[tail++] = n3; }
        }
        if (cr < mapRows - 1) {
          var n4 = cur + mapCols;
          if (!wall[n4] && bfsDist[n4] < 0) { bfsDist[n4] = nd; bfsQueue[tail++] = n4; }
        }
      }
      var sc = (selfX * INV_CELL) | 0;
      var sr = (selfY * INV_CELL) | 0;
      if (sc < 0 || sr < 0 || sc >= mapCols || sr >= mapRows) return false;
      var si = sr * mapCols + sc;
      var sd = bfsDist[si];
      if (sd <= 0) return false;
      var bi = -1;
      var bd = sd;
      for (var dr = -1; dr <= 1; dr++) {
        for (var dc = -1; dc <= 1; dc++) {
          if (dr === 0 && dc === 0) continue;
          var nr = sr + dr;
          var ncol = sc + dc;
          if (nr < 0 || ncol < 0 || nr >= mapRows || ncol >= mapCols) continue;
          var ni = nr * mapCols + ncol;
          if (wall[ni]) continue;
          if (dr !== 0 && dc !== 0) {
            if (wall[sr * mapCols + ncol] || wall[nr * mapCols + sc]) continue;
          }
          if (bfsDist[ni] >= 0 && bfsDist[ni] < bd) {
            bd = bfsDist[ni];
            bi = ni;
          }
        }
      }
      if (bi < 0) {
        // fallback: any open neighbour with minimal distance
        bd = 32000;
        for (var dr2 = -1; dr2 <= 1; dr2++) {
          for (var dc2 = -1; dc2 <= 1; dc2++) {
            if (dr2 === 0 && dc2 === 0) continue;
            var nr2 = sr + dr2;
            var nc2 = sc + dc2;
            if (nr2 < 0 || nc2 < 0 || nr2 >= mapRows || nc2 >= mapCols) continue;
            var ni2 = nr2 * mapCols + nc2;
            if (wall[ni2]) continue;
            if (bfsDist[ni2] >= 0 && bfsDist[ni2] < bd) {
              bd = bfsDist[ni2];
              bi = ni2;
            }
          }
        }
        if (bi < 0) return false;
      }
      var br = (bi / mapCols) | 0;
      var bc = bi - br * mapCols;
      var gx = (bc + 0.5) * CELL - selfX;
      var gy = (br + 0.5) * CELL - selfY;
      var gl = Math.sqrt(gx * gx + gy * gy);
      if (gl < 1e-6) return false;
      gradX = gx / gl;
      gradY = gy / gl;
      return true;
    }

    // ---------------- alive enemies snapshot for scan ----------------
    var aliveList = [];
    var epX = new Array(10);
    var epY = new Array(10);
    var nEnemies = 0;
    var selfX = 0;
    var selfY = 0;
    var selfTurret = 0;

    var evRes = { score: 0, minD2: 1e12 };

    // Evaluate one candidate firing angle.
    // Returns >0 hit score, 0 no hit, -1 unsafe (own shell threatens self).
    // ox,oy: muzzle origin (default self); safeX,safeY: body center used for
    // self-hit safety check (default self). Firing verification passes the
    // predicted post-move position because movement is applied before firing.
    function evalShot(angle, fine, ox, oy, safeX, safeY) {
      var mx0 = ox === undefined ? selfX : ox;
      var my0 = oy === undefined ? selfY : oy;
      var sx0 = safeX === undefined ? selfX : safeX;
      var sy0 = safeY === undefined ? selfY : safeY;
      var cos = Math.cos(angle);
      var sin = Math.sin(angle);
      var x = mx0 + cos * MUZZLE;
      var y = my0 + sin * MUZZLE;
      evRes.score = 0;
      evRes.minD2 = 1e12;
      if (wallAt(x, y)) return 0;
      var vx = cos * SHELL_SPEED;
      var vy = sin * SHELL_SPEED;
      var bounces = 0;
      var hit = false;
      var hitTime = 0;
      var minD2 = 1e12;
      var nE = nEnemies;
      var checkEvery = fine ? 1 : 2;
      var turnCost = Math.abs(angDiff(angle, selfTurret)) * 0.05;
      var dead = false;
      for (var s = 0; s < SHOT_STEPS; s++) {
        var nx = x + vx * SUBSTEP;
        var ny = y + vy * SUBSTEP;
        if (wallAt(nx, ny)) {
          bounces++;
          if (bounces > 6) { dead = true; break; }
          if (!wallAt(x, ny)) {
            vx = -vx;
          } else if (!wallAt(nx, y)) {
            vy = -vy;
          } else {
            vx = -vx;
            vy = -vy;
          }
          nx = x;
          ny = y;
        }
        x = nx;
        y = ny;
        var t = (s + 1) * 0.01;
        // self-safety: conservative, even if it would hit someone
        var sdx = x - sx0;
        var sdy = y - sy0;
        if (sdx * sdx + sdy * sdy < SAFE_R2) {
          evRes.score = -1;
          return -1;
        }
        if (!hit && (s % checkEvery) === 0) {
          var pi = pathIdx[s];
          for (var e = 0; e < nE; e++) {
            var pxx = epX[e][pi];
            var pyy = epY[e][pi];
            var ddx = x - pxx;
            var ddy = y - pyy;
            var d2 = ddx * ddx + ddy * ddy;
            if (d2 < minD2) minD2 = d2;
            if (d2 < HIT_R2) {
              hit = true;
              hitTime = t;
              break;
            }
          }
        }
      }
      evRes.minD2 = minD2;
      if (!hit) return 0;
      // A shell can live far longer than the 2.8s aiming window (up to six
      // bounces, ten-plus seconds of slow corner-to-corner drift). For every
      // hitting candidate, finish the trajectory to its natural death and
      // reject it if it ever returns near our body.
      if (!dead) {
        for (var s2 = 0; s2 < 3200; s2++) {
          var ex2 = x + vx * SUBSTEP;
          var ey2 = y + vy * SUBSTEP;
          if (wallAt(ex2, ey2)) {
            bounces++;
            if (bounces > 6) { dead = true; break; }
            if (!wallAt(x, ey2)) {
              vx = -vx;
            } else if (!wallAt(ex2, y)) {
              vy = -vy;
            } else {
              vx = -vx;
              vy = -vy;
            }
            ex2 = x;
            ey2 = y;
          }
          x = ex2;
          y = ey2;
          var fdx = x - sx0;
          var fdy = y - sy0;
          if (fdx * fdx + fdy * fdy < SAFE_R2) {
            evRes.score = -1;
            return -1;
          }
        }
      }
      var score = 1.18 - 0.14 * hitTime - 0.02 * bounces - turnCost;
      if (score < 0.05) score = 0.05;
      evRes.score = score;
      return score;
    }

    // ---------------- shell trajectories for movement planner ----------------
    var trajX = new Float32Array(MAX_TRAJ * MT);
    var trajY = new Float32Array(MAX_TRAJ * MT);
    var trajEnd = new Int16Array(MAX_TRAJ);
    var trajW = new Float32Array(MAX_TRAJ);
    var nTraj = 0;

    function addTraj(x, y, vx, vy, bounces, weight) {
      if (nTraj >= MAX_TRAJ) return;
      if (wallAt(x, y)) return;
      var ti = nTraj++;
      var base = ti * MT;
      var end = -1;
      for (var k = 0; k <= MOVE_K; k++) {
        trajX[base + k] = x;
        trajY[base + k] = y;
        end = k;
        if (k === MOVE_K) break;
        var dead = false;
        for (var s = 0; s < SUBSTEPS_PER_SAMPLE; s++) {
          var nx = x + vx * SUBSTEP;
          var ny = y + vy * SUBSTEP;
          if (wallAt(nx, ny)) {
            bounces++;
            if (bounces > 6) { dead = true; break; }
            if (!wallAt(x, ny)) {
              vx = -vx;
            } else if (!wallAt(nx, y)) {
              vy = -vy;
            } else {
              vx = -vx;
              vy = -vy;
            }
            nx = x;
            ny = y;
          }
          x = nx;
          y = ny;
        }
        if (dead) break;
      }
      trajEnd[ti] = end;
      trajW[ti] = weight;
    }

    // ---------------- movement candidate evaluation ----------------
    // Scores a candidate: the earliest predicted lethal sample dominates
    // (so among bad options the bot maximizes survival time), near misses add
    // a smooth repulsion, then light preferences (openness, wandering, hunting).
    function evalMove(ux, uy, isStay) {
      var x = selfX;
      var y = selfY;
      var util = 0;
      var nT = nTraj;
      var deathScore = 0;
      for (var k = 1; k <= MOVE_K; k++) {
        if (!isStay) {
          moveXY(x, y, ux, uy, MOVE_STEP_DIST);
          x = mvX; y = mvY;
        }
        var t = k * MOVE_DT;
        var j0 = k - 1;
        var j1 = k;
        var j2 = k + 1;
        for (var ti = 0; ti < nT; ti++) {
          var end = trajEnd[ti];
          if (j0 > end) continue;
          var b = ti * MT;
          var dx = x - trajX[b + j0];
          var dy = y - trajY[b + j0];
          var best = dx * dx + dy * dy;
          if (j1 <= end) {
            dx = x - trajX[b + j1];
            dy = y - trajY[b + j1];
            var d2a = dx * dx + dy * dy;
            if (d2a < best) best = d2a;
          }
          if (j2 <= end) {
            dx = x - trajX[b + j2];
            dy = y - trajY[b + j2];
            var d2b = dx * dx + dy * dy;
            if (d2b < best) best = d2b;
          }
          if (best < CHECK_R2) {
            var ds = trajW[ti] * (1.35 - t);
            if (ds > deathScore) deathScore = ds;
          } else if (best < NEAR_R2) {
            var dd = NEAR_R - Math.sqrt(best);
            util -= trajW[ti] * dd * dd * 0.35;
          }
        }
      }
      if (deathScore > 0) util -= deathScore * 2000000;

      var cc = (x * INV_CELL) | 0;
      var rr = (y * INV_CELL) | 0;
      if (rr >= 0 && rr < mapRows && cc >= 0 && cc < mapCols) {
        util += openField[rr * mapCols + cc] * 0.7;
      }
      if (isStay) {
        util -= 0.45;
      } else {
        util += (ux * lastDirX + uy * lastDirY) * 0.18;
        if (x === selfX && y === selfY) util -= 0.45;
      }
      util += (ux * wanderX + uy * wanderY) * 0.40;
      if (huntOn) util += (ux * gradX + uy * gradY) * 1.25;

      var nearD = 1e9;
      for (var i = 0; i < nEnemies; i++) {
        var rec = aliveList[i];
        var ex = rec.x - x;
        var ey = rec.y - y;
        var d = Math.sqrt(ex * ex + ey * ey);
        if (d < nearD) nearD = d;
        if (d < 95) util -= (95 - d) * 0.05;
      }
      if (nearD > 130 && nearD < 420) util += 0.18;
      util += rnd() * 0.02;
      return util;
    }

    function pickWander() {
      var a = rnd() * TAU;
      wanderX = Math.cos(a);
      wanderY = Math.sin(a);
      wanderTimer = 1.0 + rnd() * 0.9;
    }

    // ---------------- init ----------------
    function init(state) {
      mapRef = null;
      mapHash = 0;
      if (state && state.map) ensureMap(state.map);
      seed = 0x2545f491;
      pickWander();
      // Warm up the hot paths before the clock starts so the first timed frame
      // does not pay JIT compilation cost.
      if (state && state.map && state.self && state.enemies) {
        try {
          var wstate = {
            map: state.map,
            frame: state.frame,
            self: state.self,
            enemies: state.enemies,
            shells: [{ x: state.self.x, y: state.self.y, vx: 300, vy: 0, owner: 'warmup', bounces: 0 }]
          };
          for (var w = 0; w < 10; w++) decide(wstate);
        } catch (e) { /* never let warm-up break init */ }
        recs.length = 0;
        lockedValid = false;
        lockedScore = 0;
        lockedAngle = 0;
        sweepCursor = 0;
        lastDirX = 0;
        lastDirY = 0;
        wanderTimer = 0;
        huntActive = false;
        huntOn = false;
        seed = 0x2545f491;
        pickWander();
      }
    }

    // ---------------- decide ----------------
    function decide(state) {
      var tStart = nowMs();
      if (state.map) ensureMap(state.map);

      var dtFrame = state.frame && state.frame.dt > 0 ? state.frame.dt : 0.0167;
      var time = state.frame ? state.frame.time : 0;

      var self = state.self;
      selfX = self.x;
      selfY = self.y;
      selfTurret = self.turret;
      var selfCool = self.cooldown || 0;
      var selfShells = self.shellsAlive || 0;

      // ---- update enemy velocity estimates & predicted paths ----
      nEnemies = 0;
      aliveList.length = 0;
      var enemies = state.enemies || [];
      for (var i = 0; i < enemies.length; i++) {
        var e = enemies[i];
        var rec = getRec(e.id);
        if (!rec) continue;
        var dtE = time - rec.pt;
        if (rec.pt >= 0 && dtE > 0.0005 && dtE < 0.25) {
          var rvx = (e.x - rec.px) / dtE;
          var rvy = (e.y - rec.py) / dtE;
          var sp = Math.sqrt(rvx * rvx + rvy * rvy);
          if (sp > TANK_SPEED) {
            var k = TANK_SPEED / sp;
            rvx *= k;
            rvy *= k;
            sp = TANK_SPEED;
          }
          rec.vx = rvx;
          rec.vy = rvy;
          rec.speed = sp;
        } else {
          rec.vx = 0;
          rec.vy = 0;
          rec.speed = 0;
        }
        rec.px = e.x;
        rec.py = e.y;
        rec.pt = time;
        rec.x = e.x;
        rec.y = e.y;
        rec.turret = e.turret || 0;
        rec.cooldown = e.cooldown || 0;
        rec.shellsAlive = e.shellsAlive || 0;
        rec.alive = !!e.alive;
        if (rec.alive) {
          aliveList.push(rec);
          epX[nEnemies] = rec.pathX;
          epY[nEnemies] = rec.pathY;
          nEnemies++;
          buildEnemyPath(rec);
        }
      }

      // ---- build shell threat trajectories (real + virtual enemy turret rays) ----
      nTraj = 0;
      var shells = state.shells || [];
      for (var si = 0; si < shells.length; si++) {
        var sh = shells[si];
        addTraj(sh.x, sh.y, sh.vx, sh.vy, sh.bounces || 0, 1.0);
      }
      for (var vi = 0; vi < nEnemies; vi++) {
        var er = aliveList[vi];
        if (er.cooldown <= 0.15 && er.shellsAlive < 6 && er.alive) {
          var c = Math.cos(er.turret);
          var s = Math.sin(er.turret);
          addTraj(er.x + c * MUZZLE, er.y + s * MUZZLE,
            c * SHELL_SPEED, s * SHELL_SPEED, 0, 0.7);
        }
      }

      // ---- hunt activation (approach nearest enemy through maze corridors) ----
      huntOn = false;
      if (nEnemies > 0) {
        var hx0 = 0, hy0 = 0, hd2min = 1e18;
        for (var hi = 0; hi < nEnemies; hi++) {
          var he = aliveList[hi];
          var hdx = he.x - selfX;
          var hdy = he.y - selfY;
          var hd2 = hdx * hdx + hdy * hdy;
          if (hd2 < hd2min) { hd2min = hd2; hx0 = he.x; hy0 = he.y; }
        }
        var hdist = Math.sqrt(hd2min);
        if (huntActive) {
          if (hdist < 200) huntActive = false;
        } else if (hdist > 260) {
          huntActive = true;
        }
        if (huntActive) huntOn = computeHuntGradient(hx0, hy0);
      } else {
        huntActive = false;
      }

      // ---- movement planning ----
      wanderTimer -= dtFrame;
      if (wanderTimer <= 0) pickWander();

      var bestUtil = -1e18;
      var bestUx = 0;
      var bestUy = 0;
      var bestStay = true;
      for (var d = 0; d < 16; d++) {
        var ang = d * (TAU / 16);
        var ux = Math.cos(ang);
        var uy = Math.sin(ang);
        var u = evalMove(ux, uy, false);
        if (u > bestUtil) {
          bestUtil = u;
          bestUx = ux;
          bestUy = uy;
          bestStay = false;
        }
      }
      var uStay = evalMove(0, 0, true);
      if (uStay > bestUtil) {
        bestUtil = uStay;
        bestUx = 0;
        bestUy = 0;
        bestStay = true;
      }
      if (!bestStay) {
        lastDirX = bestUx;
        lastDirY = bestUy;
      }

      // ---- aiming scan ----
      // 1) follow the locked solution with a fine local search (+/-1.5 deg)
      if (lockedValid) {
        var lstep = 0.0011;
        var baseA = lockedAngle;
        var bA = baseA;
        var bS = -1;
        // evaluate center-outward so a budget cut keeps the nearest angles
        for (var si = 0; si <= 32; si++) {
          if (si > 0 && (si & 3) === 0 && (nowMs() - tStart) > 3.0) break;
          var jj;
          if (si === 0) jj = 0;
          else if (si & 1) jj = (si + 1) >> 1;
          else jj = -(si >> 1);
          var a = baseA + jj * lstep;
          var sc = evalShot(a, true);
          if (sc > bS) { bS = sc; bA = a; }
        }
        if (bS > 0) {
          lockedAngle = bA;
          lockedScore = bS;
        } else {
          lockedValid = false;
          lockedScore = 0;
        }
      }

      var newA = 0;
      var newS = 0;
      var hasNew = false;

      // 2) direct intercept candidates for every enemy (iterative time of flight)
      for (var de = 0; de < nEnemies; de++) {
        if (de > 0 && (nowMs() - tStart) > 2.4) break;
        var pxs = epX[de];
        var pys = epY[de];
        var ex0 = pxs[0];
        var ey0 = pys[0];
        var d0x = ex0 - selfX;
        var d0y = ey0 - selfY;
        var d0 = Math.sqrt(d0x * d0x + d0y * d0y);
        var tt = d0 > MUZZLE ? (d0 - MUZZLE) / SHELL_SPEED : 0;
        var tx = ex0;
        var ty = ey0;
        for (var it = 0; it < 3; it++) {
          var pidx = (tt * 50 + 0.5) | 0;
          if (pidx >= PATH_N) pidx = PATH_N - 1;
          tx = pxs[pidx];
          ty = pys[pidx];
          var ddx0 = tx - selfX;
          var ddy0 = ty - selfY;
          var dd0 = Math.sqrt(ddx0 * ddx0 + ddy0 * ddy0);
          tt = dd0 > MUZZLE ? (dd0 - MUZZLE) / SHELL_SPEED : 0;
        }
        var da = Math.atan2(ty - selfY, tx - selfX);
        for (var dj = -1; dj <= 1; dj++) {
          var daa = da + dj * 0.02;
          var dsc = evalShot(daa, true);
          if (dsc > newS) { newS = dsc; newA = daa; hasNew = true; }
        }
      }

      // 3) coarse sweep slice (1.5 deg grid, four-frame full circle)
      var sliceIdx = sweepCursor;
      sweepCursor++;
      if (sweepCursor >= COARSE_TOTAL / SLICE) sweepCursor = 0;
      var baseAng = sliceIdx * SLICE * COARSE_STEP;
      var bestMissD2 = 1e12;
      var bestMissAng = 0;
      var sliceHitS = 0;
      var sliceHitA = 0;
      for (var q = 0; q < SLICE; q++) {
        if ((q & 15) === 15 && (nowMs() - tStart) > 5.0) break;
        var ca = baseAng + q * COARSE_STEP;
        var cs = evalShot(ca, false);
        if (cs > sliceHitS) {
          sliceHitS = cs;
          sliceHitA = ca;
        } else if (cs === 0 && evRes.minD2 < bestMissD2) {
          bestMissD2 = evRes.minD2;
          bestMissAng = ca;
        }
      }

      if (sliceHitS > 0) {
        // nail coarse hit
        var nA = sliceHitA;
        var nS = -1;
        for (var j = -7; j <= 7; j++) {
          var ha = sliceHitA + j * 0.0008;
          var hs = evalShot(ha, true);
          if (hs > nS) { nS = hs; nA = ha; }
        }
        if (nS > newS) { newA = nA; newS = nS; hasNew = true; }
      } else if (bestMissD2 < 80 * 80 && (nowMs() - tStart) < 3.0) {
        // near-miss refine: +/-1 coarse step at 0.1 deg (time-budgeted)
        var fstep = COARSE_STEP / 20;
        var rA = 0;
        var rS = -1;
        for (var j2 = -20; j2 <= 20; j2++) {
          if ((j2 & 7) === 0 && (nowMs() - tStart) > 4.2) break;
          var ra = bestMissAng + j2 * fstep;
          var rs = evalShot(ra, true);
          if (rs > rS) { rS = rs; rA = ra; }
        }
        if (rS > 0) {
          var cA = rA;
          var cS = rS;
          for (var j3 = -4; j3 <= 4; j3++) {
            var na = rA + j3 * 0.0008;
            var ns = evalShot(na, true);
            if (ns > cS) { cS = ns; cA = na; }
          }
          if (cS > newS) { newA = cA; newS = cS; hasNew = true; }
        }
      }

      if (hasNew) {
        if (!lockedValid || newS > lockedScore + 0.012) {
          lockedValid = true;
          lockedAngle = newA;
          lockedScore = newS;
        }
      }

      // ---- firing decision ----
      // The arena applies movement (and turret rotation toward aim) before the
      // fire request is executed. Verify the shot from the predicted post-move
      // body position at the aligned angle, and additionally require the path to
      // be safe under the alternative orderings (fire before move / old turret).
      var fire = false;
      if (lockedValid && selfCool <= 0.0001 && selfShells < 6) {
        var diff = Math.abs(angDiff(selfTurret, lockedAngle));
        if (diff < 0.05) {
          var pmx = selfX;
          var pmy = selfY;
          if (!bestStay) {
            moveXY(selfX, selfY, bestUx, bestUy, TANK_SPEED * dtFrame);
            pmx = mvX;
            pmy = mvY;
          }
          var vMain = evalShot(lockedAngle, true, pmx, pmy, pmx, pmy);
          if (vMain > 0) {
            var s1 = evalShot(lockedAngle, true, selfX, selfY, pmx, pmy);
            if (s1 !== -1) {
              var s2 = evalShot(selfTurret, true, selfX, selfY, pmx, pmy);
              if (s2 !== -1) {
                var s3 = evalShot(selfTurret, true, pmx, pmy, pmx, pmy);
                if (s3 !== -1) fire = true;
              }
            }
          }
        }
      }

      // ---- aim output ----
      var aim = selfTurret;
      if (lockedValid) {
        aim = lockedAngle;
      } else if (nEnemies > 0) {
        // idle: face nearest enemy
        var bestD2 = 1e18;
        var nearest = aliveList[0];
        for (var ne = 0; ne < nEnemies; ne++) {
          var en = aliveList[ne];
          var ddx = en.x - selfX;
          var ddy = en.y - selfY;
          var dd2 = ddx * ddx + ddy * ddy;
          if (dd2 < bestD2) { bestD2 = dd2; nearest = en; }
        }
        aim = Math.atan2(nearest.y - selfY, nearest.x - selfX);
      }

      return {
        dx: bestStay ? 0 : bestUx,
        dy: bestStay ? 0 : bestUy,
        aim: aim,
        fire: fire
      };
    }

    return {
      meta: {
        name: '深闪·游隼',
        authorModel: 'DeepSeek-V4.1-Flash',
        version: '1.0',
        intro: '精确弹道+自伤校验的银行球狙手：先保证不打中自己，再找直射与反弹的预测命中角；走位实时躲避全场炮弹与对手炮口预瞄，稳健游走 opportunistic 开火。'
      },
      init: init,
      decide: decide
    };
  }

  if (typeof module !== 'undefined' && module.exports) module.exports = createBot;
  else globalThis.createBot = createBot;
})();
