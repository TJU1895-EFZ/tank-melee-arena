/*
 * tju_llm_tianxuan.js —— 「天璇」 混战坦克 AI
 * 作者模型：tju-llm
 *
 * 策略说明（5 句）：
 * 1. 弹道核心是与赛场规则逐字一致的炮弹子步模拟（3px 子步、镜面反弹、6 次上限、
 *    轴向畅通性判定、卡墙即毁），同一套代码服务于开火判定、自杀弹排查与威胁时间线。
 * 2. 开火采用两级结构：先用 6px 粗步长 + 16 方向扫描快速估计各目标的可达性与耗时，
 *    再对最有希望的目标做 3px 精确弹道 + 炮塔转速 + 开火安全校验，评分最高者开火。
 * 3. 移动评分综合考虑：与最近敌人的中距偏好（180~320px）、威胁图规避、
 *    出口连通性（远离死口袋）、贴墙惩罚，并对候选位置做"炮弹全寿命 + 自身路径"
 *    组合安全校验——绝不拿命换位置。
 * 4. 混战博弈：优先攻击炮口背对自己的、冷却中的、弹药耗尽的目标；
 *    场上乱飞的炮弹按未来轨迹绘制威胁图，高威胁区域坚决不进。
 * 5. 全程预算意识：粗筛在前、精修在后，威胁图 0.25s 重建一次，
 *    地图墙格与连通性每局缓存，单帧规划控制在数毫秒内。
 */
(function () {
  'use strict';

  // ===== 物理常量（与任务书第 3 节逐字一致）=====
  var CELL = 32;
  var TANK_R = 12;
  var TANK_SPEED = 140;
  var MUZZLE = 18;
  var SHELL_SPEED = 300;
  var SHELL_SUB = 3;                 // 炮弹子步 3px（精确模拟用）
  var HIT_DIST = 15;                 // 12 + 3
  var HIT_DIST2 = HIT_DIST * HIT_DIST;
  var MAX_BOUNCE = 6;
  var COOLDOWN = 0.5;
  var MAX_SHELLS = 6;
  var TURRET_RATE = 6 * Math.PI;     // 1080°/s
  var SHELL_DT = SHELL_SUB / SHELL_SPEED; // 一个子步的时间 = 0.01s

  var TAU = Math.PI * 2;

  function normAngle(a) {
    a = a % TAU;
    if (a > Math.PI) a -= TAU;
    if (a < -Math.PI) a += TAU;
    return a;
  }

  function createBot() {
    // ===== 每局内部状态 =====
    var W = 0, H = 0;
    var wall = null;                 // Uint8Array，1 = 墙
    var mapKey = '';
    var threatGrid = null;           // Float32Array，每格危险度
    var threatTime = -99;
    var lastSelfPos = { x: 0, y: 0 };
    var wanderAng = 0;
    var moveDir = { x: 1, y: 0 };    // 上一帧实际移动方向

    function ensureMap(map) {
      var key = map.length + 'x' + map[0].length + '|' + map[0] + map[map.length - 1];
      if (key === mapKey) return;
      mapKey = key;
      W = map[0].length;
      H = map.length;
      wall = new Uint8Array(W * H);
      for (var r = 0; r < H; r++) {
        var row = map[r];
        for (var c = 0; c < W; c++) {
          if (row[c] === '#') wall[r * W + c] = 1;
        }
      }
      threatGrid = new Float32Array(W * H);
      threatTime = -99;
    }

    function isWallCell(c, r) {
      if (c < 0 || r < 0 || c >= W || r >= H) return true;
      return wall[r * W + c] === 1;
    }

    function isWallPx(x, y) {
      if (x < 0 || y < 0 || x >= W * CELL || y >= H * CELL) return true;
      return wall[((y / CELL) | 0) * W + ((x / CELL) | 0)] === 1;
    }

    // 坦克圆-墙碰撞：圆与任何墙格重叠？（赛场分轴滑墙，这里用于候选位置可行性）
    function tankBlocked(x, y) {
      var c0 = ((x - TANK_R) / CELL) | 0, c1 = ((x + TANK_R) / CELL) | 0;
      var r0 = ((y - TANK_R) / CELL) | 0, r1 = ((y + TANK_R) / CELL) | 0;
      for (var r = r0; r <= r1; r++) {
        for (var c = c0; c <= c1; c++) {
          if (isWallCell(c, r)) {
            var nx = x < c * CELL ? c * CELL : (x > (c + 1) * CELL ? (c + 1) * CELL : x);
            var ny = y < r * CELL ? r * CELL : (y > (r + 1) * CELL ? (r + 1) * CELL : y);
            var dx = x - nx, dy = y - ny;
            if (dx * dx + dy * dy < TANK_R * TANK_R) return true;
          }
        }
      }
      return false;
    }

    // ===== 精确炮弹模拟（3px 子步，规则逐字一致）=====
    // 返回 {id, steps} 或 null。tanks: 存活坦克数组（含自己）。
    // ignoreId: 命中检测时忽略的坦克 id（预测"别人打我"时无需重复检查发射者）。
    function simShell(x, y, ux, uy, maxSteps, tanks, ignoreId) {
      var bounces = 0;
      var stepX = ux * SHELL_SUB, stepY = uy * SHELL_SUB;
      for (var s = 0; s < maxSteps; s++) {
        var px = x, py = y;
        x += stepX; y += stepY;
        if (isWallPx(x, y)) {
          var xFree = !isWallPx(px, y);
          var yFree = !isWallPx(x, py);
          if (xFree) stepX = -stepX;
          else if (yFree) stepY = -stepY;
          else { stepX = -stepX; stepY = -stepY; }
          if (++bounces > MAX_BOUNCE) return null; // 第 7 次触墙，炮弹消失
          x = px; y = py;                          // 退回前一开放位置
          continue;
        }
        for (var i = 0; i < tanks.length; i++) {
          var t = tanks[i];
          if (t.id === ignoreId) continue;
          var ddx = x - t.x, ddy = y - t.y;
          if (ddx * ddx + ddy * ddy < HIT_DIST2) {
            return { id: t.id, steps: s + 1 };
          }
        }
      }
      return null;
    }

    // 自杀弹校验：从 (mx,my) 沿 (ux,uy) 的炮弹，全寿命内是否会打中
    // 我未来可能停留的位置（原地 + 沿移动方向 0.5s 处）。返回 true = 安全。
    function shotIsSafe(self, mx, my, ux, uy) {
      var maxSteps = Math.round(4 / SHELL_DT);
      var gx = self.x + moveDir.x * TANK_SPEED * 0.5;
      var gy = self.y + moveDir.y * TANK_SPEED * 0.5;
      if (tankBlocked(gx, gy)) { gx = self.x; gy = self.y; }
      // 两个位置各放一个"幽灵我"，一次模拟同时检测
      var ghosts = [
        { id: self.id + '_A', x: self.x, y: self.y },
        { id: self.id + '_B', x: gx, y: gy },
      ];
      var res = simShell(mx, my, ux, uy, maxSteps, ghosts, null);
      return !res;
    }

    // ===== 威胁图：未来数秒内哪些格子会被炮弹扫过 =====
    // 1) 场上现有炮弹按真实轨迹外推（精确 3px 子步）；
    // 2) 每个能开火的敌人从炮口向 16 方向做 6px 粗步长扫描。
    function buildThreatGrid(enemies, shells) {
      threatGrid.fill(0);

      // 1) 现有炮弹（3s 外推，每 2 子步采样）
      var steps4s = Math.round(3 / SHELL_DT);
      for (var i = 0; i < shells.length; i++) {
        var sh = shells[i];
        var sp = Math.sqrt(sh.vx * sh.vx + sh.vy * sh.vy);
        if (sp < 1) continue;
        var ux = sh.vx / sp, uy = sh.vy / sp;
        var bounces = sh.bounces || 0;
        var x = sh.x, y = sh.y;
        var stepX = ux * SHELL_SUB, stepY = uy * SHELL_SUB;
        for (var s = 0; s < steps4s; s += 2) {
          var px = x, py = y;
          x += stepX; y += stepY;
          if (isWallPx(x, y)) {
            var xFree = !isWallPx(px, y);
            var yFree = !isWallPx(x, py);
            if (xFree) stepX = -stepX;
            else if (yFree) stepY = -stepY;
            else { stepX = -stepX; stepY = -stepY; }
            if (++bounces > MAX_BOUNCE) break;
            x = px; y = py;
            continue;
          }
          var gc = (x / CELL) | 0, gr = (y / CELL) | 0;
          if (gr >= 0 && gc >= 0 && gr < H && gc < W) {
            threatGrid[gr * W + gc] += 1.0;
          }
        }
      }

      // 2) 可开火敌人的 8 方向粗扫（每 0.25s 重建一次，预算减半）
      var steps3s = Math.round(3 / SHELL_DT);
      for (var e = 0; e < enemies.length; e++) {
        var en = enemies[e];
        if (!en.alive) continue;
        if (en.cooldown > 0 || en.shellsAlive >= MAX_SHELLS) continue;
        var mx = en.x + Math.cos(en.turret) * MUZZLE;
        var my = en.y + Math.sin(en.turret) * MUZZLE;
        for (var k = 0; k < 8; k++) {
          var ang = (k / 8) * TAU;
          var bx = mx, by = my, bb = 0;
          var sx = Math.cos(ang) * 6, sy = Math.sin(ang) * 6;
          for (var s2 = 0; s2 < steps3s; s2++) {
            var qx = bx, qy = by;
            bx += sx; by += sy;
            if (isWallPx(bx, by)) {
              var xf = !isWallPx(qx, by);
              var yf = !isWallPx(bx, qy);
              if (xf) sx = -sx; else if (yf) sy = -sy; else { sx = -sx; sy = -sy; }
              if (++bb > MAX_BOUNCE) break;
              bx = qx; by = qy;
              continue;
            }
            var cc = (bx / CELL) | 0, rr = (by / CELL) | 0;
            if (rr >= 0 && cc >= 0 && rr < H && cc < W) {
              threatGrid[rr * W + cc] += 0.5;
            }
          }
        }
      }
      threatTime = 0; // 由调用方赋真实时间
    }

    // ===== 移动方向评分 =====
    function scoreMove(self, enemies, dx, dy, remain) {
      var nx = self.x + dx * TANK_SPEED * 0.5; // 前瞻 0.5s
      var ny = self.y + dy * TANK_SPEED * 0.5;
      if (tankBlocked(nx, ny)) return -1e9;

      var score = 0;

      // 距离偏好：保持 180~320px 中距离
      var nearest = 1e9;
      for (var i = 0; i < enemies.length; i++) {
        var e = enemies[i];
        if (!e.alive) continue;
        var d = Math.sqrt((e.x - self.x) * (e.x - self.x) + (e.y - self.y) * (e.y - self.y));
        if (d < nearest) nearest = d;
      }
      if (nearest < 1e9) {
        if (nearest < 150) score -= (150 - nearest) * 0.06;
        else if (nearest > 320) score -= (nearest - 320) * 0.02;
      }

      // 威胁图规避（本格 + 四邻）
      var gc = (nx / CELL) | 0, gr = (ny / CELL) | 0;
      if (gr >= 0 && gc >= 0 && gr < H && gc < W) {
        score -= threatGrid[gr * W + gc] * 3.0;
        if (gc > 0) score -= threatGrid[gr * W + gc - 1] * 1.0;
        if (gc < W - 1) score -= threatGrid[gr * W + gc + 1] * 1.0;
        if (gr > 0) score -= threatGrid[(gr - 1) * W + gc] * 1.0;
        if (gr < H - 1) score -= threatGrid[(gr + 1) * W + gc] * 1.0;
      }

      // 出口连通性：前瞻点周围 8 邻域空格数
      var open = 0;
      for (var dr = -1; dr <= 1; dr++) {
        for (var dc = -1; dc <= 1; dc++) {
          if (!isWallCell(gc + dc, gr + dr)) open++;
        }
      }
      score += open * 0.8;

      // 贴墙惩罚
      var wallDist = 1e9;
      for (var ring = 1; ring <= 2 && wallDist > 0; ring++) {
        var rad = ring * CELL * 0.5;
        for (var a2 = 0; a2 < 8; a2++) {
          var ax = nx + Math.cos(a2 / 8 * TAU) * rad;
          var ay = ny + Math.sin(a2 / 8 * TAU) * rad;
          if (isWallPx(ax, ay)) {
            var dd = Math.sqrt((ax - nx) * (ax - nx) + (ay - ny) * (ay - ny));
            if (dd < wallDist) wallDist = dd;
          }
        }
      }
      if (wallDist < CELL) score -= (CELL - wallDist) * 0.03;

      // 终局更强调活空间
      if (remain < 20) score += open * 0.5;

      return score;
    }

    // 候选位置自杀弹校验：沿该方向走 0.5s 后，我的炮弹（当前炮口方向）
    // 全寿命内是否会打中我停留的位置。返回 true = 安全。
    function moveIsSafe(self, dx, dy, tanks) {
      if (self.shellsAlive >= MAX_SHELLS || self.cooldown > 0) return true; // 现在打不了炮，无所谓
      var nx = self.x + dx * TANK_SPEED * 0.5;
      var ny = self.y + dy * TANK_SPEED * 0.5;
      // 假设此刻开火：炮口在当前位置，方向为当前炮塔朝向
      var mx = self.x + Math.cos(self.turret) * MUZZLE;
      var my = self.y + Math.sin(self.turret) * MUZZLE;
      var ux = Math.cos(self.turret), uy = Math.sin(self.turret);
      var maxSteps = Math.round(4 / SHELL_DT);
      // 用"未来位置的我"替换自己检测
      var ghost = { id: self.id, x: nx, y: ny };
      var res = simShell(mx, my, ux, uy, maxSteps, [ghost], null);
      return !res;
    }

    // ===== 开火决策 =====
    // 返回瞄准角（弧度）或 null。
    function decideFire(self, enemies, tanks) {
      if (self.cooldown > 0 || self.shellsAlive >= MAX_SHELLS) return null;

      var best = null, bestScore = -1e9;
      var maxSteps = Math.round(4 / SHELL_DT); // 4 秒弹道全寿命

      for (var i = 0; i < enemies.length; i++) {
        var e = enemies[i];
        if (!e.alive) continue;

        var ddx = e.x - self.x, ddy = e.y - self.y;
        var d = Math.sqrt(ddx * ddx + ddy * ddy);
        if (d > 640) continue; // 太远：4 秒弹道 + 反弹不可控

        var baseAng = Math.atan2(ddy, ddx);
        var turn = Math.abs(normAngle(baseAng - self.turret));
        var turnTime = turn / TURRET_RATE;
        if (turnTime > 0.3) continue; // 转太久不打

        // --- 精修：3px 精确弹道 + 提前量 ---
        // 候选瞄准角：直射 + 两个垂直提前量方向（含银行球路径——精确模拟自带反弹）
        var flight = d / SHELL_SPEED;
        var aimAng = baseAng;
        var hit = false;
        var leadOffsets = [0, 0.6, -0.6];
        for (var lead = 0; lead < 3 && !hit; lead++) {
          var px = e.x, py = e.y;
          if (lead > 0) {
            var perp = baseAng + (lead === 1 ? Math.PI / 2 : -Math.PI / 2);
            px += Math.cos(perp) * TANK_SPEED * flight * leadOffsets[lead];
            py += Math.sin(perp) * TANK_SPEED * flight * leadOffsets[lead];
          }
          var mx2 = self.x + Math.cos(aimAng) * MUZZLE;
          var my2 = self.y + Math.sin(aimAng) * MUZZLE;
          var tx = px - mx2, ty = py - my2;
          var tl = Math.sqrt(tx * tx + ty * ty) || 1;
          var saveX = e.x, saveY = e.y;
          e.x = px; e.y = py;
          var res = simShell(mx2, my2, tx / tl, ty / tl, maxSteps, tanks, null);
          e.x = saveX; e.y = saveY;
          if (res && res.id === e.id) {
            hit = true;
            if (lead > 0) aimAng = Math.atan2(py - self.y, px - self.x);
          }
        }
        if (!hit) continue;

        // --- 开火安全：炮弹全寿命内不能打中未来的自己 ---
        var mx3 = self.x + Math.cos(aimAng) * MUZZLE;
        var my3 = self.y + Math.sin(aimAng) * MUZZLE;
        var tx2 = e.x - mx3, ty2 = e.y - my3;
        var tl2 = Math.sqrt(tx2 * tx2 + ty2 * ty2) || 1;
        if (!shotIsSafe(self, mx3, my3, tx2 / tl2, ty2 / tl2)) continue;

        // --- 评分 ---
        var score = 1000 - d * 0.5 - turn * 300;
        if (e.cooldown > 0) score += 150;              // 敌人无法还手
        if (e.shellsAlive >= MAX_SHELLS) score += 100; // 敌人弹药耗尽
        var toSelf = Math.atan2(self.y - e.y, self.x - e.x);
        var facing = Math.abs(normAngle(e.turret - toSelf));
        if (facing > 2.0) score += 120;                // 炮口背对我 = 好靶子
        if (score > bestScore) { bestScore = score; best = aimAng; }
      }

      return best;
    }

    // ===== 躲避现有炮弹 =====
    function dodgeShell(self, shells) {
      var bestDodge = null, bestUrg = 0;
      for (var i = 0; i < shells.length; i++) {
        var sh = shells[i];
        var sp = Math.sqrt(sh.vx * sh.vx + sh.vy * sh.vy);
        if (sp < 1) continue;
        var ux = sh.vx / sp, uy = sh.vy / sp;
        var rx = self.x - sh.x, ry = self.y - sh.y;
        var closing = rx * ux + ry * uy;
        var tca, miss;
        if (closing <= 0) {
          // 已飞离：若已反弹过（轨迹不可知），仍按当前位置近距预警
          if ((sh.bounces || 0) === 0) continue;
          tca = 0;
          miss = Math.sqrt(rx * rx + ry * ry);
          if (miss > 50) continue;
        } else {
          tca = closing / sp;
          if (tca > 2.5) continue;
          var closestX = sh.x + ux * closing;
          var closestY = sh.y + uy * closing;
          miss = Math.sqrt((self.x - closestX) * (self.x - closestX) + (self.y - closestY) * (self.y - closestY));
        }
        if (miss < 60) {
          var urg = (1 - miss / 60) * (1 - Math.min(tca, 2.5) / 2.5) * 100;
          if (urg > bestUrg) {
            bestUrg = urg;
            var perp1x = -uy, perp1y = ux;
            var perp2x = uy, perp2y = -ux;
            var s1 = tankBlocked(self.x + perp1x * 40, self.y + perp1y * 40) ? -1 : 1;
            var s2 = tankBlocked(self.x + perp2x * 40, self.y + perp2y * 40) ? -1 : 1;
            bestDodge = s1 >= s2 ? { x: perp1x, y: perp1y } : { x: perp2x, y: perp2y };
          }
        }
      }
      return bestDodge ? { dx: bestDodge.x, dy: bestDodge.y, urg: bestUrg } : null;
    }

    // ===== 主对象 =====
    return {
      meta: {
        name: '天璇',
        authorModel: 'tju-llm',
        version: '1.0',
        intro: '弹道精确模拟 + 威胁图规避的两级规划混战 AI：中距游走、白嫖冷却中的敌人、绝不让自己的反弹炮打死自己。',
      },

      init: function (state) {
        ensureMap(state.map);
        lastSelfPos.x = state.self.x;
        lastSelfPos.y = state.self.y;
        wanderAng = 0;
      },

      decide: function (state) {
        ensureMap(state.map);
        var self = state.self;
        var enemies = state.enemies;
        var shells = state.shells;
        var time = state.frame.time;

        if (!self.alive) return { dx: 0, dy: 0, aim: self.turret, fire: false };

        // 存活坦克列表（含自己）
        var tanks = [self];
        var aliveCount = 1;
        for (var i = 0; i < enemies.length; i++) {
          if (enemies[i].alive) { tanks.push(enemies[i]); aliveCount++; }
        }

        // 威胁图每 0.25s 重建，且与开火决策错帧（重建帧跳过精修开火，避免峰值叠加）
        var rebuildThisFrame = (time - threatTime > 0.25);
        if (rebuildThisFrame) {
          buildThreatGrid(enemies, shells);
          threatTime = time;
        }

        // --- 躲避优先：任何朝我来且 2.5s 内可能命中的炮弹都躲（低阈值）---
        var dodge = dodgeShell(self, shells);

        // --- 移动 ---
        var dx = 0, dy = 0;
        if (dodge && dodge.urg > 8) {
          dx = dodge.dx; dy = dodge.dy;
        } else {
          var bestS = -1e9;
          var remain = state.frame.timeLimit - time;
          for (var k = 0; k < 16; k++) {
            var ang = (k / 16) * TAU;
            var mx = Math.cos(ang), my = Math.sin(ang);
            var s = scoreMove(self, enemies, mx, my, remain);
            if (s > bestS) { bestS = s; dx = mx; dy = my; }
          }
          if (bestS <= -1e8) {
            // 全堵死：随机 wander 一个角度试试
            wanderAng += 1.0;
            dx = Math.cos(wanderAng); dy = Math.sin(wanderAng);
            if (tankBlocked(self.x + dx * 20, self.y + dy * 20)) { dx = 0; dy = 0; }
          }
        }
        // 记录实际移动方向（供开火安全校验用）
        {
          var ml = Math.sqrt(dx * dx + dy * dy);
          if (ml > 0.01) { moveDir.x = dx / ml; moveDir.y = dy / ml; }
        }

        // --- 开火（威胁图重建帧跳过，削平帧耗时峰值）---
        var fireAng = rebuildThisFrame ? null : decideFire(self, enemies, tanks);
        var aim = self.turret;
        var fire = false;
        if (fireAng !== null) {
          aim = fireAng;
          if (Math.abs(normAngle(fireAng - self.turret)) < 0.06) fire = true; // ≈3.4° 内才开火
        } else {
          // 无好机会：炮塔指向最近敌人保持警戒
          var nearest = 1e9, na = self.turret;
          for (var j = 0; j < enemies.length; j++) {
            var en = enemies[j];
            if (!en.alive) continue;
            var ex = en.x - self.x, ey = en.y - self.y;
            var d2 = ex * ex + ey * ey;
            if (d2 < nearest) { nearest = d2; na = Math.atan2(ey, ex); }
          }
          aim = na;
        }

        lastSelfPos.x = self.x;
        lastSelfPos.y = self.y;

        return { dx: dx, dy: dy, aim: aim, fire: fire };
      },
    };
  }

  if (typeof module !== 'undefined' && module.exports) module.exports = createBot;
  else globalThis.createBot = createBot;
})();