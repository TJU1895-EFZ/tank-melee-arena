/* ============================================================
 * 赛场模块 6/6：观赛渲染（Canvas 960×640 逻辑像素 1:1）
 * 规格来源：ARENA_TASK.md 第 8 节
 *  - 每辆坦克不同颜色 + 名字标签
 *  - 作者模型小字标注（必做）：坦克上方、主体色半透明、随车移动、
 *    出局后消失、超长截断加 …、过近时上下错开
 *  - 炮弹旁显示剩余反弹次数
 * ============================================================ */
(function (global) {
  'use strict';

  const CELL = 32;
  const W = 960, H = 640;

  const PALETTE = [
    '#ff5c5c', '#4dc3ff', '#6ee06e', '#ffb84d',
    '#b06eff', '#ff6ec7', '#5cf0d0', '#e8e35c',
  ];

  const FLOOR = '#20242e';
  const GRID = '#272c38';
  const WALL = '#4d5670';
  const WALL_EDGE = '#5d6890';

  function truncate(s, max) {
    s = String(s);
    return s.length > max ? s.slice(0, max) + '…' : s;
  }

  /* 主入口：draw(ctx, match, colors)  colors: {tankId: '#hex'} */
  function draw(ctx, match, colors, opts) {
    opts = opts || {};
    ctx.clearRect(0, 0, W, H);

    // 地板 + 网格
    ctx.fillStyle = FLOOR;
    ctx.fillRect(0, 0, W, H);
    ctx.strokeStyle = GRID;
    ctx.lineWidth = 1;
    ctx.beginPath();
    for (let c = 1; c < 30; c++) { ctx.moveTo(c * CELL + 0.5, 0); ctx.lineTo(c * CELL + 0.5, H); }
    for (let r = 1; r < 20; r++) { ctx.moveTo(0, r * CELL + 0.5); ctx.lineTo(W, r * CELL + 0.5); }
    ctx.stroke();

    // 墙
    for (let r = 0; r < match.map.length; r++) {
      const row = match.map[r];
      for (let c = 0; c < row.length; c++) {
        if (row[c] !== '#') continue;
        ctx.fillStyle = WALL;
        ctx.fillRect(c * CELL, r * CELL, CELL, CELL);
        ctx.strokeStyle = WALL_EDGE;
        ctx.strokeRect(c * CELL + 0.5, r * CELL + 0.5, CELL - 1, CELL - 1);
      }
    }

    // 残骸（出局坦克位置）
    for (const t of match.tanks) {
      if (t.alive) continue;
      const color = colors[t.id] || '#888';
      ctx.save();
      ctx.globalAlpha = 0.35;
      ctx.strokeStyle = color;
      ctx.lineWidth = 2;
      ctx.beginPath();
      ctx.arc(t.x, t.y, 12, 0, Math.PI * 2);
      ctx.stroke();
      ctx.beginPath();
      ctx.moveTo(t.x - 7, t.y - 7); ctx.lineTo(t.x + 7, t.y + 7);
      ctx.moveTo(t.x + 7, t.y - 7); ctx.lineTo(t.x - 7, t.y + 7);
      ctx.stroke();
      ctx.restore();
    }

    // 存活坦克
    for (const t of match.tanks) {
      if (!t.alive) continue;
      const color = colors[t.id] || '#fff';

      // 炮管
      ctx.strokeStyle = color;
      ctx.lineWidth = 4;
      ctx.beginPath();
      ctx.moveTo(t.x, t.y);
      ctx.lineTo(t.x + Math.cos(t.turret) * 20, t.y + Math.sin(t.turret) * 20);
      ctx.stroke();

      // 车体
      ctx.fillStyle = color;
      ctx.beginPath();
      ctx.arc(t.x, t.y, 12, 0, Math.PI * 2);
      ctx.fill();
      ctx.strokeStyle = 'rgba(0,0,0,0.5)';
      ctx.lineWidth = 1.5;
      ctx.stroke();

      // 车心点
      ctx.fillStyle = 'rgba(0,0,0,0.55)';
      ctx.beginPath();
      ctx.arc(t.x, t.y, 3.5, 0, Math.PI * 2);
      ctx.fill();
    }

    // 炮弹 + 剩余反弹次数
    for (const s of match.shells) {
      ctx.fillStyle = '#ffd34d';
      ctx.beginPath();
      ctx.arc(s.x, s.y, 3, 0, Math.PI * 2);
      ctx.fill();
      if (opts.showBounceCounts !== false) {
        ctx.fillStyle = 'rgba(255,211,77,0.75)';
        ctx.font = '8px monospace';
        ctx.fillText(String(6 - s.bounces), s.x + 5, s.y - 4);
      }
    }

    // 作者模型小字标注（出局后消失；过近时上下错开）
    const alive = match.tanks.filter(t => t.alive).sort((a, b) => a.y - b.y);
    let prevLabelY = -Infinity;
    for (const t of alive) {
      const color = colors[t.id] || '#fff';
      let ly = t.y - 20;
      if (ly < prevLabelY + 10) ly = prevLabelY + 10;
      prevLabelY = ly;
      ctx.save();
      ctx.globalAlpha = 0.85;
      ctx.fillStyle = color;
      ctx.font = '9px sans-serif';
      ctx.textAlign = 'center';
      ctx.fillText(truncate(t.authorModel, 16), t.x, ly);
      ctx.restore();
    }

    // 名字标签（车下方）
    for (const t of alive) {
      const color = colors[t.id] || '#fff';
      ctx.save();
      ctx.globalAlpha = 0.95;
      ctx.fillStyle = color;
      ctx.font = '10px sans-serif';
      ctx.textAlign = 'center';
      ctx.fillText(truncate(t.name, 14), t.x, t.y + 24);
      ctx.restore();
    }
  }

  global.ArenaRender = { draw, PALETTE, W, H };
})(typeof globalThis !== 'undefined' ? globalThis : this);
