'use strict';
/* ============================================================
 * 临时 mock bots（仅赛场自测用，按任务书第 9 节要求放在 arena/test/
 * 下，绝不放入 bots/）。每个 mock 直接返回 bot 对象（不经加载器）。
 * ============================================================ */

function makeMock(opts = {}) {
  opts = opts || {};
  const state = { initCalls: 0, decideCalls: 0 };

  const bot = {
    meta: {
      name: opts.name || 'Mock',
      authorModel: opts.authorModel || 'MockLLM',
    },

    init() { state.initCalls++; },

    decide(s) {
      state.decideCalls++;

      if (opts.throwError) {
        throw new Error(opts.throwMessage || 'mock decide error');
      }
      if (opts.slowMs) {
        const t0 = performance.now();
        while (performance.now() - t0 < opts.slowMs) { /* 忙等模拟超时 */ }
      }
      if (opts.nan) {
        return { dx: NaN, dy: NaN, aim: NaN, fire: NaN };
      }
      if (opts.behavior === 'idle') {
        return { dx: 0, dy: 0, aim: s.self.turret, fire: false };
      }

      // 默认 gunner：直瞄最近的存活敌人，缓慢逼近，对准即射
      let target = null, bd = Infinity;
      for (const e of s.enemies) {
        if (!e.alive) continue;
        const d = Math.hypot(e.x - s.self.x, e.y - s.self.y);
        if (d < bd) { bd = d; target = e; }
      }
      if (!target) return { dx: 0, dy: 0, aim: s.self.turret, fire: false };

      const ang = Math.atan2(target.y - s.self.y, target.x - s.self.x);
      const diff = Math.abs(Math.atan2(Math.sin(ang - s.self.turret), Math.cos(ang - s.self.turret)));
      const fire = s.self.cooldown <= 0.02 && diff < 0.08;
      return { dx: Math.cos(ang), dy: Math.sin(ang), aim: ang, fire };
    },
  };

  bot.__state = state;
  return bot;
}

module.exports = { makeMock };
