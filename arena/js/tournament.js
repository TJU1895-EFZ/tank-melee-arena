/* ============================================================
 * 赛场模块 4/6：赛制调度与积分（循环赛）
 * 规格来源：ARENA_TASK.md 第 7 节
 *  - 默认共 5 局，每局换一张新地图（随机种子不同），总分累计
 *  - 名次分：第 1 名 10、第 2 名 6、第 3 名 4、第 4 名 2、其余 0
 *  - 每击毁一辆 +3
 *  - DQ 出局：名次分归零，击杀保留（击杀分 +3 亦保留，见 README 审计说明）
 * ============================================================ */
(function (global) {
  'use strict';

  const RANK_POINTS = [10, 6, 4, 2];
  const KILL_POINTS = 3;

  class Tournament {
    /* defs: 加载成功的选手定义列表 */
    constructor(defs, rounds) {
      this.roundsTotal = rounds;
      this.roundIndex = -1;
      this.match = null;
      this.roundReports = [];
      this.standings = new Map();
      for (const d of defs) {
        this.standings.set(d.id, {
          id: d.id,
          name: d.name,
          authorModel: d.authorModel,
          total: 0,
          kills: 0,
          rounds: [], // { round, rank, points, kills, dq, alive, survivalTime }
        });
      }
    }

    beginRound(index, match) {
      this.roundIndex = index;
      this.match = match;
    }

    /* 一局结束：结算名次分 + 击杀分，累计总分，生成本局战报 */
    endRound() {
      const m = this.match;
      if (!m || !m.over) throw new Error('endRound 调用时该局尚未结束');
      const res = m.result;

      const report = {
        index: this.roundIndex,
        seed: m.seed,
        endReason: res.reason,
        simTime: Math.round(m.time * 1000) / 1000,
        timeline: m.events.slice(), // 存活时间线（kill/dq/error/timeout 事件）
        ranks: [],
      };

      res.order.forEach((entry, i) => {
        const t = entry.tank; // result.order 元素为 {tank, rank} 包装
        const rank = entry.rank;
        let rankPoints = rank <= 4 ? RANK_POINTS[rank - 1] : 0;
        if (t.dq) rankPoints = 0; // DQ：名次分归零
        const killPoints = KILL_POINTS * t.kills;
        const points = rankPoints + killPoints;
        const survivalTime = t.alive ? m.time : t.deathTime;

        const s = this.standings.get(t.id);
        s.total += points;
        s.kills += t.kills;
        s.rounds.push({
          round: this.roundIndex,
          rank,
          points,
          kills: t.kills,
          dq: !!t.dq,
          alive: t.alive,
          survivalTime: Math.round(survivalTime * 1000) / 1000,
        });

        report.ranks.push({
          id: t.id,
          rank,
          points,
          rankPoints,
          killPoints,
          kills: t.kills,
          dq: !!t.dq,
          alive: t.alive,
          survivalTime: Math.round(survivalTime * 1000) / 1000,
        });
      });

      this.roundReports.push(report);
      this.match = null;
      return report;
    }

    sortedStandings() {
      return this.standings.values ? [...this.standings.values()] : [];
    }

    /* 导出 JSON 战报 */
    report(meta) {
      const list = [];
      this.standings.forEach(s => list.push(s));
      list.sort((a, b) => b.total - a.total || b.kills - a.kills || (a.id < b.id ? -1 : 1));
      return {
        generatedAt: new Date().toISOString(),
        roundsTotal: this.roundsTotal,
        abstained: (meta && meta.abstained) || [],
        rounds: this.roundReports,
        standings: list.map(s => ({
          id: s.id,
          name: s.name,
          authorModel: s.authorModel,
          total: s.total,
          kills: s.kills,
          perRound: s.rounds,
        })),
      };
    }
  }

  const API = { Tournament, RANK_POINTS, KILL_POINTS };

  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  else global.ArenaTournament = API;
})(typeof globalThis !== 'undefined' ? globalThis : this);
