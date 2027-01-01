/* ============================================================
 * 赛场主控：加载 → 循环赛调度 → 渲染 → HUD → 记分板 → 战报导出
 * 观赛辅助：速度倍率 0.5×/1×/2×/4×（用累积器推进：每 rAF 把倍率累加进账，
 * 满 1 才前进一步逻辑帧，不足 1 的余量留到下一帧——逻辑步长恒为 1/60s，
 * 0.5× 即每两帧推进一步）、暂停/继续。
 * ============================================================ */
(function () {
  'use strict';

  const $ = (id) => document.getElementById(id);
  const MapGen = globalThis.ArenaMap;
  const MatchCtor = globalThis.ArenaMatch.Match;
  const TournamentCtor = globalThis.ArenaTournament.Tournament;

  const PALETTE = globalThis.ArenaRender.PALETTE;

  let loadedDefs = [];       // {id, name, authorModel, bot, color}
  let tournament = null;
  let currentMatch = null;
  let eventPtr = 0;
  let running = false;
  let paused = false;
  let speed = 1;
  let totalRounds = 5;

  /* ---------- 日志 ---------- */
  function logLine(html) {
    const div = document.createElement('div');
    div.className = 'log-line';
    div.innerHTML = html;
    const box = $('log');
    box.prepend(div);
    while (box.children.length > 200) box.removeChild(box.lastChild);
  }

  function esc(s) {
    return String(s).replace(/[&<>"]/g, ch => ({
      '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;',
    }[ch]));
  }

  function drainEvents(match) {
    for (; eventPtr < match.events.length; eventPtr++) {
      const e = match.events[eventPtr];
      switch (e.type) {
        case 'kill':
          logLine(e.self
            ? `💥 [${e.t}s] <b>${esc(e.victim)}</b> 被自己的炮弹击毁`
            : `💥 [${e.t}s] <b>${esc(e.killer)}</b> 击毁 <b>${esc(e.victim)}</b>（反弹 ${e.bounces} 次）`);
          break;
        case 'dq':
          logLine(`⛔ [${e.t}s] <b>${esc(e.tank)}</b> 被判负（DQ）：${esc(e.reason)}`);
          break;
        case 'error':
          logLine(`⚠️ [${e.t}s] <b>${esc(e.tank)}</b> decide 异常：${esc(e.message)}`);
          break;
        case 'timeout':
          logLine(`⏱ [${e.t}s] <b>${esc(e.tank)}</b> 超时帧 ${e.count}/30（${e.ms}ms）`);
          break;
        case 'end':
          logLine(`🏁 [${e.t}s] 本局结束（${e.reason === 'timeout' ? '超时结算' : '仅剩最后存活者'}）`);
          break;
        default:
          break;
      }
    }
  }

  /* ---------- HUD ---------- */
  function updateHUD() {
    if (!currentMatch) { $('hud').textContent = '待开赛'; return; }
    const m = currentMatch;
    const alive = m.tanks.filter(t => t.alive).length;
    const remain = Math.max(0, m.timeLimit - m.time);
    $('hud').textContent =
      `第 ${tournament.roundIndex + 1}/${totalRounds} 局 · 存活 ${alive} · 剩余 ${remain.toFixed(1)}s · ${paused ? '已暂停' : speed + '×'}`;
  }

  function renderAll() {
    if (currentMatch) {
      globalThis.ArenaRender.draw(ctx, currentMatch, colorMap, { showBounceCounts: true });
    }
    updateHUD();
  }

  const canvas = $('arena');
  const ctx = canvas.getContext('2d');
  let colorMap = {};

  /* ---------- 记分板 ---------- */
  function rankLabel(r, dq) {
    const names = ['🥇1st', '🥈2nd', '🥉3rd'];
    return (names[r - 1] || (r + 'th')) + (dq ? '(DQ)' : '');
  }

  function updateScoreboard() {
    if (!tournament) return;
    const list = [];
    tournament.standings.forEach(s => list.push(s));
    list.sort((a, b) => b.total - a.total || b.kills - a.kills || (a.id < b.id ? -1 : 1));
    const tbody = $('scoreboard-body');
    tbody.innerHTML = '';
    list.forEach((s, i) => {
      const detail = s.rounds.map(r => rankLabel(r.rank, r.dq)).join(' · ') || '—';
      const tr = document.createElement('tr');
      tr.innerHTML =
        `<td>${i + 1}</td>` +
        `<td><span class="dot" style="background:${colorMap[s.id] || '#999'}"></span>${esc(s.name)}</td>` +
        `<td class="model">${esc(s.authorModel)}</td>` +
        `<td><b>${s.total}</b></td>` +
        `<td>${s.kills}</td>` +
        `<td class="detail">${esc(detail)}</td>`;
      tbody.appendChild(tr);
    });
  }

  /* ---------- 弃权列表 ---------- */
  function showLoadSummary(results) {
    const box = $('bot-list');
    box.innerHTML = '';
    for (const r of results) {
      const div = document.createElement('div');
      div.className = 'bot-item ' + (r.ok ? 'ok' : 'bad');
      div.innerHTML = r.ok
        ? `<span class="dot" style="background:${colorMap[r.id]}"></span><b>${esc(r.name)}</b>` +
          `<span class="model">${esc(r.authorModel)}</span><span class="folder">${esc(r.folder)}</span>`
        : `<span class="dot bad"></span><b>${esc(r.folder)}</b> — 弃权：${esc(r.reason)}`;
      box.appendChild(div);
    }
    const nOk = results.filter(r => r.ok).length;
    const info = document.createElement('div');
    info.className = 'load-info';
    info.textContent = `成功加载 ${nOk} 个，弃权 ${results.length - nOk} 个` +
      (nOk < 2 ? '。参赛数不足 2，无法开赛。' : '');
    box.appendChild(info);
  }

  /* ---------- 开赛 ---------- */
  async function startTournament() {
    if (running) return;
    running = true;
    paused = false;
    $('btn-start').disabled = true;
    $('btn-pause').disabled = false;
    $('btn-pause').textContent = '暂停';
    $('btn-export').disabled = true;
    $('log').innerHTML = '';
    $('banner').classList.add('hidden');

    totalRounds = Math.min(20, Math.max(1, parseInt($('rounds-input').value, 10) || 5));
    tournament = new TournamentCtor(loadedDefs, totalRounds);
    logLine(`🏆 锦标赛开始：${loadedDefs.length} 名选手 × ${totalRounds} 局循环赛`);

    for (let i = 0; i < totalRounds; i++) {
      const seed = (Math.random() * 0xFFFFFFFF) >>> 0;
      const gen = MapGen.generateMap(seed);
      if (gen.fallback) logLine(`🗺 第 ${i + 1} 局使用了回退默认地图（种子 ${gen.seed}）`);
      const spawns = MapGen.pickSpawns(gen.map, loadedDefs.length, MapGen.mulberry32(seed ^ 0x5bf03635));
      const match = new MatchCtor(loadedDefs, gen.map, gen.seed, { spawns });
      tournament.beginRound(i, match);
      currentMatch = match;
      eventPtr = 0;
      logLine(`🎮 第 ${i + 1} 局开始（地图种子 ${gen.seed}，内部墙 ${gen.internalWalls}）`);

      await runMatch(match);

      const report = tournament.endRound();
      updateScoreboard();
      drainEvents(match);
      showRoundBanner(report);
      await sleep(1800);
      $('banner').classList.add('hidden');
    }

    currentMatch = null;
    running = false;
    $('btn-pause').disabled = true;
    $('btn-export').disabled = false;
    const list = [];
    tournament.standings.forEach(s => list.push(s));
    list.sort((a, b) => b.total - a.total || b.kills - a.kills);
    const champ = list[0];
    logLine(`🏆 锦标赛结束：冠军 <b>${esc(champ.name)}</b>（${esc(champ.authorModel)}，${champ.total} 分）`);
    showFinalBanner(list);
  }

  function runMatch(match) {
    return new Promise((resolve) => {
      let stepAcc = 0; // 倍率累积器：支持 0.5× 这类不足一步的倍速
      function frame() {
        if (match.over) {
          renderAll();
          resolve();
          return;
        }
        if (!paused) {
          stepAcc += speed;
          while (stepAcc >= 1) {
            stepAcc -= 1;
            match.step(1 / 60);
            if (match.over) break;
          }
        }
        drainEvents(match);
        renderAll();
        requestAnimationFrame(frame);
      }
      requestAnimationFrame(frame);
    });
  }

  function sleep(ms) { return new Promise(r => setTimeout(r, ms)); }

  function showRoundBanner(report) {
    const b = $('banner');
    const rows = report.ranks.map(r => {
      const s = tournament.standings.get(r.id);
      return `<div class="banner-row">` +
        `<span>${rankLabel(r.rank, r.dq)}</span>` +
        `<b>${esc(s.name)}</b>` +
        `<span class="model">${esc(s.authorModel)}</span>` +
        `<span>存活 ${r.survivalTime}s · 击杀 ${r.kills} · +${r.points} 分</span></div>`;
    }).join('');
    b.innerHTML = `<h2>第 ${report.index + 1} 局结束（${report.endReason === 'timeout' ? '超时结算' : '最后存活者获胜'}）</h2>${rows}`;
    b.classList.remove('hidden');
  }

  function showFinalBanner(list) {
    const b = $('banner');
    const rows = list.map((s, i) =>
      `<div class="banner-row"><span>${i + 1}</span><b>${esc(s.name)}</b>` +
      `<span class="model">${esc(s.authorModel)}</span>` +
      `<span>${s.total} 分 · ${s.kills} 击杀</span></div>`).join('');
    b.innerHTML = `<h2>🏆 锦标赛总排名</h2>${rows}` +
      `<p class="hint">点击「导出战报 JSON」获取完整战报。</p>`;
    b.classList.remove('hidden');
  }

  /* ---------- 战报导出 ---------- */
  function exportReport() {
    if (!tournament) return;
    const abstained = [];
    for (const r of window.__loadResults || []) {
      if (!r.ok) abstained.push({ folder: r.folder, reason: r.reason });
    }
    const data = tournament.report({ abstained });
    const blob = new Blob([JSON.stringify(data, null, 2)], { type: 'application/json' });
    const a = document.createElement('a');
    a.href = URL.createObjectURL(blob);
    a.download = 'arena_report_' + new Date().toISOString().replace(/[:.]/g, '-') + '.json';
    a.click();
    URL.revokeObjectURL(a.href);
    logLine('📄 战报 JSON 已导出');
  }

  /* ---------- 启动 ---------- */
  async function boot() {
    $('btn-start').addEventListener('click', startTournament);
    $('btn-pause').addEventListener('click', () => {
      paused = !paused;
      $('btn-pause').textContent = paused ? '继续' : '暂停';
    });
    $('speed-select').addEventListener('change', (e) => {
      speed = parseFloat(e.target.value) || 1;
    });
    $('btn-export').addEventListener('click', exportReport);

    const manifest = globalThis.ARENA_BOTS_MANIFEST;
    if (!manifest) {
      showLoadSummary([{ ok: false, folder: 'bots_manifest.js', reason: '清单缺失：请先在 arena/ 目录运行 node build.mjs 生成选手清单，然后刷新页面' }]);
      logLine('❌ 缺少 bots_manifest.js（node build.mjs 生成）');
      return;
    }

    // 预分配颜色（按清单顺序，稳定）
    manifest.bots.forEach((b, i) => { b.__color = PALETTE[i % PALETTE.length]; });

    const results = await globalThis.ArenaLoader.loadAll(manifest, (type, folder, msg) => {
      if (type === 'load') logLine(`✅ 选手加载成功：<b>${esc(folder)}</b> — ${esc(msg)}`);
      else logLine(`❌ 选手弃权：<b>${esc(folder)}</b> — ${esc(msg)}`);
    });

    loadedDefs = [];
    colorMap = {};
    manifest.bots.forEach((b, i) => {
      const r = results[i];
      if (r && r.ok) {
        loadedDefs.push({ id: 'tank_' + i, name: r.name, authorModel: r.authorModel, bot: r.bot });
        colorMap['tank_' + i] = b.__color;
        r.id = 'tank_' + i;
      }
    });
    window.__loadResults = results;
    showLoadSummary(results);

    if (loadedDefs.length < 2) {
      $('btn-start').disabled = true;
      logLine('❌ 参赛数不足 2，无法开赛');
    } else {
      $('btn-start').disabled = false;
    }

    // 空场预热渲染
    globalThis.ArenaRender.draw(ctx, {
      map: Array.from({ length: 20 }, (_, r) =>
        r === 0 || r === 19 ? '#'.repeat(30) : '#' + '.'.repeat(28) + '#'),
      tanks: [], shells: [],
    }, {}, {});
  }

  document.addEventListener('DOMContentLoaded', boot);
})();
