/* ============================================================
 * 赛场模块 5/6：参赛脚本加载器
 * 规格来源：ARENA_TASK.md 第 2、6 节
 *
 * - 扫描清单来自 bots_manifest.js（由 node build.mjs 生成，只读
 *   各选手文件夹的文件名，不读脚本内容 —— 黑盒原则）
 * - 动态注入 <script>，取其导出的 createBot 工厂函数
 * - 合法性校验：meta.name / meta.authorModel / decide 缺一即弃权
 * - 加载阶段异常 → 该选手弃权，不影响其他选手
 * - 越权探测（尽力而为）：在脚本注入 + 工厂调用期间，用访问器
 *   陷阱替换 window 上的违禁全局对象（fetch / XMLHttpRequest /
 *   WebSocket / localStorage / document / window 等），任何触碰
 *   即抛错 → 该选手弃权。局限说明见 arena/README.md。
 * ============================================================ */
(function (global) {
  'use strict';

  /* 陷阱窗口期内必须用预先捕获的引用，否则我们自己也会触发陷阱 */
  const docRef = document;
  const headRef = docRef.head;

  const FORBIDDEN = [
    'fetch', 'XMLHttpRequest', 'WebSocket', 'EventSource',
    'Worker', 'SharedWorker', 'localStorage', 'sessionStorage',
    'indexedDB', 'caches',
    'document', 'window', 'top', 'parent', 'frames',
    'location', 'navigator', 'history', 'alert',
  ];

  function installTraps(store) {
    for (const name of FORBIDDEN) {
      let desc = null;
      try { desc = Object.getOwnPropertyDescriptor(global, name); } catch (e) { /* ignore */ }
      store.push({ name, desc });
      const msg = '[赛场判罚] 检测到违禁全局对象访问: ' + name + '（加载阶段越权 → 弃权）';
      try {
        Object.defineProperty(global, name, {
          configurable: true,
          get() { throw new Error(msg); },
          set() { throw new Error(msg); },
        });
      } catch (e) { /* 该属性不可配置（浏览器差异），记录为无法探测 */ }
    }
  }

  function removeTraps(store) {
    for (const { name, desc } of store) {
      try {
        if (desc) Object.defineProperty(global, name, desc);
        else delete global[name];
      } catch (e) { /* ignore */ }
    }
  }

  function injectScript(src) {
    return new Promise((resolve, reject) => {
      const s = docRef.createElement('script');
      s.src = src;
      s.onload = () => resolve();
      s.onerror = () => reject(new Error('脚本文件加载失败（路径或读取错误）'));
      headRef.appendChild(s);
    });
  }

  /* 逐个加载清单中的选手脚本，返回 {ok, folder, ...} 数组 */
  async function loadAll(manifest, onLog) {
    const log = onLog || (() => {});
    const results = [];

    for (const entry of manifest.bots) {
      const folder = entry.folder;
      if (!entry.file) {
        results.push({ ok: false, folder, reason: entry.reason || '清单条目不合法' });
        log('abstain', folder, entry.reason);
        continue;
      }
      const src = '../bots/' + folder + '/' + entry.file;
      const traps = [];
      try {
        delete global.createBot; // 清理前一个脚本可能残留的导出
        installTraps(traps);
        await injectScript(src);

        const factory = global.createBot;
        delete global.createBot; // 防止下一个脚本读到上一个的导出
        if (typeof factory !== 'function') {
          throw new Error('未导出 createBot 工厂函数');
        }

        // 工厂调用也在陷阱窗口内执行（脚本可能在工厂里预取违禁引用）
        const bot = factory();
        if (!bot || typeof bot !== 'object') throw new Error('createBot() 未返回对象');
        if (typeof bot.decide !== 'function') throw new Error('缺少 decide(state) 方法');
        if (!bot.meta || typeof bot.meta.name !== 'string' || !bot.meta.name) {
          throw new Error('meta.name 缺失或非法');
        }
        if (typeof bot.meta.authorModel !== 'string' || !bot.meta.authorModel) {
          throw new Error('meta.authorModel 缺失或非法（记分板必填）');
        }

        results.push({
          ok: true,
          folder,
          src,
          bot,
          name: bot.meta.name,
          authorModel: bot.meta.authorModel,
          intro: typeof bot.meta.intro === 'string' ? bot.meta.intro : '',
        });
        log('load', folder, bot.meta.name + '（' + bot.meta.authorModel + '）');
      } catch (e) {
        const reason = String((e && e.message) || e);
        results.push({ ok: false, folder, src, reason });
        log('abstain', folder, reason);
      } finally {
        removeTraps(traps);
      }
    }
    return results;
  }

  const API = { loadAll, FORBIDDEN };

  if (typeof module !== 'undefined' && module.exports) module.exports = API;
  else global.ArenaLoader = API;
})(typeof globalThis !== 'undefined' ? globalThis : this);
