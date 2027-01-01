/* ============================================================
 * build.mjs —— 生成选手清单 bots_manifest.js
 * 用法：在 arena/ 目录下运行  node build.mjs
 *
 * 只扫描 ../bots 下各选手文件夹的【文件名】（约定每个文件夹恰好
 * 一个 .js 参赛脚本），绝不读取任何脚本内容 —— 黑盒原则。
 * 重新生成后刷新赛场页面即可生效。
 * ============================================================ */
import { readdirSync, existsSync, writeFileSync } from 'node:fs';
import { join, dirname } from 'node:path';
import { fileURLToPath } from 'node:url';

const arenaDir = dirname(fileURLToPath(import.meta.url));
const botsDir = join(arenaDir, '..', 'bots');

const entries = [];

if (existsSync(botsDir)) {
  const dirs = readdirSync(botsDir, { withFileTypes: true })
    .filter(e => e.isDirectory())
    .map(e => e.name)
    .sort();

  for (const folder of dirs) {
    const jsFiles = readdirSync(join(botsDir, folder))
      .filter(f => f.toLowerCase().endsWith('.js'));
    if (jsFiles.length === 1) {
      entries.push({ folder, file: jsFiles[0] });
    } else {
      entries.push({
        folder,
        file: null,
        reason: jsFiles.length === 0
          ? '选手文件夹中没有 .js 文件'
          : `选手文件夹中有 ${jsFiles.length} 个 .js 文件（约定恰好一个），无法确定参赛脚本`,
      });
    }
  }
} else {
  console.warn('警告：未找到 ../bots 目录');
}

const out =
  '// 本文件由 node build.mjs 自动生成：扫描 ../bots 下各选手文件夹\n' +
  '// （只读文件夹与文件名，不读脚本内容 —— 黑盒原则）。\n' +
  `// 生成时间：${new Date().toISOString()}\n` +
  `window.ARENA_BOTS_MANIFEST = ${JSON.stringify({ bots: entries }, null, 2)};\n`;

writeFileSync(join(arenaDir, 'bots_manifest.js'), out, 'utf8');
console.log(`已生成 bots_manifest.js：${entries.length} 个选手文件夹（合法 ${entries.filter(e => e.file).length} 个）`);
