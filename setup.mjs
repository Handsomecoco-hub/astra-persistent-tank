// 在獨立資料夾組裝試打環境。不連網、不執行安裝指令、不改動來源專案。
import { createHash } from 'node:crypto'
import { existsSync, lstatSync, mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, join, resolve } from 'node:path'
import { fileURLToPath } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const target = join(here, 'arena')
const commit = '43c966e56a53c4c0472a4e8c92a08fa48d45b192'
const gameHash = '32af606e9877bcd36ba267508feca6c56ad6008491d45b0cc970f9c0bca4aa57'
const botHash = '04b09bf091b058aa7ee3f5240f5050813bc0f839e795799d06975e1242726486'
const bot = 'GPT-6.3-Astra-Persistent.ts'
const opus = '四家重写/代码/Claude-Opus-5.6.ts'
const usage = '用法　node setup.mjs ../tank-battle'

function build(source) {
  if (existsSync(target)) throw Error('arena 已存在，為保留原有檔案已停止。要重建請先將它改名。')
  if (!existsSync(join(source, opus))) throw Error('找不到原作重寫版。請指定解壓後含有「四家重写」的遊戲根目錄。')
  const contestant = readFileSync(join(here, 'code', bot))
  if (createHash('sha256').update(contestant).digest('hex') !== botHash)
    throw Error('Persistent 版與正式交卷檔不同。請使用原檔，並保留 LF 換行。')

  // 只讀取指定版本的文字檔。忽略原資料夾的 .git、node_modules、個人設定與其他選手的重寫稿。
  const files = new Map()
  function collect(name) {
    const file = join(source, name)
    const info = lstatSync(file)
    if (info.isDirectory()) {
      for (const sub of readdirSync(file)) {
        if (['.DS_Store', 'Thumbs.db', 'desktop.ini'].includes(sub) || sub.startsWith('._')) continue
        collect(name + '/' + sub)
      }
    } else if (info.isFile()) {
      files.set(name, readFileSync(file, 'utf8').replaceAll('\r\n', '\n'))
    } else {
      throw Error('不支援連結或特殊檔案　' + name)
    }
  }
  for (const name of [
    'src', 'scripts', 'tests', 'package.json', 'package-lock.json', 'tsconfig.json',
    'tsconfig.worker.json', 'tsconfig.node.json', 'vite.config.ts', 'index.html',
    'replay.html', 'LICENSE', opus,
  ]) collect(name)

  // 固定按相對路徑排序，逐一加入檔名與內容。不同作業系統的 CRLF / LF 視為相同。
  const hash = createHash('sha256')
  for (const name of [...files.keys()].sort()) hash.update(name + '\0' + files.get(name) + '\0')
  if (hash.digest('hex') !== gameHash)
    throw Error('原作版本不同或有額外檔案。請用 README 連結的新解壓副本。指定版本 ' + commit)

  files.set('src/bots/' + bot, contestant)
  files.set('src/bots/Claude-Opus-5.6.ts', files.get(opus))
  files.delete(opus)
  const index = 'src/bots/index.ts'
  const lineup = 'src/stream/lineup.ts'
  files.set(index, [
    "import { ContestantBot as PersistentAstra } from './GPT-6.3-Astra-Persistent.ts';",
    "import { ContestantBot as RewriteOpus } from './Claude-Opus-5.6.ts';",
    files.get(index).trimEnd(),
    "registerBot('astra-persistent', PersistentAstra, { label: '6.3 Astra(Persistent版)' });",
    "registerBot('opus56-rewrite', RewriteOpus, { label: 'Opus 5.6(重寫版)' });",
    '',
  ].join('\n'))
  files.set(lineup, files.get(lineup).replace("  ['my-tank',", [
    "  ['astra-persistent', 'Persistent', '6.3 Astra(Persistent版)', '#ac81ff', '', '源码里的'],",
    "  ['opus56-rewrite', 'Opus 重寫', 'Opus 5.6(重寫版)', '#ff854d', '', '源码里的'],",
    "  ['my-tank',",
  ].join('\n')))

  mkdirSync(target)
  for (const [name, data] of files) {
    const dest = join(target, name)
    mkdirSync(dirname(dest), { recursive: true })
    writeFileSync(dest, data, { flag: 'wx' })
  }
  console.log('試打環境已建立。請在本專案根目錄依序執行')
  console.log('  cd arena\n  npm ci\n  npm run dev')
  console.log('在「源码里的」選擇 Persistent 和 Opus 重寫。')
}

try {
  if (process.argv.length !== 3 || ['--help', '-h'].includes(process.argv[2])) {
    console.log(usage)
    if (process.argv.length !== 3) process.exitCode = 1
  } else {
    build(resolve(process.argv[2]))
  }
} catch (error) {
  console.error(error.message)
  process.exitCode = 1
}
