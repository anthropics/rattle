#!/usr/bin/env node
/**
 * 生成 DSH 插件市场索引（market/index.json）。
 *
 * 索引格式见 DSH 文档 docs/user/guide/plugin-market.md#index-format。
 * 生成后把它托管到任意 HTTPS 地址，在 Plugins → Discover 里添加即可。
 *
 * 用法：node scripts/gen-market-index.mjs
 */
import { mkdirSync, readFileSync, writeFileSync } from 'node:fs'
import { dirname, join } from 'node:path'
import { fileURLToPath } from 'node:url'

const here = dirname(fileURLToPath(import.meta.url))
const root = join(here, '..')

const manifest = JSON.parse(readFileSync(join(root, 'package.json'), 'utf8'))
// package.json 的顶层 icon 优先于 ./icon 导出，市场索引跟它保持一致。
const iconFile = manifest.icon ?? 'icon.png'
const icon = readFileSync(join(root, iconFile))
const iconType = iconFile.endsWith('.svg') ? 'image/svg+xml' : 'image/png'
const iconDataUrl = `data:${iconType};base64,${icon.toString('base64')}`

if (Buffer.byteLength(iconDataUrl, 'utf8') > 32 * 1024) {
  console.error(`!! ${iconFile} 的 data URL 超过 32 KiB，市场索引会拒绝它`)
  process.exit(1)
}

const repository = manifest.repository?.url?.replace(/^git\+/, '').replace(/\.git$/, '')
const published = Math.floor(Date.now() / 1000)

const index = {
  format: 1,
  title: { en: 'xiaohuangbo plugins', zh: 'xiaohuangbo 插件' },
  description: {
    en: 'Community DeepSeek Harness plugins published by xiaohuangbo.',
    zh: 'xiaohuangbo 发布的 DeepSeek Harness 社区插件。',
  },
  metadata: {
    categories: {
      verification: { title: { en: 'Verification', zh: '形式化验证' } },
      languages: { title: { en: 'Languages', zh: '语言与编译器' } },
    },
    labels: {
      'formal-methods': { title: { en: 'Formal methods', zh: '形式化方法' } },
      compiler: { title: { en: 'Compiler', zh: '编译器' } },
      china: { title: { en: 'Mainland China friendly', zh: '中国大陆友好' } },
    },
  },
  plugins: [
    {
      name: manifest.name,
      title: { en: 'Rattle', zh: 'Rattle' },
      description: {
        en: 'Registers the rattle and antt agent skills and adds a rattle tool that drives Bazel, AnTT and the Rattle compiler, with a settings page and a live status chip.',
        zh: '注册 rattle 与 antt 两个 Agent 技能，并提供驱动 Bazel / AnTT / Rattle 编译器的 rattle 工具，带设置页与实时状态胶囊。',
      },
      icon: iconDataUrl,
      author: manifest.author ?? 'xiaohuangbo',
      homepage: manifest.homepage,
      ...(repository === undefined ? {} : { repository: { url: repository, directory: 'dsh-plugin' } }),
      metadata: {
        category: 'verification',
        labels: ['formal-methods', 'compiler', 'china'],
      },
      versions: [
        {
          version: manifest.version,
          publishTimestamp: published,
          source: { type: 'npm', registry: 'https://registry.npmjs.org' },
          engines: { dsh: manifest.engines.dsh },
        },
      ],
    },
  ],
}

mkdirSync(join(root, 'market'), { recursive: true })
const target = join(root, 'market', 'index.json')
writeFileSync(target, `${JSON.stringify(index, null, 2)}\n`)

console.log(`已生成 ${target}`)
console.log(`插件：${manifest.name}@${manifest.version}`)
console.log(`图标 data URL：${iconDataUrl.length} 字节`)
