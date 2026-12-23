/**
 * 清单与显示资源测试：package.json、cordis.patch.yml、locale、icon、docs。
 * 运行：node test/manifest.test.mjs
 */
import assert from 'node:assert/strict'
import { existsSync, readFileSync, statSync } from 'node:fs'
import { fileURLToPath } from 'node:url'
import { dirname, join } from 'node:path'

const here = dirname(fileURLToPath(import.meta.url))
const pluginDir = join(here, '..')
const manifest = JSON.parse(readFileSync(join(pluginDir, 'package.json'), 'utf8'))

let passed = 0
function test(name, fn) {
  fn()
  passed += 1
  console.log(`ok - ${name}`)
}

test('package.json 是 ESM 包并声明 dsh bundle', () => {
  assert.equal(manifest.type, 'module')
  assert.equal(manifest.dsh.bundle.patch, './cordis.patch.yml')
  assert.equal(manifest.dsh.client.platform, 'web')
  assert.ok(Array.isArray(manifest.dsh.client.inject))
})

test('engines.dsh 接受当前运行版本', () => {
  assert.equal(manifest.engines.dsh, '^0.3.0-rc.2')
})

test('DSH 提供的运行时依赖保留版本约束，profile 无需另装副本', () => {
  for (const name of ['@deepseek-ai/schemastery', '@deepseek-ai/dsh-typert-protocol']) {
    assert.ok(manifest.peerDependencies[name], name)
    assert.equal(manifest.peerDependenciesMeta[name]?.optional, true, name)
  }
})

test('exports 覆盖运行时与显示资源', () => {
  assert.equal(manifest.exports['.'], './index.js')
  assert.equal(manifest.exports['./client'], './client.js')
  assert.equal(manifest.exports['./locale/*.json'], './locale/*.json')
  assert.equal(manifest.exports['./icon'], './icon.png')
})

test('cordis.patch.yml 指向 ./index.js', () => {
  const patch = readFileSync(join(pluginDir, 'cordis.patch.yml'), 'utf8')
  assert.match(patch, /id:\s*dsh-rattle/)
  assert.match(patch, /name:\s*'\.\/index\.js'/)
})

test('locale 文件可解析且含 meta', () => {
  for (const locale of ['en', 'zh']) {
    const data = JSON.parse(readFileSync(join(pluginDir, 'locale', `${locale}.json`), 'utf8'))
    assert.equal(typeof data.meta.title, 'string')
    assert.ok(data.meta.title.length > 0)
    assert.ok(data.meta.description.length > 20)
    assert.equal(typeof data.meta.detail, 'string')
  }
})

test('locale 声明的 detail 文档存在', () => {
  for (const locale of ['en', 'zh']) {
    const data = JSON.parse(readFileSync(join(pluginDir, 'locale', `${locale}.json`), 'utf8'))
    const detail = join(pluginDir, data.meta.detail)
    assert.ok(existsSync(detail), `缺少 ${data.meta.detail}`)
    const text = readFileSync(detail, 'utf8').trim()
    assert.equal(text.split('\n').length, 1, 'detail 文档应只有一行图片')
    assert.match(text, /^!\[.+\]\(preview\.svg\)$/)
  }
})

test('icon.png 存在且不超过 256 KiB', () => {
  const icon = join(pluginDir, 'icon.png')
  assert.ok(existsSync(icon))
  assert.ok(statSync(icon).size < 256 * 1024)
  // PNG 的 magic number：\x89PNG\r\n\x1a\n。DSH 按图片解码，解不开就退回默认图标。
  assert.deepEqual([...readFileSync(icon).subarray(0, 8)], [0x89, 0x50, 0x4e, 0x47, 0x0d, 0x0a, 0x1a, 0x0a])
  // 顶层 icon 优先于 ./icon 导出（DSH app-boot 的 iconOf），路径相对于清单目录。
  assert.equal(manifest.icon, './icon.png')
})

test('preview.svg 是自包含的 640x300', () => {
  const svg = readFileSync(join(pluginDir, 'docs', 'preview.svg'), 'utf8')
  assert.match(svg, /width="640" height="300"/)
  assert.doesNotMatch(svg, /<script|<style|onload=|foreignObject/)
})

test('技能文件随包分发', () => {
  for (const dir of ['rattle', 'antt']) {
    assert.ok(existsSync(join(pluginDir, 'skills', dir, 'SKILL.md')), `缺少技能 ${dir}`)
  }
  assert.ok(existsSync(join(pluginDir, 'skills', 'rattle', 'references', 'lemmas.md')))
})

test('files 列表覆盖运行时文件', () => {
  for (const entry of ['index.js', 'client.js', 'cordis.patch.yml', 'icon.png', 'locale/*.json', 'skills', 'docs', 'lib', 'anti-rattle', 'bin']) {
    assert.ok(manifest.files.includes(entry), `files 缺少 ${entry}`)
  }
})

console.log(`\n${passed} passed`)
