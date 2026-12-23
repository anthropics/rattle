# @xiaohuangbo/dsh-rattle · Rattle 插件

[![powered by dsh](https://img.shields.io/badge/powered_by-dsh-4D6BFE?style=flat-square&logo=deepseek&logoColor=white)](https://github.com/deepseek-ai/deepseek-harness)

> English: [README.md](README.md)

把 [Rattle](../README.zh.md) 验证语言与 AnTT 证明助手接进 DeepSeek Harness：注册两个 Agent 技能、提供一个驱动工具链的模型工具、并给出中文优先的设置页与工具链状态卡。

## 这是什么

Rattle 是一门类 Rust 的依赖类型语言，契约与证明用 AnTT 书写；它的编译器自举、后端经过验证。这个插件让 DSH 里的 agent 直接用上这套工具链：

- **技能**：注册仓库自带的 `rattle` 与 `antt` 两个 Agent Skill（含 `references/` 参考文档），agent 遇到 `.rt` / `.antt` 文件时能按技能里的方法写契约、补证明、改错误。
- **工具**：注册模型工具 `rattle`，用五个动作驱动 Bazel / AnTT / Rattle 编译器，带超时、取消与输出上限。
- **网页设置**：设置页里多一页「Rattle」，配置仓库根与工具链路径，改动即时生效。
- **工具链状态**：设置页顶部显示 bazel / antt / rattle 是否就绪，带路径、版本与一键刷新，不占用输入栏。
- **Anti-Rattle**：vendor 了 [`anti-rattle`](./anti-rattle/README.md)——一套 Python 写的行为性代码破坏检测（`AR-01..AR-06`）、5-mutant 非空转引擎、技能 linter 与 `NERFAudit` 桥。它的 `anti-rattle` 技能一并注册，`bin/anti-rattle` 让 CLI 不用 `pip install` 就能跑。

插件**不内置** Rattle 语言与证明助手；它指向你本地的仓库检出。

## 安装

DSH 在运行时提供 `@deepseek-ai/schemastery` 和 `@deepseek-ai/dsh-typert-protocol`。这两个包在运行时仍然必需，标记为可选同伴依赖是为了让 pnpm 无需在每个 profile 里另装副本。

### 从 npm（推荐）

```bash
dsh plugin --profile web add @xiaohuangbo/dsh-rattle
```

固定版本：

```bash
dsh plugin --profile web add @xiaohuangbo/dsh-rattle@0.1.0
```

### 从本仓库离线安装（中国大陆 / 内网）

不依赖外网 registry，直接打包成 tgz 安装：

```bash
cd dsh-plugin
npm run pack:offline          # 生成 dist/xiaohuangbo-dsh-rattle-<版本>.tgz 与 sha256
bash scripts/install-offline.sh
```

脚本默认把 `dist/` 中最新的 tgz 装到 `web` 配置。可用 `--profile tui` 指定其他配置，用 `--dir` 链接插件目录，或传入相对于当前工作目录的 tgz 路径。仅复制了安装包时，运行 `dsh plugin --profile web add "$PWD/package.tgz"`，将文件名换成实际包名。没有 `dsh` 命令时，在网页 **Plugins → Add plugin** 里选本地目录或 tgz。

### 内网私有 registry

```bash
# 1) 目标机器上把 scope 指向你的私有 registry（Verdaccio / Nexus / 腾讯云杉等）
npm config set @xiaohuangbo:registry https://npm.example.internal

# 2) 安装
dsh plugin --profile web add @xiaohuangbo/dsh-rattle
```

`scripts/setup-mirror.sh` 会顺手把 npm 默认 registry 换成 npmmirror（淘宝镜像），加快依赖下载：

```bash
bash scripts/setup-mirror.sh          # 设置 registry=https://registry.npmmirror.com
bash scripts/setup-mirror.sh --reset  # 恢复官方 registry
```

### 作为 DSH 插件市场索引

`market/index.json` 是符合 DSH 插件市场索引格式的清单。把它托管到任意 HTTPS 地址（GitHub Pages、Gitee Pages、内网静态服务器），然后在 DSH **Plugins → Discover** 里添加该索引 URL，即可搜索并一键安装。

```bash
node scripts/gen-market-index.mjs      # 按当前 package.json 重新生成 market/index.json
```

## 配置

设置页 **Settings → Rattle**，或直接改 `cordis.patch.yml` 里 `dsh-rattle` 行的 `config`：

| 字段 | 默认 | 含义 |
|---|---|---|
| `repoRoot` | `''` | Rattle 仓库根（同时含 `rattle/` 与 `antt/`）。留空则从会话工作目录向上自动查找。 |
| `bazelPath` | `bazel` | bazel 可执行文件；可写绝对路径。 |
| `anttPath` | `''` | antt 可执行文件。留空则依次尝试 `antt/target/release/antt` 与 PATH 中的 `antt`。 |
| `rattlePath` | `''` | rattle 可执行文件。留空则用 `rattle/build/rattle`。 |
| `defaultTimeoutMs` | `120000` | 工具默认超时。 |
| `maxTimeoutMs` | `1800000` | 工具允许的最大超时。 |
| `allowUnproved` | `false` | 已弃用。旧配置仍可读取，Bazel 构建忽略此项。 |
| `language` | `auto` | 界面语言：`auto` / `zh` / `en`。 |

所有字段都是 volatile：改完立即生效，无需重启 DSH。

## 工具 `rattle`

| 动作 | 等价命令 | 说明 |
|---|---|---|
| `status` | — | 探测 bazel / antt / rattle 是否就绪，返回路径与提示。 |
| `dev` | `bazel run <target> [-- --only PREFIX]` | 证明 / dev 循环；`only` 只跑名字以该前缀开头的函数。 |
| `build` | `bazel build <target>` | 按目标定义构建。跳过证明时请选择设置了 `proved = False` 的目标。`--unproved` 仅适用于独立的 `rattle build` 命令。 |
| `test` | `bazel test <target>` | 运行测试。 |
| `antt-check` | `antt check <file>` | 检查一个 `.antt` 文件。 |

参数：`action`（必填）、`target`、`only`、`workdir`、`timeout_ms`、`extra_args`。

典型用法（对应 `skills/rattle` 里的证明循环）：

```
rattle(action="dev", target="//tests/programs/cat:cat.dev")
rattle(action="dev", target="//tests/programs/cat:cat.dev", only="write_all")
rattle(action="antt-check", target="src/Foo.antt")
```

## 技能

- `rattle` — 写 Rattle 代码、契约与证明；含 `references/{errors,large,lemmas}.md`。
- `antt` — 写 AnTT 定义与证明；含语法、策略与错误对照表。
- `anti-rattle` — 在声称改完之前先跑破坏检测；随包来自 vendor 的上游 `anti-rattle/skills/anti-rattle/`。

三个技能都注册为 `bundled` 来源，随包分发，无需联网。

## Anti-Rattle（vendor）

`anti-rattle/` 是上游仓库 [`nanogenomic/anti-rattle`](https://github.com/nanogenomic/anti-rattle) 的完整拷贝，自带 `LICENSE`、`NOTICE`、测试、benchmark 与插图，未做任何修改。重新 vendor 就是 `rm -rf anti-rattle && git clone https://github.com/nanogenomic/anti-rattle anti-rattle && rm -rf anti-rattle/.git`。

它是纯 Python、零依赖，不需要安装任何东西：

```bash
export PATH="$PWD/dsh-plugin/bin:$PATH"   # 或任何你放包装脚本的目录
anti-rattle scan-file path/to/model.py    # AR-01..AR-06 静态检测
anti-rattle scan-diff old.py new.py       # 拦住偷偷去 kernel 化 / 放宽容差
anti-rattle lint-skill path/to/SKILL.md   # 拒绝「削弱」型的 agent 指令
anti-rattle audit-rattle <repo-root> --json-out receipt.json
anti-rattle mutate-spec target.py --func f --cmd "pytest -q"
```

`bin/anti-rattle` 把 vendor 目录加进 `sys.path` 后调用 `anti_rattle.cli.main`，所以上游的命令原样可用，也不会动系统的 `site-packages`。Windows 没有 bash，改用 `python -m pip install -e dsh-plugin/anti-rattle`。

**许可证**：vendor 的这份是 `NAO-COPYLEFT-1.3`（Ligandal, Inc.），不是本包的 MITNC-1.0。它自带的 `LICENSE` 与 `NOTICE` 原样保留，其排除条款与相同方式共享条款只作用于那个目录。再分发前请先读 [anti-rattle/LICENSE](./anti-rattle/LICENSE)。

## 目录结构

```
dsh-plugin/
├── index.js            # Host：技能注册、rattle 工具、Remote 方法、Config
├── client.js           # Client：语言包、Remote 挂载、设置页（含工具链状态卡）
├── lib/
│   ├── core.js         # 纯逻辑：frontmatter、路径、命令执行、配置校验
│   └── tool.js         # 工具定义与命令规划
├── bin/anti-rattle      # 不 pip install 直接跑 vendor 的 Anti-Rattle CLI
├── anti-rattle/         # vendor 的 nanogenomic/anti-rattle（NAO-COPYLEFT-1.3，未修改）
├── locale/             # en.json / zh.json（含 meta.title/description/detail）
├── docs/               # DETAIL.md / DETAIL.zh.md / preview.svg
├── skills/             # rattle/ 与 antt/ 技能（随包分发）
├── market/index.json   # DSH 插件市场索引样例
├── scripts/            # 离线打包、镜像设置、市场索引与图标生成
└── test/               # 50 个测试，不依赖 DSH 运行时
```

## 开发与测试

```bash
npm test          # 50 个测试：核心逻辑、命令规划、Client 契约、清单与显示资源
node --check index.js && node --check client.js
```

测试不启动浏览器、不连接 DSH，只检查纯逻辑与静态契约；安装后的渲染效果需在网页里确认。

## 发布

必须在 `dsh-plugin/` 目录下发布（`package.json` 在这里，不在仓库根）：

```bash
cd dsh-plugin

# 1) 发布前检查：登录状态、版本冲突、包内容
npm run publish:check              # 默认检查 npmjs
bash scripts/publish-check.sh gh   # 检查 GitHub Packages

# 2) 发布
npm run publish:npm                # npmjs
npm run publish:gh                 # GitHub Packages
```

`prepublishOnly` 会在发布前自动跑一遍 `npm test`。

### 两个 registry 的区别

`~/.npmrc` 里通常有一行 `@xiaohuangbo:registry=https://npm.pkg.github.com/`。**它优先级高于 `--registry`**，所以只写 `--registry=https://registry.npmjs.org` 仍会发到 GitHub Packages。`publish:npm` 因此显式覆盖了作用域：

```bash
npm publish --@xiaohuangbo:registry=https://registry.npmjs.org \
            --registry=https://registry.npmjs.org --access public
```

验证到底发到了哪里，直接问 registry 本身，不要用 `npm view`（它也会被作用域配置带偏）：

```bash
curl -s -o /dev/null -w '%{http_code}\n' https://registry.npmjs.org/@xiaohuangbo%2fdsh-rattle
```

### 常见坑

- **在仓库根运行** `npm publish` 会报 `ENOENT ... /rattle_for_deepseek_harness/package.json`——`cd dsh-plugin` 再发。
- **npmjs 要求一次性验证码（EOTP）**：报错 `EOTP`，浏览器完成认证，或加 `--otp <验证码>`。GitHub Packages 不需要。
- **`npm whoami` 返回 401**：token 失效，先 `npm login --registry=https://registry.npmjs.org`。
- **版本已存在**：npm 不允许覆盖，先改 `package.json` 的 `version`，再 `node scripts/gen-market-index.mjs` 同步市场索引。

## 兼容性

- DeepSeek Harness `^0.3.0-rc.2`
- Linux / macOS（Rattle 工具链本身只支持 x86-64 Linux）
- 需要 `bazel`（Bazelisk）与可选的 `antt`、`build/rattle`

## 许可证

MIT + NO CLAUDE License（MITNC-1.0）——与仓库根同一套许可证：[LICENSE](../LICENSE)。Rattle 与 AnTT 源自 Anthropic；署名义务见 [NOTICE](../NOTICE) 与各子项目声明文件。

vendor 的 `anti-rattle/` 目录是 **NAO-COPYLEFT-1.3**（Copyright © 2026 Ligandal, Inc.，`@nanogenomic`），自带的 [LICENSE](./anti-rattle/LICENSE) 与 [NOTICE](./anti-rattle/NOTICE) 原样保留。图标 `icon.png` 由仓库所有者提供的 Rattle logo 生成（见 `scripts/gen-icon.py`）。
