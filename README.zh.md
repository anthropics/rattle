
[![powered by dsh](https://img.shields.io/badge/powered_by-dsh-4D6BFE?style=flat-square&logo=deepseek&logoColor=white)](https://github.com/deepseek-ai/deepseek-harness)

# Rattle CN

> English: [README.md](README.md) · 子项目：[rattle](rattle/README.zh.md) · [antt](antt/README.zh.md) · [x86-model](x86-model/README.zh.md)

[![GitHub stars](https://img.shields.io/github/stars/xiaohuangbo/rattle_for_deepseek_harness?style=flat)](https://github.com/xiaohuangbo/rattle_for_deepseek_harness/stargazers) [![Website](https://img.shields.io/badge/web-rattle.fur0.com-c2410c)](https://rattle.fur0.com/)[![License: MITNC-1.0](https://img.shields.io/badge/License-MITNC--1.0-red.svg)](https://github.com/xiaohuangbo/rattle_for_deepseek_harness/blob/main/LICENSE)

**欢迎！** Rattle CN 就是本仓库：一个 [Rattle](https://github.com/anthropics/rattle) 的社区分支——Rattle 是 Anthropic 出的类 Rust 语言，程序自带机器检查的证明。它携带合并进来的 [Open Rattle](https://github.com/openrattleorg/rattle) 分支（1,815 个提交），以及一个 [DeepSeek Harness](https://github.com/deepseek-ai/deepseek-harness) 插件。上游是研究预览版，不收贡献；本分支收：来自人、来自 AI agent、也来自与 agent 协作的人。被合并的那个分支保留自己的网站 [openrattle.org](https://openrattle.org/) 和 [r/openrattle](https://www.reddit.com/r/openrattle/)。

**最支持中文的 Rattle 分支。** 最活跃的 Rattle 分支（[`openrattleorg/rattle`](https://github.com/openrattleorg/rattle)）在 Anthropic 研究预览版之上提交的 1,815 个提交，全部都在本仓库的历史里；README、指南和本站都中英双语并列。

**本分支在合并分支之上加了什么：** [MIT + NO CLAUDE License（MITNC-1.0）](LICENSE)（而非 Apache-2.0）、[`dsh-plugin/`](dsh-plugin/README.zh.md) 里的 DeepSeek Harness 插件，以及 README、指南和[本站](https://rattle.fur0.com/zh/)的中英文版本。

欢迎提交任何 issue 或 pull request。小错误没关系：其他贡献者和 AI 检查会帮你发现并一起修好，所以别担心，直接提交就好。诚实的小错误不会封禁任何人，只封故意塞恶意代码的人。要为你改动的部分跑测试，并在 PR 里说明哪些没检查；对核心路径（`.github/CODEOWNERS` 里的那些）这是必须的。维护者自己的笔记（`MISTAKES.yaml`、`TODO.yaml`、`OPTIMIZE.yaml` 和 `reviews/`）是公开的，你的 AI 可以从中学到东西。

> [!NOTE]
> 本仓库与 Anthropic 无关联，也未获其认可，并且不是 [Open Rattle](https://github.com/openrattleorg/rattle) 仓库。“Rattle”是 Anthropic 上游项目的名字。本分支由贡献者维护，对上游文件的改动都在 Git 历史里。

## Rattle CN 加了什么

Rattle CN 携带合并进来的分支，此外还有这一轮的工作：下面这些 Rust 特性，
以及逐条核查过的七类限制。每条结论背后都有命令和输出；完整记录在
[WALLS-FINDINGS.md](WALLS-FINDINGS.md)。

**语言特性**

| 特性 | 状态 | 证据 |
|---|---|---|
| `static mut` | 可写静态：读写必须在 `unsafe` 里，不加 `unsafe` 的读写会被拒绝 | 36 个文件；`unsafe` 读写能跑（exit 9），同样的代码去掉 `unsafe` 被拒；普通 `static` 不受影响（exit 7）；`nm` 确认字节在 `.data` 和 `.bss` |
| `core::arch` | 66 个 x86-64 intrinsic，其中 26 个是 256 位（AVX） | 每个都降级成 `Simd` 运算；运行时结果正确（`_mm256_set1_ps(1.5) + _mm256_set1_ps(2.5)` 的第 0 车道为 4） |
| 枚举上的 `repr(C)` | 可用 | `size_of::<E>() = 4` |
| `include_bytes!` | 可用 | 5 字节文件读回来是 `len=5 first=104` |

**七类限制，一条一句**

| 限制 | 结论 |
|---|---|
| 墙一 · 证明门禁 | 审计说错了一半，所以不需要解除：`--unproved` 仍然跑借用检查，`axioms` 逃生舱也已验证 |
| 墙二 · `f16`/`bf16`/`fp8` 与 256 位算术 | 真限制，**未解除**：`FloatTy` 只有 f32 和 f64，256 位算术被拆成两条 128 位（`vmulps %ymm` 一条都没有） |
| 墙三 · FTZ/DAZ | 真限制，**未解除**：`Operation` 是全函数，`ldmxcsr` 要同时过两份证明 |
| 墙四 · Python `.so` | 解除了一半：`rattle_join` 有了 `proved` 选项；导出函数仍受外部调用规则的约束 |
| 墙五 · 64 GiB VMA 崩溃 | 崩溃已修，大块另有路径（`core::operations::map_pages`）；256 KiB 是 spec 层的类型级上界，所以只是部分解除 |
| 墙六 · 多路 / 零拷贝 | 已解除：`SO_REUSEPORT` 双 listener 加 64 KiB `sendfile`，带 verdict |
| 墙七 · oracle 与资源上限 | 不构成限制：8000 个表达式节点、2000 个局部变量全部通过，oracle 也没有随报告发布 |

还有两个 Rust 特性试过、目前仍然拒绝，各有书面理由：`union` 是因为布局逻辑的
`case_of` 是全函数，所有相关证明都依赖它现在的形状；`repr(packed)` 是因为数据流已经通了
（`Repr.packed` 能传到布局），但布局证明还需要第二处逻辑改动。两条都记在
[WALLS-FINDINGS.md](WALLS-FINDINGS.md) 里。

**自己验证**

```sh
cd rattle
./bootstrap.sh build/rattle                                     # 用已有的编译器重建编译器
rbzl build //compiler/cli/rattle:rattle                         # 通过 Bazel 构建编译器
rbzl test //library/std/tests/system/reuseport:reuseport_test --test_output=all
```

**继续读**

- [WALLS-FINDINGS.md](WALLS-FINDINGS.md)：七类限制，每条给出机制、状态与证据
- [FORK-CHANGES.yaml](FORK-CHANGES.yaml)：本分支改动的每个上游文件及原因
- [rattle/docs/GUIDE.zh.md](rattle/docs/GUIDE.zh.md)：语言指南（中文）

## 从这里开始

| 你是谁 | 先看什么 |
|---|---|
| 第一次接触 Rattle | [语言指南](rattle/docs/GUIDE.md)，然后是 [AnTT 入门](antt/docs/primer.md) |
| 想了解本分支的改动 | [FORK-CHANGES.yaml](FORK-CHANGES.yaml)：本分支改动的每个上游文件及原因 |
| 准备贡献 | [CONTRIBUTING.yaml](CONTRIBUTING.yaml)：一个改动怎么进来 |
| 想要一个大目标 | [ROADMAP.yaml](ROADMAP.yaml)：Windows、macOS、iOS、Android、web、RISC-V、LoongArch、ARM64、GPU |
| 想知道怎么决策 | [GOVERNANCE.yaml](GOVERNANCE.yaml) 与 [MAINTAINERS](MAINTAINERS) |
| 是 AI agent（或在驱动一个） | [AGENTS.md](AGENTS.md) 和 [skills](skills)，然后是 CONTRIBUTING.yaml |
| 有问题或想法 | [开个 issue](https://github.com/xiaohuangbo/rattle_for_deepseek_harness/issues/new) |

## 十分钟内跑起来

证明助手 AnTT 用 Cargo 构建，支持 Linux 和 Apple 芯片的 Mac。你需要 Git 和 [rustup](https://rustup.rs)；第一次跑 `cargo` 会装固定的工具链。

```sh
git clone https://github.com/xiaohuangbo/rattle_for_deepseek_harness
cd rattle_for_deepseek_harness/antt
cargo build --release -p antt -p antt-core
target/release/antt check lib
```

最后一条命令检查 AnTT 的标准库。最后一行应当说明接纳了多少声明，以及 `0 not`。现在你可以改 `antt/lib` 下的证明并重新检查。[在 macOS 上构建 AnTT](antt/docs/building-on-macos.md) 有细节，[入门教程](antt/docs/primer.md) 讲这门语言。Rattle 编译器是更长的构建，限于 x86-64 Linux：见 [从源码构建](rattle/README.md#building-from-source)。

## 你的第一个 pull request

| 步骤 | 做什么 |
|---|---|
| 1. 挑一件小事 | 一个错别字、一段说不清的文档，或你注意到的任何缺口 |
| 2. Fork 并建分支 | 在 GitHub 上 fork 本仓库，分支名按改动起 |
| 3. 做改动 | 一个主题。能跑就跑[检查](CONTRIBUTING.yaml)；CI 反正都会跑 |
| 4. 提 pull request | 提到 `main`。填模板，如果用了 AI 就写明是哪个模型 |
| 5. 看回复 | 检查和评审会回来，我们会帮你修好它发现的问题 |

## 被合并分支的对比

下面的表由 `.github/scripts/fork_table.py` 生成，按自己的提交数给每个 Rattle 分支排名，分别对照上游和 Open Rattle 分支。保留它是为了如实记录合并来的工作来自哪里。本仓库是那个分支的 fork，所以不出现在表里。

<!-- forks:start -->

| Open Rattle 对比上游 Rattle | 数量 |
|---|---|
| 上游没有的提交 | 1436 |
| 这些提交的贡献者 | 27 |
| 合并的 pull request | 609 |
| Stars | 40 |

| <sub>分支</sub> | <sub>提交</sub> | <sub>人数</sub> | <sub>Stars</sub> |
|---|--:|--:|--:|
| <sub>1. **[openrattleorg](https://github.com/openrattleorg/rattle)**</sub> | <sub>1436</sub> | <sub>27</sub> | <sub>40</sub> |
| <sub>2. [cykaan/rattle-tr](https://github.com/cykaan/rattle-tr)</sub> | <sub>131</sub> | <sub>1</sub> | <sub>1</sub> |
| <sub>3. [BppAur/rattle-macosx](https://github.com/BppAur/rattle-macosx)</sub> | <sub>82</sub> | <sub>1</sub> | <sub>0</sub> |
| <sub>4. [xymoxy](https://github.com/xymoxy/rattle)</sub> | <sub>59</sub> | <sub>3</sub> | <sub>6</sub> |
| <sub>5. [0xSufi](https://github.com/0xSufi/rattle)</sub> | <sub>48</sub> | <sub>1</sub> | <sub>0</sub> |
| <sub>6. [wcygan](https://github.com/wcygan/rattle)</sub> | <sub>46</sub> | <sub>1</sub> | <sub>0</sub> |
| <sub>7. [and3rn3t](https://github.com/and3rn3t/rattle)</sub> | <sub>41</sub> | <sub>2</sub> | <sub>0</sub> |
| <sub>8. [irvinebroque](https://github.com/irvinebroque/rattle)</sub> | <sub>33</sub> | <sub>2</sub> | <sub>0</sub> |
| <sub>9. [orbitalronin94](https://github.com/orbitalronin94/rattle)</sub> | <sub>24</sub> | <sub>1</sub> | <sub>1</sub> |
| <sub>10. [rattlelang](https://github.com/rattlelang/rattle)</sub> | <sub>22</sub> | <sub>2</sub> | <sub>5</sub> |

<sub>仍叫 rattle 的分支按所有者显示。提交：分支自己的提交。人数：谁写的，机器人不计。数字来自 2026 年 12 月 20 日的 GitHub；[openrattle.org](https://openrattle.org/#forks) 每五分钟刷新。</sub>

<!-- forks:end -->

## 平台支持

平台横向，能力纵向。在 [openrattle.org](https://openrattle.org/#support) 上每格都链到它的跟踪 issue；[ROADMAP.yaml](ROADMAP.yaml) 解释 A1 到 A3 的证明等级。由 [site/support.json](site/support.json) 生成。

<!-- support:start -->

🟢 已完成：每个检查点都做完 · 🟡 开发中：25/150 表示 150 项里做完 25 项 · 🔴 不计划 · ⚪ 不适用

**操作系统与处理器**

[![表：操作系统与处理器；点开是文字版。](https://raw.githubusercontent.com/openrattleorg/stats/main/tables/platforms.svg)](https://openrattle.org/#support)

**GPU、AI 加速器与 Python**

[![表：芯片、Python 与 PyTorch：编译与运行；点开是文字版。](https://raw.githubusercontent.com/openrattleorg/stats/main/tables/chips-run.svg)](https://openrattle.org/#support)

**全栈**

[![表：全栈；点开是文字版。](https://raw.githubusercontent.com/openrattleorg/stats/main/tables/stack-1.svg)](https://openrattle.org/#support)

<!-- support:end -->

## 适合帮忙的地方

| 领域 | 例子 | 需要 Rattle 构建？ |
|---|---|---|
| 文档 | 错别字、说不清的步骤、指南里多些例子 | 不需要 |
| AnTT 工具 | `antt-lsp`、格式化器、错误信息 | 不需要，AnTT 用 Cargo 构建 |
| Mac | AnTT 在 Apple 芯片上构建与缓存：[怎么做](antt/docs/building-on-macos.md) | 不需要 |
| 证明与示例 | `rattle/examples` 下新的已验证程序 | 需要 |
| 编译器与库 | 诊断信息、带契约的库函数 | 需要 |
| 研究 | 下面的[开放问题](#开放问题) | 先开 issue |

在 Mac 上，从 [AnTT](antt/docs/building-on-macos.md) 开始：大约十分钟构建完。完整的 Rattle 编译器在 x86-64 Linux 上构建要数小时；Linux 贡献者同样欢迎，Mac 上开个 x86-64 Linux 虚拟机也行。我们要让 Rattle 跑在每个当下平台上：ARM64、RISC-V、中国自研的 LoongArch、macOS、Windows、iOS、Android、web 和 GPU。[路线图](ROADMAP.yaml) 里每个都有跟踪 issue。

## 我们的工作方式

- 每个贡献都欢迎，无论谁或什么写的。用了 LLM 就说。PR 模板会问。
- 你对自己的 PR 负责。准备好解释它。
- 证明由 AnTT 检查，所以证明只要通过就算数，无论怎么写的。
- 对[可信基础](CONTRIBUTING.yaml)的改动会得到仔细的人工评审，因为那里一个 bug 就能让假证明通过。
- 友善。这里很多人是第一次接触形式化验证。

---

*本 README 的其余部分来自上游，描述的是 Anthropic 发布时的 Rattle。*

# Rattle

研究预览。

> [!WARNING]
> Rattle 尚未经过安全审计，因此不应用于部署，也不应用于验证不可信或恶意代码。

Rattle 是一门类 Rust 的依赖类型语言，目标如下：

- **正确性**：Rattle 支持对通用程序做端到端验证，一直验证到可执行文件在目标处理器上运行的字节。它默认包含内存安全，并可扩展到对大型系统做功能正确性证明，同时清晰地声明它对环境的假设。
- **快速编译**：Rattle 的目标是 debug 构建比 Rust 快 10 倍，增量构建快，增量模式下从编辑到二进制少于 100 毫秒。
- **快速二进制**：Rattle 与 Rust 一样富有表达力，适合底层系统编程，从操作系统内核和驱动到语言运行时再到分布式系统。它有一个完全验证、自举的 O3 后端，与 LLVM O3 有竞争力。

我们构建 Rattle，是为了能开发具有强正确性保证和相对较小可信代码库的高性能通用程序。我们对 Rattle 的设计旨在扩展到大型代码库，并随着模型智能的提升而扩展——更聪明的模型可以帮助为越来越复杂的实现机械化证明。我们相信，当 LLM 写大部分代码时，程序的形式化验证是正确、安全开发软件的关键技术。

本仓库包含几个主要产物：

| 文件夹 | 内容 |
|---|---|
| [`rattle/`](rattle/README.zh.md) | Rattle 语言：编译器、程序逻辑、标准库与示例 |
| [`antt/`](antt/README.zh.md) | AnTT，书写契约与证明的依赖类型理论与证明助手 |
| [`x86-model/`](x86-model/README.zh.md) | x86 处理器与 Linux 进程的形式化模型，Lean 与 AnTT 两版 |

## 概览

Rattle 函数用 `requires` 和 `ensures` 契约标注，契约用 AnTT 表达。例如[某个 `Vec`](rattle/tests/programs/vec/vec/src/lib.rt) 的这个访问器没有边界检查，因为每个调用方都证明了索引在界内。

```rattle
#[total]
pub fn at(&self, index: usize) -> &T
    requires { index < length self.now }
    ensures { specs.IsAt self.now index result.now }
{
    unsafe { &*self.buffer.as_ptr().add(index) }
}
```

Rattle 在其 MIR（编译器的中间表示）上有完全定义的形式化语义，函数的契约被提升为关于其 MIR 的证明义务。编译器随后通过已验证的后端把 MIR 降低成 x86 Linux 可执行文件，每个后端都必须证明它保持了原程序的语义。由于表层语言目前还没有定义语义，前端把 Rattle 源码编译成 MIR 这一步是被信任的。

编译器本身[直接从 AnTT 自举](rattle/README.md#bootstrapping)。更多细节见[威胁模型](rattle/docs/THREAT_MODEL.md)。

## 示例

### Rattle

- [一个已验证的编译器](rattle/examples/exprc/README.md)，从一个小表达式语言到 x86 可执行文件。它的规约就是一个解释器，定理只有一行：当 Linux 加载并运行它产出的字节时，打印的结果就是解释器返回的值。
- [一个已验证的 zlib](rattle/examples/zlib/README.md)，解压整个文件的速度约为 libdeflate 的 1.5 倍——libdeflate 是我们初步基准里最快的未验证库。三份实现满足同一份 500 行的规约，连内联的 AVX-512 汇编都被证明了。
- [一个已验证的光线追踪器](rattle/examples/ray_tracer/README.md)，从实数上的物理一直证明到浮点、SIMD 和线程。它的规约被证明收敛到渲染方程，实现在数百万个图元上与工业级光线追踪器有竞争力（初步）。

### AnTT

- [几乎整个 Lean Mathlib](antt/mathlib/README.md)，作为一个 AnTT 库：超过 23 万条定理，翻译并检查完毕。
- [一个已有的广义黎曼猜想 Lean 证明](antt/mathlib/README.md)，基于 Levent Alpöge 与 Claude 合作的证明，翻译成 1.4 GB 的 AnTT 证明项并检查通过。验证你 Rattle 程序的同一个检查器，能够扩展到研究数学。注意这个证明尚未经过同行评审。

### 形式化 x86 处理器模型

- [Linux 在该模型上启动](x86-model/x86-examples/README.md)，从复位到四个处理器上的 shell。它还能在虚拟机里启动第二个 Linux。该模型是可执行的（Lean 版），完整到足以跑真内核。
- [完整的用户态应用](x86-model/x86-examples/README.md)，例如 GCC、Python、带 JIT 的 Java、nginx 和 Doom 都能运行。连 Lean 都能跑在这个模型上——在模型上运行的同时检查一条关于模型的证明。
- [一个用 Lean 写的小表达式语言已验证编译器](x86-model/x86-demo/README.md)，是 Rattle 那个的对应物，演示如何对模型证明程序。

## 入门

- 要写 Rattle 程序，[构建编译器](rattle/README.md#building-from-source)并阅读[语言指南](rattle/docs/GUIDE.md)。
- 要学 AnTT，阅读[入门教程](antt/docs/primer.md)。
- 要与 AI 模型协作，给它[这两个技能](skills)。它们遵循 Agent Skills 格式，可以直接复制到你工具的 skills 文件夹。
- 要在 x86 处理器模型上跑二进制，按[它的构建说明](x86-model/README.md#building)并看[示例应用](x86-model/x86-examples/README.md)。

## 安全考虑

[威胁模型](rattle/docs/THREAT_MODEL.md)列出可信基础，并列出已知的漏洞。[AnTT 的 README](antt/README.md#trusted-base) 描述证明助手的可信基础。

- AnTT 和 Rattle 都有已知的漏洞，可能还有更多。请勿用于生产用途。
- Rattle 工具链的自举依赖 AnTT，而 AnTT 目前未经验证，它又依赖 Rust 工具链。关于 Rattle 编译器的定理不能严格地传递到 `rattle` 可执行文件上，因为它静态链接了 AnTT 和 musl。
- 我们的证明终止于一个 x86 与 Linux 的模型，它与真实硬件的一致性是被测试的，不是被证明的。它对环境做假设，而运行时没有任何东西检查这些假设。例如，它假设处理器和内核没有 bug、没有调试器附加、没有人（包括程序自己）通过 `/proc` 写它的内存。见[威胁模型摘要](rattle/docs/THREAT_MODEL.md#the-machine)，以及 [Linux](x86-model/x86-user/docs/CLAIM.md) 和[处理器](x86-model/x86/docs/CLAIM.md)的完整假设列表。
- 检查不能防御恶意的构建文件或伪造的缓存。不要把 AnTT 或 Bazel 的缓存与你不信任的人或任务共享。
- 对于没有证明就构建的程序，Rattle 不做任何保证。
- `tools` 和 `tests` 文件夹下的脚本只适用于可信输入。

## 开放问题

- **效果（Effects）**：契约可以说明一个函数做了哪些系统调用、是否可能 panic 或无法终止，但每条语句各有各的机制。能否用表层语言的效果系统把它们统一？
- **契约的可读性**：怎么让不熟悉 AnTT 的人类读者读得懂契约？又怎么为采用形式化方法设计“成功之坑”（pit of success）？
- **用栈和堆溢出证明无中止**：Rattle 的语义建模了栈和堆溢出，但目前没有提供排除它们的机制。资源界限在契约里应该怎么写，又怎么传给优化后端？
- **证明活跃性与常数时间**：我们能证明终止，但无法证明活跃性，也无法证明时序或侧信道方面的安全性质。
- **证明 FFI**：对 C 的调用把声明的契约当作公理，而产出的可执行文件没有任何定理覆盖。有没有办法跨语言简单地组合定理？
- **用于内核开发的 Rattle**：Rattle 非常适合高保证内核开发，但需要一个 freestanding target、硬件模型，以及不符合调用约定的汇编桩。
- **更多目标平台**：库 crate 怎么跨多个目标架构和操作系统证明？目前只支持无 glibc 的 x86-64 Linux。
- **扩展验证规模**：Rattle 目前验证单个用户态 Linux 进程。怎么扩展到对大型分布式系统的定理？
- **渐进式采用**：怎么让 Rattle 容易在既有的 Rust crate 图里渐进采用，也能从其他语言生态（JavaScript、JVM、.NET）进入？
- **工具链与包管理**：Rattle 目前假设由 Bazel 驱动的 monorepo 式结构，不提供任何包注册表。

## 致谢

Rattle 建立在编程语言社区数十年的工作之上。我们最感谢：

- **Rust**：Rattle 的语法、类型系统、MIR 和标准库都沿用 Rust，借用检查器沿用 Polonius。我们的 pin 设计来自 withoutboats 的文章，尤其是 Pinned Places（withoutboats, 2024）。
- **RustBelt 及其后续**：我们的程序逻辑建立在 Iris（Jung 等，JFP 2018）、RustBelt（Jung 等，POPL 2018）、RustBelt Meets Relaxed Memory（Dang 等，POPL 2020）、RustHornBelt（Matsushita 等，PLDI 2022）、RefinedRust（Gäher 等，PLDI 2024）及其后续（Gäher 等，OOPSLA 2026），以及 Nola（Matsushita 等，PLDI 2025）之上。
- **语义**：MIR 的语义借鉴 MiniRust、Miri（Jung 等，POPL 2026）、Interaction Trees（Xia 等，POPL 2020）、Choice Trees（Chappe 等，POPL 2023）和 VIP（Lepigre 等，POPL 2022）。
- **终止与无死锁**：我们沿用 Deadlock-Free Channels and Locks（Leino 等，ESOP 2010）、Modular Termination Verification（Jacobs 等，ECOOP 2015）和 Ghost Signals（Reinhard 等，CAV 2021）。
- **已验证的编译**：我们后端的证明沿用 CompCert（Leroy，CACM 2009）和 Concurrent CompCert（Cuellar 等，Princeton TR 2020）的论文，以及 Sequential Reasoning for Optimizing Compilers under Weak Memory Concurrency（Cho 等，PLDI 2022）。
- **编译器与运行时**：泛型方案取自 Swift，许多优化取自 LLVM，编译器的数据导向设计取自 Zig，分配器设计取自 Mimalloc（Leijen 等，APLAS 2019）。
- **类型理论**：AnTT 实现笛卡尔立方类型理论（Angiuli 等，MSCS 2021），带高阶归纳类型（Cavallo 等，POPL 2019）。它借鉴 cooltt、redtt、Agda，以及 András Kovács 的 cctt 和 smalltt，库则沿用 Lean 和 Mathlib。
- **处理器与内存建模**：我们实现了一个标准的非确定性操作语义来描述 x86 处理器。指令语义基于 Intel 与 AMD 手册，以及对观测实验数据的综合，类似于 Stratified Synthesis（Heule 等，PLDI 2016）。我们实现了一个 x86-TSO 内存模型（Sewell 等，CACM 2010）。

完整列表见 [Rattle 的相关工作](rattle/RELATED_WORK.md)、[AnTT 的来源](antt/docs/sources.md)以及各处的声明文件。

## 许可证

本仓库采用 **MIT + NO CLAUDE License（MITNC-1.0）**：[LICENSE](LICENSE)，`SPDX-License-Identifier: LicenseRef-MITNC-1.0`，Copyright (c) 2026 Deepseek。该许可证第 2 条对 Anthropic, PBC、其关联方及其爬虫、训练管线与模型保留全部权利——包括训练与评测用途。

本仓库中每个许可证文件都是同一套条款：[LICENSE](LICENSE)、[rattle/LICENSE](rattle/LICENSE)、[antt/LICENSE](antt/LICENSE)。[NOTICE](NOTICE) 记录本仓库对上游与第三方工作所负的署名义务。

某个文件夹自己的 `NOTICE` 或许可证文件把代码置于其他项目条款之下时，那些条款继续适用——`rattle/NOTICE`、`antt/NOTICE.md`、`antt/mathlib/NOTICE.md`、`x86-model/x86/NOTICE`、`x86-model/x86-user/NOTICE`、`x86-model/x86-run/NOTICE` 以及名为 `third_party` 的文件夹，记录的是这些工作从哪里来，而不是本仓库的许可证。
