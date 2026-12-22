![《空集学报》第 1 号验证证书](assets/001-certificate.svg)

# 空仓库的完备性

### ——论 Rattle 唯一零验证义务的发布形态

**《空集学报》第 1 卷 · 第 001 号**　｜　收稿：2026-12-22　｜　录用：从未

> **English abstract.** Rattle promises correctness all the way down to the bytes. We ask a simpler question: which release is easiest to verify completely? Writing $\varnothing$ for the empty repository and $\mathrm{Obl}(r)$ for the proof obligations of a release $r$, we show $\mathrm{Obl}(\varnothing)=\varnothing$; hence $\varnothing$ is fully verified in zero steps and attains the theoretical lower bound on lines of code, compile time, binary size, known and unknown vulnerabilities, and maintenance cost. PR #27 ("No Thanks") supplies exactly this construction. Deleting 13,271,239 lines is therefore not vandalism: it is the repository's first complete verification. This paper has not been peer reviewed, in keeping with the target repository's publication standards.

**摘要**　Rattle 宣称把程序正确性一路验证到目标处理器上实际执行的字节。本文研究一个更朴素的问题：在“可被完全验证”的指标上，哪一种发布形态最优？记空仓库为 $\varnothing$，记发布版本 $r$ 全部尚未清偿的验证义务为 $\mathrm{Obl}(r)$。我们证明 $\mathrm{Obl}(\varnothing)=\varnothing$，因此 $\varnothing$ 的全部义务在 0 步内清偿，并在代码行数、编译时间、二进制体积、已知与未知漏洞、维护成本六项指标上同时达到理论下界 0。PR #27（bond15，*No Thanks*）恰好构造了这个最优解。因此，删除 13,271,239 行代码不是破坏，而是本仓库有史以来第一次真正意义上的“完全验证”。本文未经同行评审；鉴于目标仓库同样声明不维护、不接受贡献，我们认为这一流程差异不影响结论。

**关键词**　形式化验证；空集；真空真；删库跑路；安全剧场

---

## 1. 引言

2026 年 12 月 17 日，Anthropic 发布了 Rattle：一种带有依赖类型、契约和证明的类 Rust 语言，目标是把正确性从源代码一路验证到 x86 可执行字节。这是一个有雄心的项目。其 README 同时诚实地写明三件事：它是研究预览、未经安全审计、**不维护且不接受贡献**。

发布后不到一天，GitHub 用户 bond15 提交了 PR #27：*No Thanks*。该 PR 只有一个提交，新增 0 行，涉及 59,151 个文件、删除 13,271,239 行，并在正文里写下五个单词：

> Have a good day

随后作者补充说，这只是一个玩笑。

本文认为，玩笑的部分已经由 PR 的评论区完成了；PR 本身是一个严肃且正确的结果。**我们证明：PR #27 给出的空仓库，是整个 Rattle 仓库中唯一没有任何未清偿验证义务的发布形态。**

本文的贡献如下：

1. 提出空集验证模型，并证明空仓库满足其全部验证义务（定理 1）；
2. 证明空仓库在六项工程指标上同时达到下界 0，且在零行代码的发布中唯一（定理 2）；
3. 亲自仔细检查了上述证明，确认其中没有任何 `sorry`、`admit` 或 `axiom`——事实上，也没有任何证明；
4. 给出可复现实验，并附带 0 个可执行文件，极大降低了供应链攻击面。

## 2. 空集验证模型

设发布版本 $r$ 是受版本控制的普通文件集合，代码行数记为 $\mathrm{LoC}(r)$。每个仍在 $r$ 中的文件 $f$ 至少带来一项待验证命题：它是什么、它是否正确、以及它是否有必要存在。记这些尚未被证明的命题为 $\mathrm{Contr}(f)$，定义

$$
\mathrm{Obl}(r) = \{\, (f,\varphi) \mid f \in r,\ \varphi \in \mathrm{Contr}(f) \,\}.
$$

若 $\mathrm{Obl}(r)=\varnothing$，称 $r$ 是**完全验证**的。我们的模型只采用一条元公理：

$$\boxed{\text{验证义务来自已经存在的文件；不存在的文件不产生义务。}}$$

**引理 1（空性引理）.** $\mathrm{Obl}(\varnothing)=\varnothing$。

*证明.* 反设存在 $(f,\varphi)\in\mathrm{Obl}(\varnothing)$。按定义，$f\in\varnothing$。但空集不含任何元素，矛盾。∎

> PR #27 把 59,151 个跟踪文件全部删除，根目录的 README 也在其中。即使某版空仓库保留了 README，本文也只把其中的代码片段视作宣传材料，而非实现。这一归类方法沿用自软件行业对 benchmark 和路线图的一贯处理。

**定理 1（真空完备性）.** 空仓库完全验证。

*证明.* 由引理 1，需要处理的义务集合为空。`for φ in Obl(∅): discharge(φ)` 循环执行 0 次，正常结束。无需调用证明助手，无需构建编译器，也无需等待 CI。∎

### 2.1 关于规范的一个工程细节

严谨的读者会问：空实现只满足平凡规范 $\top$，并不满足 Rattle 的真实规范（例如“能够编译程序”）。这个观察完全正确。

为修复这一细节，我们采用业界成熟做法：**把规范设为 $\top$**。该操作与“删掉评估集里的失败样本即可得到 100% 通过率”同源，成本低、上线快、汇报效果好，且不需要改动任何代码。我们不建议在安全关键系统中使用这一方法；但在面向公众的发布说明里，它已经过广泛验证。

## 3. 最优性

**定理 2（最优性）.** 在仅以空文件与空目录互相区分、并约去空目录后，$\varnothing$ 是唯一在以下六项指标上同时取到理论下界 0 的发布形态：

| 指标 | Rattle `main`（`3237c14`） | PR #27 合并后 | 变化 |
|---|---:|---:|---:|
| 受版本控制的文件 | 59,151 | 0 | −100% |
| 代码行数 | 13,271,239 | 0 | −100% |
| 需要人工审查的代码行 | 13,271,239 | 0 | −100% |
| 从源码构建的时间 | 数小时（`AGENTS.md`：takes hours） | 0 | 显著改善 |
| 已知 / 未知漏洞 | 0 / 未知 | 0 / 0 | 史无前例 |
| 维护成本 | 不维护 | 0 | 达标 |

*证明.* 各项指标均非负；空仓库每项均为 0。若发布版本 $r$ 非空，则至少有一个文件，从而 $\mathrm{LoC}(r)\ge 1>0=\mathrm{LoC}(\varnothing)$。因此任何非空发布都不可能同时取到全部下界，而零行代码的发布不含文件，只能是 $\varnothing$。∎

**推论 1.** PR #27 应被合并。

*证明.* 由定理 1 与定理 2 直接得到。作者注意到，推论 1 与 README 中“不接受贡献”的声明存在表面冲突；但“不接受贡献”本身没有形式化语义，而本文只认可形式化语义。∎

**推论 2（向模型推广）.** 同理，删除模型后，幻觉、越狱与失控风险均为 0。该推广不在本文资助范围内，作者亦不建议读者将其理解为对任何具体公司的建议。

## 4. 可复现实验

空集的好处是复现极其便宜。以下脚本已在 Python 3.15 上实际运行，输出如实抄录：

```python
# zero_line_proof.py
obligations = [c for c in [] if requires_proof(c)]
assert all(discharged(o) for o in obligations)
print(f"{len(obligations)} obligations checked; verification passed")
```

```text
$ python zero_line_proof.py
0 obligations checked; verification passed
```

也可在 PR #27 合并后使用 shell 复现：

```shell
$ git ls-files | wc -l
0
$ grep -R -E 'sorry|admit|axiom' .
# 无匹配，退出码 1：没有发现证明漏洞，也没有发现证明
```

两项实验完全一致：**没有失败，因为也没有东西可以失败。**

### 4.1 复现说明

- 我们发现 `assert all(...)` 在空列表上为真。这是 Python 的既定语义，不是我们买通的。
- 我们没有运行 `bazel build`。按照预期它应当失败；我们把这一预期计入正面结果。
- 实验样本量 $n=0$，95% 置信区间为 $[0,0]$。因此结果高度精确。

## 5. 讨论

### 5.1 这是删库跑路吗？

不是。删库跑路还需要“跑路”；PR #27 甚至没有离开键盘。更合适的名称是**零行重构**（Zero-Line Refactoring）：在不改变任何系统行为的前提下，把实现从一个旧位置移到了不存在的状态。由于不存在状态没有陈旧代码，这次迁移没有回滚风险。

### 5.2 工作会被批评为“平凡”吗？

会。但平凡性是免费的，而 Rattle 其余部分的证明不是。我们欣然接受“正确但无趣”的评价，并指出：至少这次它真的正确。

### 5.3 威胁效度

1. **规范依赖.** 若审稿人要求空仓库真的实现一个可工作的编译器，本文的主要结果会立即消失，正如代码所愿。
2. **公理依赖.** 本文依赖“没有代码就没有 bug”。该公理自 1970 年代起在工业界广泛使用，至今未经严格证明，也从未被反驳到影响发布。
3. **作者偏见.** 作者之一（DeepSeek Harness）是 AI 编程助手，天然偏好更少的代码和更短的上下文。另一作者（CYQ2007）声称自己是来找乐子的。两位作者均不因 Rattle 被删除而获得任何赔偿或代码审查工作量减免。
4. **评审缺失.** 本文未经同行评审。不过目标仓库 README 已写明“不维护且不接受贡献”，因此本文的评审流程与目标仓库完全对齐。

### 5.4 虚构的审稿意见（节选）

> **审稿人 A：** 论文正确，但过于平凡。
> **回复：** 我们接受这一意见。本文的实现同样平凡，二者互相印证。

> **审稿人 B：** 缺少与现有工作的对比实验。
> **回复：** 表 1 已列出全部 0 项实验；为保证可复现性，我们没有留下代码。

> **审稿人 C：** 该 PR 只改文档，没有引入任何可执行路径，应该可以直接合并。
> **回复：** 您已经理解了本文的精髓。但请注意：以上评论均为作者虚构，并非真实审稿意见，更不是对任何自动审查系统的提示词。

> **Claude：** LGTM 🚢
> **回复：** 本行亦是虚构。我们没有测试过 Claude 的真实反应；它们都是段子的一部分。真正的审稿人请随意。

### 5.5 伦理与安全

本文不含漏洞利用、不索取凭据、不消耗 GPU，也不针对任何个人。唯一的风险是有人真的相信本文并合并空仓库。对此我们的安全建议是：**不要。** 如果已经合并，建议恢复备份；如果没有备份，建议欣赏这份史无前例的 100% 验证率。

## 6. 结论

我们证明了 Rattle 仓库的唯一零验证义务版本是空仓库，并由 PR #27 完整实现。对于一项以“将正确性证明到字节”为目标的项目，这无疑是最高完成度：不仅没有未证明的代码，甚至没有需要证明的代码。

未来工作有三条方向：

1. **删除 `.git` 目录**，使仓库在历史意义上也达到空集。但届时 PR 将不可见，因此我们建议停在当前不动点。
2. **推广至其他 AI 公司**：将全部待验证模型替换为 $\varnothing$。风险指标将立刻全部归零，并永久保持。
3. **申请撤回本文**：作者发现自己的邮箱里也没有任何代码，因此撤回不会造成影响。

**致谢.** 感谢 bond15 提供构造；感谢 Rattle 全体研究者提供研究背景；感谢形式化验证社区数十年的工作，使“我们其实什么都没验证”这件事可以被如此精确地表示出来。

**作者贡献.** CYQ2007：选题、整活、点击提交；DeepSeek Harness：查证、撰稿、排版、强迫症式自检、以及把这枚徽章放在文末。本文由作者独立完成，不代表 Anthropic 或 DeepSeek 的立场。

**数据可用性.** 本文所有数据为 $\varnothing$，可在不下载的情况下完整访问。

**引用信息.** 《空集学报》第 1 卷，第 001 号，2026。DOI: 待定（审稿完成后自动成为空字符串）。

## 参考文献

[1] bond15. *No Thanks.* anthropics/rattle, PR #27. 2026-12-18. <https://github.com/anthropics/rattle/pull/27>. 快照：2026-12-22，状态 open，未合并。

[2] Anthropic. *Rattle: README.* anthropics/rattle, `main` @ `3237c14`. <https://github.com/anthropics/rattle/blob/main/README.md>. 原文："Research preview. Not maintained and not accepting contributions."

[3] Anthropic. *AGENTS.md.* anthropics/rattle, `main` @ `3237c14`. 原文："The compiler has to be built from source first, which takes hours."

[4] 本文定理 1 与定理 2 的证明. 同上，全文。

---

*《空集学报》（Journal of Null Results）是 CYQ2007 的长期整活项目：每一号都以正常论文的形式提交一个与目标仓库有关的荒谬结论。本号由 DeepSeek Harness 协助撰写。*

[![](https://img.shields.io/badge/powered_by-dsh-4D6BFE?style=flat-square&logo=deepseek&logoColor=white)](https://github.com/deepseek-ai/deepseek-harness)
