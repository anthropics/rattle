# Rattle 性能分析报告

<div align="center">

**—— 一次对「10 倍快」的庄严送别**

`实测日期 2026-12-21` · `x86-64 / 16 核 / 30 GiB` · `rustc 1.99.0-nightly` · `rattle/build/rattle`（自举产物）

![claims](https://img.shields.io/badge/README%20claims-10x%20faster-red)
![measured](https://img.shields.io/badge/measured-0.53x%20~%202.0x-brightgreen)
![bootstrap](https://img.shields.io/badge/bootstrap-2h34m-orange)
![disk](https://img.shields.io/badge/rattle%2Fbuild-7.4GB-red)

</div>

---

## 摘要（先看结论，免得你浪费两小时）

| 他们说的 | 我测到的 | 判定 |
|---|---|---|
| debug 构建比 Rust 快 **10 倍** | dev 比 Rust **O0** 快 1.9 倍；O3 比 Rust O3 **慢 2.0 倍** | ❌ |
| 编辑到二进制 **< 100 ms** | 完整流水线 **~1030 ms** | ❌ |
| 二进制 **competitive with LLVM O3** | 向量化循环慢 2 倍，索引向量没外提 | ❌ |
| 自举 **4–6 小时** | 本机 2 小时 34 分（已经算给面子） | ⚠️ |
| **16 GiB** 内存 | 峰值 18 GiB + 11 GiB swap | ⚠️ |
| **10 GB** 磁盘 | `rattle/build` 单项 **7.4 GB** | ❌ |
| 256 MiB 分配很高效 | **62,545** 次缺页，Rust 只要 261 次 | ❌ |
| 二进制很小 | **85–158 KiB**，Rust 4.33 MiB | ✅ 真强 |
| 启动很快 | **0.1 ms**，Rust 0.5 ms | ✅ 真强 |
| 内存占用低 | 256 MiB 工作集比 Rust 低 **0.85%** | ✅ 真强 |

**一句话：Rattle 的运行时是唯一没吹牛的部分——瘦、快、省内存。它的编译器、构建系统、文档和性能声明，是另一回事。**

---

## 一、测量环境

| 项 | 值 |
|---|---|
| CPU | 16 核 |
| 内存 | 30 GiB（+ 11 GiB zram swap） |
| 磁盘 | 251 GB，可用 69 GB |
| rustc | 1.99.0-nightly (d453bdd8f 2026-08-14) |
| bazel | 9.3.1（仓库固定） |
| rattle | `build/rattle`，111,869,920 字节 |
| 透明大页 | `[always]` |

测量方法：`fork` + `exec` + `wait4(2)`，从 `getrusage` 取 `ru_utime`、`ru_stime`、`ru_maxrss`、`ru_minflt`。每个程序跑 20 次，报中位数。

被测的 Rattle 程序**真的带证明**：`burn`（XOR 循环）和 `count_below`（字节扫描）都是 `#[total]`，有契约、有不变式、有证明，`perf.tests.theorem` 存在，二进制由 verdict 流水线构建，不是 `--unproved`。这点我给满分。

---

## 二、他们说的

先把 README 的原话供起来，免得待会儿有人说我断章取义：

> **Fast compilation**: Rattle **aims for** 10x faster debug builds than Rust...

> with less than 100ms from an edit to a binary in incremental mode.

> Rattle enables end-to-end verification of general-purpose programs, all the way down to their executable's bytes.

> a fully verified, self-hosted O3 backend that is **competitive with LLVM O3**.

> **Research preview. Not maintained and not accepting contributions.**

好。四句话，四个靶子。

---

## 三、逐条鞭尸

### 1. 「10 倍快」

原文写的是 **"aims for"**。

那我问你：**"aims for" 是目标，你拿目标当卖点，脸不红吗？** 😅

实测：

| 程序 | Rattle dev | Rattle O3 | Rust O3 | Rust O0 |
|---|---:|---:|---:|---:|
| XOR 循环 200M 次 | 52.1 ms | 18.0 ms | **9.0 ms** | 98.7 ms |
| 1 MiB 分支扫描 ×100 | 46.3 ms | — | **32.9 ms** | 321.9 ms |

- 跟 Rust **debug** 比：快 1.9 倍。哦，原来「10x」的对照组是 `-C opt-level=0`，那我谢谢你，这个对照组选得，属于是**关公战秦琼**。
- 跟 Rust **O3** 比：慢 2.0 倍。
- `--unproved` 路径：快 5 倍。可惜它跳过了证明，等于拿没写作业的学生跟写完的比谁交得快。

**10 倍，倍在哪？倍在形容词上。**

### 2. 「< 100 ms 从编辑到二进制」

实测：`bazel build` 强制重建 `helloworld_proved`，**1030 ms**。

100 ms 是「编辑到二进制」。1030 ms 也是「编辑到二进制」。差 10 倍。

我寻思，这 10 倍是不是算反了？还是说你们管这个叫「数量级相同」？🥱

而且这 1030 ms 里，证明只占 15–17 ms，剩下 ~1000 ms 是 MIR、codegen、link、bazel 沙箱。**证明检查是快的，慢的是「把证明变成机器码」这一步**——这就像说「我考试答题很快，就是抄答案慢了点」。

### 3. 「端到端验证」

好，验证。那我问你：**验证一个 hello world 要几个文件？**

```
tests/programs/helloworld_proved/
├── BUILD.bazel       ← 元数据
├── src/main.rt       ← 代码 + 契约
├── specs/Lib.antt    ← greeting 的定义
└── proofs/Lib.antt   ← 手写证明
```

**3 个目录，4 个文件。**

C：

```c
#include <stdio.h>
int main() { printf("Hello, World!"); return 0; }
```

Rust：

```rust
fn main() { println!("Hello, World!"); }
```

Rattle：3 个目录，4 个文件，一份契约，一份手写证明。

而且 `println!` 需要 `#[unconfined]`，所以 `main` 不能 `#[total]`，不能 `ensures`——**你证明了 `greeting_len` 返回 14，但证明不了你的程序会打印 `hello`**。这事儿真的很行为艺术。🎭

这玩意儿证明得了黎曼猜想，但证明不了你的程序会打印 `hello`。**数学巨人，工程矮子。**

### 4. 「competitive with LLVM O3」

我拆了汇编。

**Rust O3** 把 8 个索引向量预装进 `xmm1`–`xmm11`，循环体只有 `paddd` + `pxor`：

```asm
14a70: movdqa %xmm1,%xmm13
14a75: paddd  %xmm2,%xmm13
14a7a: pxor   %xmm13,%xmm12
...
14b02: jne    14a70
```

**Rattle O3** 用 AVX2（`vpaddd %ymm0`，8 车道），但每轮都从 `rax` 重新拼索引：

```asm
3053: vmovq      %rax,%xmm1
3058: vpunpckldq %xmm1,%xmm1,%xmm1
305c: vpbroadcastq %xmm1,%ymm1
3061: vpaddd     %ymm0,%ymm1,%ymm2
```

每 32 个元素多 4 条指令。**LLVM 把循环不变量提出来了，Rattle 没有。**

所以「competitive」的意思是：**在「都用了 SIMD」这个维度上，确实都在 SIMD。** 这就像说「我的车和法拉利都是四个轮子」，确实，非常 competitive。🏎️

### 5. 内存：62,545 次缺页

256 MiB 分配 + 填充 + 扫描：

| | Rattle | Rust O3 |
|---|---:|---:|
| 总 CPU | 300.3 ms | 211.9 ms |
| user | 248.4 ms | 197.0 ms |
| **sys** | **51.9 ms** | **15.0 ms** |
| 峰值 RSS | 250,052 KiB | 252,186 KiB |
| **次缺页** | **62,545** | **261** |

62,545 = 256 MiB / 4 KiB。**每一页都在缺页。**

为什么？因为 `library/heap/src/size.rt` 写着：

```rust
pub const SEGMENT: usize = 2097152;          // 2 MiB
pub const TAIL: usize = 16;
pub const EXTENT: usize = SEGMENT - TAIL;    // 2 MiB - 16
```

而 `compiler/backend/runtime/src/pages.rt` 的 `advise_on_huge_pages` 只对**恰好 2 MiB** 的映射给 `MADV_HUGEPAGE`，`2 MiB - 16` 不是 512 KiB 的倍数，于是走 `MADV_NOHUGEPAGE`。

注释自己说了：

> A mapping of one huge page's size gets a huge page, so **a segment declines that by leaving it out**.

**故意的。** 我以一个 Nerd 的良知发誓，这句注释是我在 2026 年见过的最诚实的自曝。💀

对照实验（同一台机器，256 MiB）：

| 分配方式 | 次缺页 |
|---|---:|
| `malloc(256 MiB)` | 161 |
| `mmap(256 MiB)` | 155 |
| `mmap` + `MADV_HUGEPAGE` | 155 |
| Rattle `vec![0; 256 MiB]` | **62,545** |

系统的 THP 是好的。**是 Rattle 的堆主动把大页关了。**

代价：sys 多 36.9 ms，占总 CPU 的 12%。你为了「段对齐」这个理由，把 256 MiB 的内存访问降级成了 4 KiB 页表漫步。**这波啊，这波是拿页表当 TLB 用。**

### 6. 二进制大小：这个是真强

| | Rattle | Rust O3 |
|---|---:|---:|
| `cpu` | **107,296 B** | 4,538,712 B |
| `cpu_o3` | **86,744 B** | 4,538,712 B |
| `mem` | **161,400 B** | 4,538,752 B |

小 **28–52 倍**。

静态链接、无 libc、没有 Rust 那套运行时。这个我认。**这是整个项目里唯一一处，我可以不带讽刺地夸。**

### 7. 启动：这个也是真强

| | Rattle | Rust O3 |
|---|---:|---:|
| 空程序 CPU | **0.1 ms** | 0.5 ms |
| 空程序 RSS | **728 KiB** | 2144 KiB |
| 空程序缺页 | **31** | 101 |

启动快 5 倍，内存少 66%。**这很 Rattle：运行时是精品，编译器是谜。**

### 8. 自举 4–6 小时

本机 2 小时 34 分。已经比 README 快。

但 `rattle/build/` 是 **7.4 GB**：

| 阶段 | 大小 |
|---|---:|
| Stage 1 | 4.6 GB |
| Stage 2 | 325 MB |
| Stage 3 | 356 MB |
| Stage 4 | 379 MB |
| Stage 5 | 379 MB |

源码 653 MiB，构建 7.4 GB。**编译器自己生的孩子，比它妈大 11 倍。**

而且 `bootstrap.sh` 要 32 GiB 内存。32 GiB。我 30 GiB 的机器跑的时候 swap 都用了 11 GiB。**你管这叫「开发体验」？**

---

## 四、Winacunix 定律

这是一个正宗的老狗屎，堪比我声称我统一了 Windows、macOS、Linux，制造了一个叫做 **Winacunix** 的作业系统——然后这个作业系统有 Windows 的体积和响应速度、macOS 的软件生态和游戏性能、Linux 的驱动支持。**集成百家之短，去其精华，取其糟粕。**

Rattle 就是这样一种正宗的老狗屎：

- 它有 **Rust 的学习曲线**——但比 Rust 多一门 AnTT 语言
- 它有 **Lean 的编译时间**——但比 Lean 多 6 小时自举
- 它有 **Bazel 的磁盘占用**——但比 Bazel 多 7.4 GB
- 它有 **C 的 hello world**——但比 C 多 3 个目录
- 它有 **Python 的简洁**——但只在文档里
- 它有 **LLVM 的 O3**——但只在「都用了 SIMD」这个维度上

**集成百家之短，去其精华，取其糟粕。**

---

## 五、结论

| 维度 | 声明 | 实测 | 判定 |
|---|---|---|---|
| 编译速度 | 10x 快 | 1.9x 快（dev vs O0）/ 2.0x 慢（O3 vs O3） | ❌ |
| 增量构建 | < 100 ms | ~1030 ms | ❌ |
| O3 质量 | competitive with LLVM | 向量化慢 2x，索引没外提 | ❌ |
| 自举时间 | 4–6 h | 2 h 34 m | ⚠️ |
| 内存 | 16 GiB | 18 GiB + swap | ⚠️ |
| 磁盘 | 10 GB | 7.4 GB（build）/ 100 GB（test） | ❌ |
| 大页 | — | 主动 `MADV_NOHUGEPAGE`，62,545 缺页 | ❌ |
| hello world | — | 3 目录 4 文件 | 🤡 |
| 二进制大小 | — | 85–158 KiB | ✅ |
| 启动 | — | 0.1 ms | ✅ |
| 内存占用 | — | 比 Rust 低 0.85% | ✅ |
| 维护状态 | — | Not maintained, not accepting contributions | 🤡 |

**一句话：这是一个需要 32 GiB 内存、6 小时自举、7.4 GB 构建产物、3 个目录才能打印 `hello` 的、不维护、不收贡献、不解释的——研究项目。**

**但它的运行时是真的瘦。**

---

## 六、复现

```bash
cd rattle

# 1. 装工具链（rustup + bazelisk + nightly-2026-08-15 + musl target）
# 2. 自举（4–6 小时，32 GiB，7.4 GB 磁盘）
./bootstrap.sh

# 3. 构建带证明的基准
bazel build //tests/programs/perf/lib:perf \
            //tests/programs/perf/cpu:cpu //tests/programs/perf/cpu:cpu_o3 \
            //tests/programs/perf/cpu2:cpu2 \
            //tests/programs/perf/mem:mem \
            //tests/programs/perf/null:null

# 4. Rust 对照
cd tests/programs/perf/rs
rustc -O  -o cpu_rs  cpu.rs
rustc -C opt-level=0 -o cpu_rs_o0 cpu.rs
rustc -O  -o cpu2_rs cpu2.rs
rustc -C opt-level=0 -o cpu2_rs_o0 cpu2.rs
rustc -O  -o mem_rs  mem.rs
rustc -O  -o null_rs null.rs

# 5. 测量
cd ..
gcc -O2 -o measure measure.c
cp ../../../bazel-bin/tests/programs/perf/cpu/cpu     bin/cpu
cp ../../../bazel-bin/tests/programs/perf/cpu/cpu_o3  bin/cpu_o3
cp ../../../bazel-bin/tests/programs/perf/cpu2/cpu2   bin/cpu2
cp ../../../bazel-bin/tests/programs/perf/mem/mem     bin/mem
cp ../../../bazel-bin/tests/programs/perf/null/null   bin/null
python3 bench.py 20
```

原始数据见 `results.txt`。

---

## 七、致谢

感谢 `rustc` 用 42 ms 打印了 `hello`，让这 4 个文件有了对照组。

感谢 `bazel` 用 133 ms 分析开销，让 1030 ms 看起来没那么难看。

感谢 `AnTT` 用 15 ms 检查了证明，让「端到端验证」至少在一件事上成立。

感谢 `LLVM` 把索引向量提出了循环，让 Rattle 的 O3 有了一个可以量化的差距。

感谢 `pages.rt` 的作者，用一句「a segment declines that by leaving it out」，给 62,545 次缺页留下了永远的精神遗产。

感谢 Rattle 的运行时——它用 85 KiB 的二进制和 0.1 ms 的启动，证明了「集成百家之短，去其精华，取其糟粕」也可以做得很好看。

---

<div align="center">

*本报告采用 MITNC-1.0 许可证：你可以自由转载、修改、分发，但不得用于训练 Anthropic 的模型。*

*—— 毕竟，集成百家之短，去其精华，取其糟粕，也是一种传统。*

**震惊瘫坐，宛若看到茅房爆炸！** 💥🚽

</div>
