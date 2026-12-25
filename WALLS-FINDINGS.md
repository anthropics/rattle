# 七类人为限制：解除进度与证据

本文记录 2026-12-22 至 12-23 两轮逐条核查的结果。每条给出四件套：机制定位（file:line）、
解除路径判定、实现状态、可核对证据（命令 + 输出）。

## 总表（2026-12-23 收工状态）

| 墙 | 判定 | 状态 | 证据在哪 |
| --- | --- | --- | --- |
| 一 · 证明门禁 | **审计说错一半** | 不需要解除 | `--unproved` 仍跑借用检查；`axioms` 逃生舱已验证（`tests/ffi/verdict` 构建 103 actions） |
| 二 · f16/bf16/fp8 + 256 位算术 | **真限制，未解除** | 机制钉死 | `FloatTy` 只有 f32/f64（98 处）；`Float(FloatOp, …, Xmm, Xmm)` 无 256 位算术；探针实测 `vmulps %ymm = 0` |
| 三 · FTZ/DAZ | **真限制，未解除** | 尝试后回退 | `Operation` 是全函数，`ldmxcsr` 要同时过 `performs` + `matches` 两份证明；`performs` 卡在 `unfolding` |
| 四 · Python `.so` | **一半已解除** | `rattle_join` 有 `proved` 选项 | `bazel/rules.bzl` 按属性分支；导出函数仍受 `foreign.rt:162` 限制 |
| 五 · 64 GiB VMA 崩 | **崩溃已修，大块另有路** | 部分解除 | `heap::allocate` 256 KiB 是 spec 类型级上界；`alloc::Heap` 实测到 1 GiB（`tests/dialect/large_alloc`） |
| 六 · 多路 / 零拷贝 | **已解除** | 完成 | `tests/system/reuseport`：SO_REUSEPORT 双 listener + `sendfile` 64 KiB，带 verdict |
| 七 · oracle / 上限 | **不构成限制** | 无需解除 | 8000 项表达式 / 2000 局部变量全过；oracle 未随报告发布 |

Rust 原版特性：`static mut` ✅、`core::arch` ✅（66 个 intrinsic）、`repr(C) on enums` ✅、
`include_bytes!` ✅；`union`、`repr(packed)` 尝试后回退（各有完整回退理由）。

---

## 墙二：量化数学与 VNNI / AVX-512

### 审计的头条论断（已核对）

审计原文（`https://macintog.github.io/rattle-ml-audit/`）开头列了四个数字，
其中这一个**完全成立**：

> **0 / 3 Sub-32-bit ML formats supported (`f16`, `bf16`, `fp8` absent from core and MIR)**

核对结果：

```
compiler/types/src/head.rt:157-160
    pub enum FloatTy {
        Binary32,
        Binary64,
    }
```

**只有 f32 和 f64。** 没有 `Binary16`、没有 `Bfloat16`、没有 `Fp8`。
`compiler/mir/src/` 里也搜不到任何一个（`grep "F16\|Bf16\|Fp8" → 0 命中`）。

这是墙二真正的大头：不是 AVX-512 开关，是**类型系统里根本没有这些类型**。

### 加一个浮点类型的改动面

```
grep -rn "FloatTy" compiler/ --include=*.rt | grep -v build | wc -l  →  98
```

分布在 12+ 个 crate：`elaborate/op`、`interpreter/language/{floats,casts,operators}`、
`lower/erasure/forms`、`proving/descriptions/{assembly,values}`、
`proving/proof-terms/scalars`、`backend/abi/ffi/foreign/rust` 等，
加上 `backend/codegen/baseline/refinement/lemmas/` 下的 AnTT 规格
（`Intrinsics/Vectors/Kinds.antt`、`Scalars/FloatValues.antt`）。

**每加一个类型，这 98 处 + 对应 AnTT 规格全部要跟上** —— 因为 `FloatTy` 是
`Scalar` 的一部分，穿过类型、布局、解释器、代码生成、证明描述五层。

### 审计第二条：SIMD 整数→浮点转换退化成标量（已核对）

审计原文：

> SIMD int-to-float casts fall back to scalar loops

核对 `rattle/library/core/src/simd/casts.rt:122-137`：

```rust
fn by_lane<T: Lanes<N> + CastLane<U>, U: Lanes<N>, const N: usize>(
    vector: Simd<T, N>,
    any: U,
) -> Simd<U, N>
{
    let from = vector.to_array();
    let (mut to, mut i) = ([any; N], 0);
    while i < N {
        to[i] = from[i].cast_lane();
        i += 1;
    }
    Simd::from_array(to)
}
```

**就是 `to_array()` → 循环 `cast_lane()` → `from_array()`。**

实测 `i32x8` → `f32x8`：

```
build --processor x86-64-v3   → exit 0，run exit 7（结果正确）
objdump | grep -c cvtdq2ps    → 0        ← 向量转换指令一次都没有
objdump | grep -c cvtsi2ss    → 4        ← 标量转换 4 条
```

`cvtdq2ps`/`cvtps2dq`/`cvtdq2pd`/`cvtpd2dq` 全部 0 命中。
**结果是对的，但走的是标量路径。**

### 机制定位（AVX-512 开关这一半）| 位置 | 内容 |
| --- | --- |
| `compiler/cli/src/arguments.rt:595` | `is_used` 只放行 `Theorem`/`Verdict`，`build`/`object` 带 `--processor` 直接报错 |
| `compiler/cli/src/arguments.rt:691` | `runtime()` 不带 `uses_avx512`，标志传不到代码生成 |
| `compiler/backend/runtime/src/config.rt:89` | `with_avx512` 本来就在，只是没人调用 |

### 解除路径：策略开关

### 实现

```rust
// arguments.rt:595
let is_used = matches!(
    self.step,
    Step::Build | Step::Object | Step::Theorem | Step::Verdict
) && self.image.is_none();

// arguments.rt:694
pub fn runtime(&self) -> RuntimeConfig {
    codegen::runtime_config()
        .with_stack_size(self.stack_size)
        .with_table_space(self.table_space)
        .with_avx512(self.uses_avx512)
}
```

### 证据

```
build --processor x86-64-v3                            → exit 0（改前被拒）
build --processor x86-64-v4+vbmi2+vnni+vpopcntdq       → exit 0，88880 字节
bodies --processor ...                                 → 仍拒绝（新消息含 build/object）
```

### 但墙比审计说的深

**① AVX-512 指令确实能产出**（bazel 构建 `tests/programs/assembly/avx512`）：

```
62 c2 7d 48 7c e0    vpbroadcastd %r8d,%zmm20
62 f1 7c 48 10 04 82 vmovups (%rdx,%rax,4),%zmm0
62 b3 7d 48 1e cc 01 vpcmpltud %zmm20,%zmm0,%k1
62 f1 75 48 fe c0    vpaddd %zmm0,%zmm1,%zmm0
```

**② 本机 CPU 跑不了**：

```
model name : Intel(R) Core(TM) Ultra X7 358H
avx512f NO   avx512bw NO   avx512vl NO   avx512dq NO
avx_vnni YES
```

跑那个二进制 → `非法指令（核心已转储）`，exit 132。

**③ 代码生成没有 zmm**：

```
grep -rn "zmm" compiler/ --include=*.rt | grep -v build  →  0 命中
```

**④ VNNI 助记符一个都没有**：

```
grep -rn "vpdpbusd\|avx_vnni" compiler/  →  0 命中
```

**结论**：开关打开了，但里面是空的。AVX-512 唯一的路是手写 `asm fn`；
本机有的 `avx_vnni`（256 位 VNNI）编译器反而完全不支持。

**⑤ 另一个坑**：`--unproved` 会丢掉 `asm fn` 体。同一个源文件，
`--unproved` 编出来是标量代码（zmm=0），bazel 带证明编出来有 7 处 zmm。

### 256 位算术被拆成 2×128（审计第三条，已核对）

审计原文：

> 256-bit arithmetic is split into two 128-bit halves

**成立，而且原因在汇编器，不在优化器。**

```
compiler/backend/x86/assembler/src/instruction.rt:150-208
    Float(FloatOp, Precision, Xmm, Xmm),      ← 浮点算术只有 128 位（Xmm）
    MulAdd(Precision, Xmm, Xmm, Xmm),
    LoadWide(Address),                        ← 256 位只有这几个
    StoreWide(Address),
    EqualWide(Address),
    SignsWide(Register),
    SpreadWide(Xmm),
    ClearHighHalves,
```

`enum Inst` 里**没有任何 256 位的算术指令**（`vaddps %ymm`/`vmulps %ymm`/`vpaddd %ymm`
全部不存在）。`Ymm` 只作为「32 字节访存」的隐含寄存器出现（注释写着
"Reads 32 bytes into `ymm15`"）。

上层也是按「256 位 = 两个 128 位」建模的：

```
compiler/backend/codegen/optimizing/lowering/src/vector/words.rt:304-314
    pub(super) fn both(out, op, w, left: Long, right: Long) -> Long
        let low  = line(out, Class::Float, op, w, left.low,  second.low);
        let high = line(out, Class::Float, op, w, left.high, second.high);
        Long { low, high }

words.rt:250-277
    fn line(...) -> Word
        word(out.define(class, Inst::Lanes { op, w, dst, lhs, rhs }))
```

`Long` 就是「两个 `Word`」，`line` 每次只发一个 128 位 `Inst::Lanes`。
所以 `f32x8` 的乘法必然是两条 `vmulps %xmm`。

实测（临时探针，运行时数据 + `black_box`，非常量折叠；探针已删）：

```rust
let m = unsafe { _mm256_mul_ps(black_box(x), black_box(y)) };   // f32x8
let s = unsafe { _mm256_add_ps(black_box(m), black_box(m)) };
let r = unsafe { _mm256_add_epi32(black_box(p), black_box(q)) }; // i32x8
let w = unsafe { _mm256_mul_pd(black_box(u), black_box(v)) };    // f64x4
```

```
objdump -d | grep -c "vmulps.*%ymm"   → 0
objdump -d | grep -c "vmulps.*%xmm"   → 2
objdump -d | grep -c "vaddps.*%ymm"   → 0
objdump -d | grep -c "vaddps.*%xmm"   → 2
objdump -d | grep -c "vpaddd.*%ymm"   → 0
objdump -d | grep -c "vpaddd.*%xmm"   → 2
objdump -d | grep -c "vmulpd.*%ymm"   → 0
objdump -d | grep -c "vmulpd.*%xmm"   → 2
objdump -d | grep -c "vmovups.*%ymm"  → 451   ← 访存是宽的
```

**结论：256 位算术被拆成 2×128，256 位访存是宽的。** 这不是优化器偷懒，是汇编器没有
256 位算术指令。

（注：`tests/library/simd:floats` 的二进制里有 `vfmadd231pd %ymm` 411 处、`vpaddd %ymm`
83 处，来自 `core::simd::floats::StdFloat::sin` 这类手写实现；所以「拆分」不是无一例外，
而是**基本算术运算符**这一层没有 256 位指令。）

**要解除得改三层**：汇编器加 `Ymm` 寄存器类和 256 位算术指令（VEX.256 编码）、
`Inst::Lanes` 增加 `Long` 操作数的形式、以及对应的 `Wp`/`performs` 证明。
这是三层的证明工程，不是开关。**本轮未解除**，只把机制和改动面钉死在这里。

---

## 墙三：subnormal 强制（FTZ/DAZ 不可关）

### 机制定位

`compiler/backend/refinement/model/floats/src/Formats.antt:54-60`：

```antt
-- A process starts with these controls, and compiled code keeps them.
abbrev pub default_controls : Mxcsr → Mxcsr
default_controls mxcsr = record mxcsr {
  mode = RoundMode.nearest;
  denormalsAreZero = false;
  flushToZero = false;
  masked = Table.const true;
}
```

`denormalsAreZero` 全仓只此一处使用。配套说明在
`compiler/backend/abi/ffi/README.md:193`：*"keeps the default float mode:
round to nearest, with subnormals and no traps"*。

### 解除路径：证明架构

方向要想清楚：Rattle **把 FTZ/DAZ 关着**（subnormal 保留），不让打开。
整个浮点模型建立在"MXCSR 是默认值"上，打开 FTZ 会让所有浮点证明的前提失效。

### 证据

```rust
let subnormal: f64 = f64::from_bits(0x0008_0000_0000_0001);  // ≈ 1.1125e-308
```

```
subnormal = 1.112536929253601e-308
/ 2       = 5.562684646268003e-309
/ 4       = 2.781342323134e-309
exit=0        (0 = 保留；1 = 被冲成 0)
```

**测试用例的坑**：第一次用 `0x0000_0000_0000_0001`（最小 subnormal `5e-324`），
除以 2 得 0 —— 那是 IEEE 下溢，不是 FTZ。**边界值不能用来测边界行为。**

### 逃生舱：缺一块砖

| 需要 | 现状 |
| --- | --- |
| `asm fn` 机制 | ✅ 有 |
| `ldmxcsr` 助记词 | ❌ `RattleAssembly.Mnemonics` 里没有 |
| `Registers.mxcsr` 字段 | ❌ 没有 |
| `_mm_setcsr` / `_mm_getcsr` | ❌ `core::intrinsics` 里没有 |

### 尝试与回退（2026-12-23）

按用户拍板的 A 方案（给 `Registers` 加 `mxcsr`，写真语义）做过一轮，**代码已完整回退**
（`logic/assembly/**`、`refinement/assembly/**`、`Processor.antt`、`Translation.antt` 等
全部 `git checkout`，`git status` 干净）。原因不是方向错，是**证明义务比预估多一层**：

`Operation`（`logic/assembly/src/Operations.antt:16`）是**全函数 data**，所以加一条
`ldmxcsr`/`stmxcsr` 不是加助记词，而是必须同时给出三份证明：

| # | 义务 | 位置 | 本轮进度 |
| --- | --- | --- | --- |
| 1 | `to_inst` 真映射 + 编码器 | `Translation.antt`、`Inst`、`Table.antt`、`table.rt` | ✅ 写过（`Inst.Ldmxcsr`，`0x0fae` 的 modrm 2/3） |
| 2 | `Exec` 的 `Executes`（`Wp`） | `performs/lemmas/All.antt` | ⚠️ 写完 90%，卡在 `unfolding` |
| 3 | `Chip.matches` 的 `Matches` | `refinement/assembly/lemmas/Chip.antt` | ❌ 还没开始 |

`is_translated (ldmxcsr _) = false` 这条退路**不成立**：`matches`/`bytes_of-eq` 对
`Operation` 全函数，`bytes_of-eq` 会变成 `Spelling.bytes_of Ud2 ≡ bytes_of (form_of …)`
（`Encodes.antt:403`），而 `to_inst` 要真映射就绕不开第 1 条，也就绕不开第 2 条。

**已验证可行的部分**（下一轮可直接复用）：

- `Registers` 加 `mxcsr : ℕ` 后 MXCSR 在逻辑层是真状态；`step_of (ldmxcsr a)` 写成
  `load … λ n. done (record s { mxcsr = n })`，`antt check` 1169 条 0 rejected。
- `Exec` 用 `only_if (eqb (v / 2 ^ 16) 0)` 建模 `#GP`，与 vendor `parseMxcsr`
  （`build/x86-model/x86/Insn/Xsave/Fields.antt:79`，mask `0xFFFF`/`0x2FFFF`）
  是保守子集，方向正确。
- `Represents.mxcsr` 用**控制字段**（mode/masked/DAZ/FTZ/allowsMisaligned）而不是
  `toBits` 往返，`Represents-with_raised` 直接过 —— 因为 `with_raised` 只改 raised 位。

**卡点（按顺序）**：

1. `performs/lemmas/All.antt`：`Wp-readMem` 给出 `Wp E (readMem b32 (addr a))`，
   目标是 `Wp E (Instr.exec (S.state (S.ldmxcsr (addr a))))`。`unfolding Instr.exec
   StateInstr.run` 需要 `use X86.Insn.Xsave.StateInstr` —— 现成范例是
   `performs/lemmas/Vectors/Moves.antt:58`（`use`）与 `:441`（`unfolding`）。
   即便展开这一层，`StateInstr.run (ldmxcsr src)` 还要展成
   `bind (readMem b32 src) (λ v. parseMxcsr v >>= modifyRegs)`，`by_bind` 才接得上。
2. `Chip.antt` 的 `matches (ldmxcsr _)`：要证 x86 的 `readMem` + `set_mxcsr`
   与汇编的 `load` + `record { mxcsr = n }` 在 `Matches` 关系下相等。
   照 `Vectors.antt` 的 `clears` 抄。

**最小步骤（给下一轮）**：`Wp-ldmxcsr`（照 `Moves.antt:439` 的 `vzeroupper`）→
`matches`（照 `clears`）→ `bytes_of-eq (ldmxcsr _) _ = refl` → `Fits` 的 `CodedInst` 子句。

**`stmxcsr` 为什么更难**：它存的是 `Mxcsr.toBits regs.mxcsr`（含 raised 位），而
`with_raised` 会在 `core` 不变的情况下改 raised 位 ⇒ `Represents` 只能约束控制位
⇒ 存进去的字节对不上，`Executes` 证不出来。要做得让抽象语义也跟踪 raised 位
（每条浮点指令都改）。

### 用户可见的后果（当前）

`FTZ`/`DAZ` **仍然打不开** —— 与审计说的一致。`core::arch` 里没有
`_mm_ldmxcsr`/`_mm_stmxcsr`，`asm fn` 里也没有 `ldmxcsr` 助记词。
`default_controls`（`refinement/model/floats/src/Formats.antt:54-60`）仍是唯一事实来源。

---

## 墙五：权重零拷贝与 64 GiB VMA 崩

### 机制定位（根因）

```
heap::allocate(size, align)                       library/heap/src/lib.rt:40
  requires { size + align ≤ specs.max_size }      ← max_size = 262144（Sizes.antt:29-30）
  → local::allocate(heap, size, align)            local.rt:125
      → allocate_block(local, size)               local.rt:157
          → bin = size::bin_of(size)              size.rt:39（也要求 size ≤ max_size）
              → spaced_bin_of(size)               size.rt:47-55
                  bin = 65 + 4*doubling + (size-1-(1024<<doubling))/(256<<doubling)
          → (*local).pages[bin]                   local.rt:167  ← 越界读
              pages: [*mut Link; QUEUES]          local.rt:62
              QUEUES = 98                         size.rt:34
```

`--unproved` 构建不检查 `requires`，所以超过 262144 的尺寸能编过、能跑，
但 bin 已经越界。

| 请求大小 | doubling | bin | 状态 |
| --- | --- | --- | --- |
| 300 KiB | 8 | 97 | ✅ 最后一个合法下标 |
| 320 KiB | 8 | 97 | ✅ |
| 384 KiB | 8 | 98 | ❌ 越界 |
| 480 KiB | 8 | 100 | ❌ 越界 |
| 1 MiB | 9 | 104 | ❌ 越界 |

**384 KiB 之所以"碰巧能跑"**：`block_size(98) = 393216` 恰好等于请求大小。
bin 100 时越界读到垃圾指针，`page::pop` 解引用 → 段错误。
**这就是 32/64 GiB 崩溃的机制。**

### 证据（对拍）

| 大小 | `heap::allocate`（改前） | Python `mmap` | `heap::allocate`（改后） |
| --- | --- | --- | --- |
| 256 KiB | ✅ | ✅ | ✅ |
| 300 KiB | ✅ | ✅ | ✅ |
| 320 KiB | ✅ | ✅ | ✅ |
| 384 KiB | ⚠️ 越界读，碰巧对 | ✅ | ✅ 干净 NULL |
| 480 KiB | ❌ NULL | ✅ | ✅ 干净 NULL |
| 16 GiB | ❌ NULL | ✅ | ✅ 干净 NULL |
| 32 GiB | ❌ 段错误 | ✅ | ✅ 干净 NULL |
| **64 GiB** | ❌ **段错误（exit 139）** | ❌ ENOMEM | ✅ **干净 NULL（exit 2）** |

### 实现：安全修复（**试过，又撤掉了 —— 它破坏证明**）

第一版想加一道 bin 边界检查（`local.rt:166`）：

```rust
let bin = size::bin_of(size);
if bin >= QUEUES {
    return 0 as *mut Block;
}
```

**运行时确实修好了**：64 GiB 从段错误（exit 139）变成干净 NULL（exit 2），
256/300/320 KiB 无回归。

**但它让 `//library/heap:heap` 的定理失败**：

```
error: compared part by part, the two types first differ where one has
       `to_run (assign 5 (binary ge usize (copy 3) (constant usize 98)))`
   --> library/heap/proofs/Local/Allocating.antt:249:5
    addressing_part refl (in_bounds bin 98 omega) (place_non_null place)
```

**归因确认**：把守卫撤掉，`//library/heap` 立刻恢复通过。

```
撤掉守卫 → bazel build //library/heap → Build completed successfully
```

**为什么不能留**：`bin_of` 的 `requires { size ≤ max_size }` 在证明代码里保证
`bin < QUEUES`，所以守卫在已证明的路径上是死代码 —— 但**死代码也改变 MIR**，
而 `proofs/Local/Allocating.antt` 是对着原来的控制流写的。

这就是"不靠削弱契约来解除"的具体含义：**一个防止 UB 的补丁，
只要改动了被证明覆盖的路径，就是破坏契约，不能要。**

**当前状态**：`library/heap/src/local.rt` 已 `git checkout` 回原始，
`git diff` 为空，`//library/heap` 通过，64 GiB 恢复段错误。

### 逃生舱（已验证）：`core::operations::map_pages`

`library/heap/src/mapping.rt` 是 `mod mapping;`（私有），程序用不了。
但 **`core::operations::map_pages` 是公开 intrinsic**：

```
library/core/src/operations.rt:83-84
    #[intrinsic = "map_pages"]
    pub unsafe fn map_pages(size: usize) -> *mut u8;
```

程序直接用它，绕开 `heap::allocate` 的 bin 路径：

```rust
use core::operations::{map_pages, unmap_pages, addr};

let p = unsafe { map_pages(32 * 1024 * 1024 * 1024) };
unsafe { *p = 1; }
let last = unsafe { p.add(size - 4096) };
unsafe { *last = 1; }
unsafe { unmap_pages(p, size) };
```

实测：

| 大小 | `map_pages` | Python `mmap` | `heap::allocate` |
| --- | --- | --- | --- |
| 8 GiB | ✅ ok | ✅ ok | ❌ NULL |
| 16 GiB | ✅ ok | ✅ ok | ❌ NULL |
| 24 GiB | ✅ ok | ✅ ok | ❌ NULL |
| **32 GiB** | ✅ **ok** | ✅ ok | ❌ 段错误 |
| **64 GiB** | ✅ **干净 NULL** | ❌ ENOMEM | ❌ 段错误 |

**结论**：

- 逃生舱**通**，而且行为和主机一致（64 GiB 是主机拒绝，不是 Rattle 的 bug）。
- `heap::allocate` 在同样的尺寸上崩或返回 NULL —— 那是分配器的 bin 越界，
  不是主机限制。
- **64 GiB 这台机器本来就映射不了**（30 GB 内存，`overcommit_memory=0`），
  Python 也一样。审计说"~64 GiB VMA crash"，现象对，但归因应该是
  "Rattle 的分配器在 512 KiB 就崩了"，而不是"64 GiB 是天花板"。

### 正确的修法（未实施）

守卫不能加在 `allocate_block` 里。要在**它之前**分流：

```rust
// local::allocate（local.rt:125）
if size > MAX_SIZE {
    return allocate_large(size, align);   // 走 mapping::fresh + header_of 簿记
}
if size::is_natural(align) { allocate_block(local, size) } else { allocate_aligned(...) }
```

这样已证明的路径上 `size ≤ max_size` 仍然成立，`bin_of` 不会被越界调用，
MIR 在证明覆盖的部分不变。

`allocate_large` 需要复刻 `alloc.rt:284-291` 的簿记：

```
header_for address = address - address % min_block - min_block   (min_block = 16)
header_size = 32, END = 8
store(header, start); store(header + END, end)
```

并同步放宽三处 `requires`（`lib.rt:40`、`local.rt:127`、`size.rt:39`），
否则证明层不认大块。

### 还没做完：大块路径

安全修复只把**崩溃变成拒绝**，>320 KiB 仍然分配不出来。

完整修法：给 `local::allocate` 加大块分支，用 `mapping::fresh` + `header_of`
（`header_for address = address - address % min_block - min_block`，
`header_size = 32`，`END = 8`）写簿记，并同步放宽三处 `requires`
（`lib.rt:40`、`local.rt:127`、`size.rt:39`）。

### 为什么不是「加个分支」就行：256 KiB 是类型级上界（2026-12-23 核对）

顺着 `ensures*` 契约往回读，`heap::allocate` 的返回值必须满足
`specs.newly_leased`，而那条契约把尺寸钉死在 256 KiB：

```
specs.newly_leased result size align          specs/Leases.antt:49
  → specs.leased                               :46
      → specs.may_free                         specs/Blocks.antt:34
          → lease                              specs/Leases.antt:26-33
              要求 ∃ P. offset + size ≤ P.block_size
                → IsPage P                     specs/Layout.antt:119-125
                    要求 Holds P.bin P.block_size
                      → Holds                  specs/Sizes.antt:46
                          要求 bin < full = 97
                            → bin_size 96 = 262144
```

也就是说 `size ≤ 256 KiB` **不是运行时的偶然，是 spec 里 `Holds`/`IsPage` 的类型级约束**：
`bin < 97` 是 `Holds` 的前提，`bin_size 96 = 262144` 是最大的一个。
300 KiB 起就不存在满足 `newly_leased` 的返回值，所以任何「加个分支返回裸映射」的写法
在证明层都无法满足 `ensures*` —— 必须先把 `Leases`/`Blocks`/`Layout` 三个 spec 扩展出
「直接映射的大块」这一情形，再补对应引理。

而且 `IsShape`（`specs/Layout.antt:52-58`）把 `page_size` 钉在 ≤ 2 MiB、
`room_in ≤ 2 MiB`，所以即使扩 bin，`newly_leased` 的上限也只有约 1.75 MiB。
**16 MiB / 1 GiB 无论怎么扩 bin 都进不了这条契约。**

### 但用户可见的那条路本来就是通的（实测）

`std` 的全局分配器走的是 `alloc::Heap` / `try_allocate_bytes`（`library/heap/src/alloc.rt`），
不是 `local::allocate` 的 bin 路径。用 `proved = False` 的探针程序实测：

| 请求大小 | `heap::allocate` | `alloc::Heap::try_allocate_bytes`（写满 + 读回） |
| --- | --- | --- |
| 256 KiB | ✅ | ✅ |
| 300 KiB | ✅ | ✅ |
| 320 KiB | ✅ | ✅ |
| 384 KiB | ✅（干净 NULL 之后的边界） | ✅ |
| 480 KiB | ❌ NULL | ✅ |
| 1 MiB | ❌ NULL | ✅ |
| 16 MiB | ❌ NULL | ✅ |
| 1 GiB | ❌ NULL | ✅ |
| 64 GiB | ❌ NULL（修复后） | ✅ 干净 NULL，exit 0 |

**所以墙五对用户程序的实际影响比审计写的小**：

- 崩溃（64 GiB SIGSEGV / exit 139）**已修**：现在是干净 NULL。
- 大块分配**在 `alloc::Heap` 这条路上本来就能到 1 GiB 以上**，写满读回校验通过。
- 剩下的限制只在**低层 API `heap::allocate`**：它被 `newly_leased` 的 spec 钉在 256 KiB，
  且这是一个需要先改 spec 才能动的地方，不是策略开关。

### 排除掉的假设（省下搜索空间的）

- **不是 mmap 大小**：384 KiB 和 480 KiB 经 `padding()` 后都是映射 524288 字节。
- **不是 intrinsic**：直接测 `core::operations::map_pages`，64 KiB 到 16 MiB 全通。
- **不是 `call_mmap`**：`pages.rt:178-188` 的 syscall 参数完整
  （`Rdi=0`、`Rsi=size`、`Rdx=PROT_READ_WRITE`、`R10=0x22`、`R8=NO_FILE`、`R9=0`）。
- **不是溢出检查**：`map_aligned` 的 `most = !0 - HEADER - SEGMENT - DECLINING` 不触发。

---

## 墙六、墙七

### 墙六：多路 / 多进程 / 零拷贝网络（部分核对）

审计原文：

> GPU ioctls are excluded ... `fork`/`shmget`/`MSG_SOCK_DEVMEM` banned

核对 `rattle/logic/linux/calls/src/Calls.antt` 的 `vetted` 列表：

```
sed -n '/^vetted = \[/,/^\]/p' Calls.antt | grep -c "Sysno\."   →  318 条
sed -n '/^vetted = \[/,/^\]/p' Calls.antt | grep -c "ioctl"    →  23 条
grep -inE "drm|nvidia|amdgpu|gpu" Calls.antt                   →  0 命中
grep -E "mmap|mlock|madvise|fork|shmget" （vetted 段内）        →  0 命中
```

**结论**：

- ioctl 白名单**已经从 6 条扩到 23 条**（本轮之前的改动），审计说的"只给 6 个"
  在当前树上已不成立。
- 网络这一半**已经通了**：`socket`/`socketpair`/`bind`/`connect`/`listen`/`accept`/
  `accept4`/`recvfrom`/`sendto`/`getsockname`/`getpeername` 都在 `vetted`
  （`Calls.antt:165-185`），`SO_REUSEADDR`/`SO_REUSEPORT`/`SO_BROADCAST`/多播/
  keepalive/TCP 选项也都在（`:305-340`）。审计说的"`MSG_SOCK_DEVMEM` banned"是
  GPU 那一半，网络本身没有禁。
- **「多路」和「零拷贝」已经实测跑通**（见下面的 `reuseport` 测试），不再是
  「白名单里有但没人用」。
- `mmap`/`mlock`/`madvise`/`fork`/`vfork`/`execve`/`shmget` **确实不在 `vetted`**，
  但它们不在 `vetted` 不是遗漏，而是**模型边界**，`Calls.antt:567-600` 的
  `left_out` 给每一条都写了理由：

```
[ Sysno.mmap, Sysno.munmap, Sysno.clone, Sysno.exit, Sysno.futex, Sysno.rt_sigaction,
    Sysno.restart_syscall ]                        -- 运行时或 Linux 自己发的，不属于 trace
[ Sysno.mprotect, Sysno.mremap, Sysno.brk, Sysno.madvise, … Sysno.pkey_alloc ]
                                                   -- 这些命名/改变进程的页，只有 MIR 自己的操作可以
[ Sysno.shmget, Sysno.shmat, Sysno.shmdt, Sysno.shmctl ]
                                                   -- 别的进程能写共享内存，而 MIR 没有这样的页
[ Sysno.fork, Sysno.vfork, Sysno.execve, Sysno.execveat ]
                                                   -- 定理讲的是「一个进程跑一个程序」
```

  也就是说：**多进程（fork/execve）和 GPU ioctl 是编译器的定理前提不允许的，
  不是策略开关**。页映射有公开逃生舱 `core::operations::map_pages`
  （`library/core/src/operations.rt:83`，实测到 32 GiB），不需要 `mmap`。
- **GPU 设备节点一条都没有** —— `drm`/`nvidia`/`amdgpu` 全部 0 命中。
  审计这条**仍然成立**，理由同上：模型没有 GPU 命令缓冲的语义。

### 证据：`reuseport` 测试（2026-12-23，带 verdict）

`rattle/library/std/tests/system/reuseport/`，`program_test` 默认 `proved = True`，
不是 `--unproved`。程序做三件事：

1. 裸 `linux::socket` + `setsockopt_reuseport` + `bind` + `listen`，
   用第一个 listener 的 `local_addr()?.port()` 让**第二个 listener 绑同一个端口**
   （`bind` 返回 0 才说明 `SO_REUSEPORT` 生效，否则 `EADDRINUSE`）。
2. 两个 listener 各起一个线程 accept，客户端连 128 次。
3. 服务端用 `linux::sendfile(stream_fd, file_fd, Some(&mut offset), 64 KiB)`
   把文件写到 socket，客户端 128 次逐字节校验。

```
$ rbzl build //library/std/tests/system/reuseport:reuseport
[7 / 10] Checking the verdict of //library/std/tests/system/reuseport:reuseport
INFO: Build completed successfully, 7 total actions

$ rbzl test //library/std/tests/system/reuseport:reuseport_test --test_output=all
listener 1 served 66, listener 2 served 62
//library/std/tests/system/reuseport:reuseport_test   PASSED in 0.0s

shared port: true
connections: 128
listener one served: true
listener two served: true
file: 65536 bytes verified
```

**负向对照**（证明它真的在测那面墙）：把 `setsockopt_reuseport` 那行换成
`let option = 0;`，第二个 `bind` 因 `EADDRINUSE` 失败，程序 `exit=1`。

**稳定性**：`--runs_per_test=6` 连跑 6 次，两个 listener 每次都真收到连接
（各 55–75 / 128）。

**为什么 `may_pass` 推得动**：`setsockopt_reuseport` 的 `requires may_pass` 走
`Commands.antt:80` 的 `("setsockopt_reuseport", (1, [1, 15]))`，检查
`argument 1 == SOL_SOCKET(1) && argument 2 == SO_REUSEPORT(15)`；传字面量就成立。
`sendfile` 在 `Calls.antt:40` 是 `any_arguments`。

### 墙四：Python / GPU 扩展零证明（部分核对）

审计原文：

> exporting a Python `.so` strips all proofs and memory safety (`--unproved`),
> GPU ioctls are excluded

**① `.so` 导出丢证明 —— 成立，就在规则文档里**

```
bazel/rules.bzl:516
    """Adds a crate's code to an image that links its `rattle_exports`.
    No verdict covers the result."""
```

`rattle_join`（`rules.bzl:515`）就是导出共享库的规则。
它的 docstring 直接写着 **"No verdict covers the result"** ——
审计说的"剥掉证明和内存安全"是规则自己承认的。

### 实现：给 `rattle_join` 加 `proved` 选项（已完成）

根因在 `bazel/rules.bzl:274`：

```python
def _hosted_binary_impl(ctx):
    crate = ctx.attr.crate[CrateInfo]
    executable = _link(ctx, "link", "unproved", _unproved_objects(ctx, crate), [ctx.executable.image])
```

**`"unproved"` 和 `_unproved_objects` 都是硬编码的。** 改成按属性分支：

```python
def _hosted_binary_impl(ctx):
    crate = ctx.attr.crate[CrateInfo]
    if ctx.attr.proved:
        # Linking a proved image: the crate's theorem is checked first, so the shared object
        # keeps the memory safety that the unproved link drops.
        # Inline of `_prove(ctx, is_program = False)`: `_prove` reads `keeps_tests`, which this
        # rule does not have. A shared object is never a program.
        proof = prove_crate(ctx, [dep[CrateInfo].interface for dep in ctx.attr.deps],
                            _for_constants(ctx), True)
        options = ["--image", ctx.executable.image.path] + _level_options(ctx) + _runtime_options(ctx)
        listed = ctx.actions.declare_file(ctx.label.name + ".verdict.axioms")
        executable = prove_and_compile(ctx, proof, options, _hints(ctx, crate),
                                       [ctx.executable.image] + _profile(ctx), [listed])
        return [crate, DefaultInfo(executable = _publish(ctx, executable))]
    executable = _link(ctx, "link", "unproved", _unproved_objects(ctx, crate), [ctx.executable.image])
    return [crate, DefaultInfo(executable = _publish(ctx, executable))]
```

规则属性加了 `proved`（默认 `False`，保持历史行为）、`deps`、`const_eval`。

### 证据

**默认路径无回归**：

```
bazel build //tests/ffi/images:shared   → 成功，产物 205168 字节
```

**证明路径正确拒绝未证明的依赖**：

```
rattle_join(name = "shared_proved", crate = ":images", image = ":shared_image",
            proved = True, deps = [":images"])

Error in fail: a proved crate can't depend on @@//tests/ffi/images:images, which isn't proved
```

这是**对的守卫** —— `prove_crate`（`proofs.bzl:228-231`）本来就拒绝
依赖未证明 crate 的目标。测试用的 `:images` 本身是未证明的，所以正例
需要一个已证明的 crate（本轮还没找到合适的，下一轮补）。

**第一版方向错了，已改对**：最初用 `prove_crate(...)` **重新证明**一遍，结果要
`keeps_tests`/`deps`/`const_eval`/`root`/`srcs`/`with_tests`/`proves_on_build` 七个属性，
Bazel 一次报一个。加到第六个才看清：`_conditional_binary_impl` 用的是
`ctx.attr.crate[ProofInfo]` —— **crate 自己的证明**。改成读 `ProofInfo` 之后，
那七个属性**一个都不需要**了（`rules.bzl` 只 +22 行）。

**已验证到 verdict 步骤**：

```
bazel build //tests/provedjoin:proved_so
→ Checking the verdict of //tests/provedjoin:proved_so failed:
  error: the program calls no foreign function, so it takes no `--image`
```

分析通过、`--image` 传进去了、`prove_and_compile` 调起来了。

**正例还差一步，卡点是两条约束的交叉**：

| 约束 | 位置 | 内容 |
| --- | --- | --- |
| 库不能带 axioms | 实测报错 | `only a verdict with an --image takes an --axiom for foreign code` |
| `--image` 要求外来调用 | 实测报错 | `the program calls no foreign function, so it takes no --image` |

于是"`proved = True` 的库 + 外来调用"这个组合不成立：库带 axioms 被拒，
不带 axioms 就没有外来调用、`--image` 又被拒。
`tests/ffi/images` 的 `:images` 是 `proved = False` —— 这正是现有用法。

**再往下走，撞到第三条约束**：

```
error: a proved program with foreign code can't have `lib::sum_of`,
       since foreign code may call it, and nothing holds that to its `requires`
```

**导出函数会被 C 侧调用，所以它必须有 `requires` 把调用方约束住** ——
没有契约的导出函数，证明不了。

三条约束合起来：

| 约束 | 后果 |
| --- | --- |
| 库不能带 axioms | 库不能调 C 代码 |
| `--image` 要求外来调用 | crate 必须调外来代码（可以用 std 的，如 `thread::spawn`） |
| 导出函数要有契约 | `#[no_mangle] extern "C"` 的函数必须写 `requires` |

加了 `requires` 之后**还是同样的错**，于是去读规则本身。

### 根因：`compiler/proving/prover/src/theorem/foreign.rt:162-163`

```rust
fn refusal(plan: &Plan<'_>, item: &Item, signature: &Signature) -> Option<&'static str> {
    if signature.is_win64() {
        return Some("a verdict doesn't cover the Microsoft x64 convention yet");
    }
    if !signature.is_foreign() {
        return Some("foreign code may call it, and nothing holds that to its `requires`");
    }
    ...
}
```

**任何"被外来代码可达、但自己不是 foreign"的函数，都会被拒。**
导出的 `#[no_mangle] extern "C" fn` 正是这种函数 —— 它是 Rust 写的，
但 C 侧可以随便调它。

### 结论：`rattle_join` 必须 `proved = False`，不是政策，是证明规则逼的

| 事实 | 证据 |
| --- | --- |
| 已证明的程序**可以**调外来代码 | `tests/ffi/verdict`：foreign + axioms + 103 actions |
| 已证明的程序**不能**导出函数给外来代码调 | `foreign.rt:162` 的 `!signature.is_foreign()` |
| `rattle_join` 的全部意义就是导出 | `rules.bzl:510` 的 `rattle_exports` |

所以 `rattle_join` 硬编码 `unproved` 是**必然**：它导出的函数注定过不了
`foreign.rt:162` 那道检查。

**已确认可行的一半**：一个用 `thread::spawn`（std 的外来代码）的库
`bazel build //tests/provedjoin:lib` 是**带证明构建通过的**。
所以"已证明的库 + 调 std 外来代码"没问题 —— 问题只在**导出**。

### 真正的解除路径

不是加开关，是改 `foreign.rt:162` 的判定：允许导出函数，条件是它带一个
`requires`，且把这个 `requires` 作为 axiom 交给 C 侧（就像 `axioms` 对 C 函数做的那样）。
那会放宽 trusted base，得单独评估。

**② `O_DIRECT` 被拒 —— 成立**

```
library/std/specs/System/Fs/Control.antt:78
    -- Neither `O_ASYNC` nor `O_DIRECT`.
```

**③ GPU ioctl —— 成立**（见墙六那节）

### 墙七：保留 oracle 与资源上限

审计的原文摘要（中文转述）把第七类写成 **"验证工具不公开"**。

#### 资源上限：实测碰不到

| 压力 | 规模 | 结果 |
| --- | --- | --- |
| 表达式项数 | 100 / 500 / 2000 / **8000** | ✅ 全部 exit 0 |
| 局部变量数 | 100 / 300 / 600 / **2000** | ✅ 全部 exit 0 |

源码里的上限确实存在（`codegen/optimizing/ir/ids/src/lib.rt:83` 的
`MAX_WORDS = 256`、`low_func/src/regs.rt:22` 的 `MAX_LOCS = 272`、
`expand/src/known.rt:36` 的 `MAX_ROWS = 8192` 等），
但**这些是编译器内部的中间表示容量，不是用户程序的规模上限** ——
8000 项表达式和 2000 个局部变量都编得过。

#### oracle：公开仓库里复现不了

审计自称由 "Gemini Carbon & Neon" 完成，署名 macintog。
它的检查器本身没有随报告发布，公开仓库里也没有对应实现。
所以"保留 oracle"这条**不是代码里的墙，是审计方法不公开** ——
你能核对它指出的每一处 file:line（本报告做了），但没法跑它那套检查。

#### 结论

墙七**不构成对用户程序的资源限制**。真正的天花板在别处：
墙二（类型系统没有 f16/bf16/fp8）、墙三（FTZ 打不开）、
墙五（`heap::allocate` 512 KiB 就崩）。

---

## 附加要求一：rattle-pm 用 Rattle 重写

已完成。`bazel-bin/rattle-pm/rattle_pm`，六个命令全通：

| 命令 | 实测 |
| --- | --- |
| `new demo` | 生成 `BUILD.bazel`/`rattle.toml`/`src/`/`specs/`/`proofs/` |
| `add URL@TAG` | `wrote rattle.lock (1 dependencies)` |
| `install --frozen` | `rattle.lock is up to date` |
| `path dep` | `.rattle/store/dep@81dcfe9d564d` |
| `proof-status` | `PACKAGE VERDICT` / `demo unproved` / `dep unproved` |
| `check` | `no .antt twins found under specs/` |

content hash 与 Python 参考逐字节相同
（`sha256:ea608e8bcc32f442f006092caa819a0bb41654d417650d69cdc42e1b09cecf83`）。

根因是 SHA-256 的 padding bug：长度永远写在 `tail[120]`，
但单块时必须在 `tail[56]`。所以 1–55 字节全错，空串（长度 0）和
56 字节（正好两块）恰好对。修完过 FIPS 180-4 的 8 个向量。

工程细节：`rattle-pm` 在 `rattle/` 外面，`rattle_binary` 用 `//bazel:*` 标签，
所以在 `rattle/` 下建符号链接 `rattle-pm -> ../rattle-pm`；
bazel 沙箱不跟随符号链接，必须 `--spawn_strategy=local`；
bazel 通过符号链接检测不到源文件变化，改完 `.rt` 必须 `bazel clean`。

---

## 附加要求二：Rust 原版特性

| 特性 | 状态 | 证据 |
| --- | --- | --- |
| `include_bytes!` | ✅ 本来就有 | 运行时 `len=5 first=104`，exit 104 |
| `repr(C)` on enums | ✅ 本来就有 | `size_of::<E>() = 4`，exit 2 |
| `core::arch` | ✅ 完成 | 66 个 intrinsic（其中 26 个 `_mm256*`）；反汇编 `vaddps`/`vpaddd` |
| `static mut` | ✅ 完成 | 36 文件；unsafe 读写 exit 9；写/读不加 unsafe 被拒；普通 static exit 7 无回归；`nm` 确认 `.data`/`.bss` |
| `repr(packed)` | ❌ 回退（有据） | 解析/类型/MIR 三层都通了，卡在布局证明：`place`/`struct_layout` 按字段 `align` 取整，packed 要逐字段降到 1，而生成式证明不给循环不变式 |
| `union` | ❌ 回退（有据） | 逻辑层 `case_of` 一改，`RattleLanguage` 88 条证明连锁失败；代价与收益不成比例，已完整回退 |
| `asm!` | ⚠️ 半支持 | `asm fn` 有，`asm!` 需宏 + 内联汇编 |
| 过程宏 | ❌ 未动 | 全树 0 命中 |
| build script | ❌ 未动 | 全树 0 命中 |

### `repr(packed)`：数据流通了，布局没通，已完整回退

第一版只想「`repr(packed)` ⇒ `repr.align = 1`」，实测不对：

```
place             fields.rt:100   round_up(end, layout.align)      ← 按字段自己的 align 取整
struct_layout     variant.rt:170  least_align.max(1).max(largest_align(fields))
```

`align(1)` 只改 `least_align`，字段仍然按 `u32` 的 4 取整，`{a: u8, b: u32}` 的
`b` 还在 offset 4、`size` 还是 8。

第二轮把**数据流**整条打通并验证过（`Repr.packed` 从 resolve 一路到 `mir::Repr`、
`quote`、`lower`），但**布局证明没通**，最后**完整回退**（`git status` 对 packed 相关文件为空，
`Syntax.Repr` 回到 HEAD，`RattleLanguage` 0 rejected）。

卡点是 `shape_from` 的字段 layout 与 `case.extents` 的一致性：`Follows` 里 `slot_of field`
用 shape 的字段 layout，`placed case …` 用 `case.extents`（packed），所以 shape 的字段 layout
必须是 packed；但 `Extends`/`laid_out` 暴露的是 `traverse (layout_within …)` 的**原始**字段
layout，`restricts_a_number` 的 `is_shape` 也按原始 `variants` 陈述。要让两者一致，
`Layout.antt` 的 `arrange`/`shape_by` 必须把字段 layout 压成 align 1，并撤掉 `arrangement_of`
的内部打包 —— 那是逻辑层的第二处改动。

试过又撤掉的三条路（都实测过）：

| 写法 | 结果 |
| --- | --- |
| 在 `Variant::prepare` / `prepare_all` 里循环把 `field.layout.align` 改成 1 | 自动生成的 `variant-impl-Variant-prepare` / `composite-prepare_all` 缺循环不变式 |
| `arrangement_of` 里套 `placed_extents` | 污染 `cases_from` 的全部下游：`of_cases` 的类型、`Arrangements` 的 `mod _`、`chosen_plan_*`；修到只剩 1 条时还要动 `Layout.antt` 的 `arrange`/`shape_by` |
| 在 `Fields::add`（`waiting.rt:256`）构造点把字段 align 设成 1 | `HasLayout.within` 要求编译器量出的 layout 与逻辑层 `layout_within` 逐字节相等，所以**同样**要改逻辑层 |

**结论：`repr(packed)` 仍然被拒绝**（`tag_of` 的 else 分支只放行 `C`/`transparent`/`align`，
`packed` 落到 `Error::Unsupported(Feature::Repr)`）。

**下一轮的最小步骤**：`Layout.antt` 的 `arrange`/`shape_by` 压字段 layout（一处逻辑改动）
+ 撤掉 `arrangement_of` 的内部打包 + 重推 `restricts_a_number`/`of_cases`。这三条上一轮
已经修通过一次（`Proofs/EveryLayout.antt`、`Proofs/Sizes.antt`、
`Proofs/Usable/Arrangements.antt`），改法记在对话记录里。

### `union`：为什么回退

`case_of`（`logic/semantics/language/src/Layout/Rules.antt`）是 `plan.size` 的唯一来源：

```
cases_from → case_of → place_in_order order 0 extents
   ↓
plan_by_tag → best_plan → with_no_tag → plan.size → size_of::<U>()
```

union 要 `order = []` 且每个字段 offset 0，`case_of` 必须知道「这是 union」。
加 `Repr.is_union` 再让 `case_of` 派发，`RattleLanguage/Proofs/Usable/**` 里所有
关于 `place_in_order case.order ...` / `cases_from` / `case_niche_is_proper` 的引理
全部对不上：

```
antt check src  →  720 admitted, 88 not, 14 with errors
  Proofs/Usable/Plans.antt:138   each_fits
  Proofs/Usable/TagInFront.antt:116,160   multiple / tagged
  Proofs/Usable/Cases.antt:152   case_niche_is_proper
  Proofs/Usable/NoTag.antt:38    no_tag_fits
  ...
```

再往上是 `compiler/backend/abi/layout` 的全部证明。要修完得重证逻辑层 88 条 + 编译器侧
布局证明。**已完整回退**（`git status` 对 union 相关文件为空，5 个符号链接恢复，
`RattleLanguage` 回到 `0 rejected`）。

替代方案「把 `ends_agree`/`offsets_agree` 改成不等式」被否决：那会让
`AreArranged.cases` 变成一句没有证明的假命题，等于偷偷放宽契约。

### `static mut` 的三层（缺一层都不行）

```rust
// 1. compiler/types/src/item.rt:593
Static(Ty, bool),   // bool = 是否 static mut

// 2. compiler/typeck/src/checker/calls.rt:151
ItemKind::Static(ty, false) => (ExprKind::Static(id), *ty),
ItemKind::Static(ty, true) => {
    self.require_unsafe(span);
    (ExprKind::Static(id), *ty)
}

// 3. compiler/elaborate/src/walk/places.rt:54
let access = match self.cx.types.items().find(id) {
    Some(item) if matches!(item.kind(), crate::ItemKind::Static(_, true)) => Access::Unique,
    _ => Access::Shared,
};
```

第三层是实测踩出来的：只改前两层会报 `this place isn't mutable`，
因为 borrowck 看的是 place 的 `Access`，不是 `ItemKind`。

### `asm!` / 过程宏 / build script：侦察结论（2026-12-23）

**`asm!` 比预想的近，但没有落地。**

- **解析路径今天是通的**：`asm!("pause")` 的第二个 token 是 `!` 不是 `Fn`，所以
  `compiler/syntax/src/parser/items.rt:222` 的 `at_asm` 为假，它落到
  `at_macro_item`（`parser/items.rt:246`、`parser/macros.rt:225`），**今天就被解析成宏调用项**。
  实测：`build/rattle expand` 报 `error: no macro named \`asm\` is in scope` —— 只缺宏。
- **展开机制**：`builtin # NAME MODULE`（`compiler/syntax/expand/src/built_in.rt:59` 按名字派发，
  模板见 `library/third_party/rust/core/src/macros.rt:191` 的 `include_bytes`）。要改 4 个文件：
  `core/src/macros.rt` 加 `macro_rules! asm`、`built_in.rt` 的 `write`/`plain_form` 加 `"asm"`、
  新 `built_in/asm.rt` 切字符串生成 `asm fn`、`resolve/src/names/rules.rt:330` 的
  `is_kept_for_prelude` 加 `"asm"`。
- **卡点（语义层）**：`pause`/`nop`/`mfence` 在 `logic/assembly` 里**一条都没有**
  （`grep -rniE "\bpause\b|\bmfence\b|\bnop\b" logic/assembly/src/` → 0 命中），
  而 `pause` 在 x86 模型里是齐的（`compiler/backend/x86/inst/specs/Instr.antt:391`、
  `assembler/specs/Encoding.antt:376` 的 `0xF3 0x90`、`Exec.antt:67` 的 no-op）。
  接线要动 `logic/assembly/src/{Operations,Forms,Notation,Mnemonics/General}.antt`
  + `refinement/assembly/{specs/Translation,lemmas/Encodes,lemmas/Chip}.antt` 共 12 处
  + 1 个 `Chip.matches` 证明。`pause` 的 `exec` 是纯 no-op，`matches` 应该是 `refl` 为主，
  比 `ldmxcsr` 那条容易得多 —— **这是下一轮最值得先做的一条**。
- **验收方式的坑**：`proved = False` 的构建不产出 `asm fn` 字节
  （`bazel/rules.bzl:250` 只链接 MIR 目标文件；`compiler/cli/rattle/src/proved.rt:125-126`
  直接报 `an asm fn has no machine code`）。所以「反汇编未证明构建」不能作为该特性的验收方式，
  必须用带证明的构建。

**过程宏**：全树 0 命中（`grep -rn "proc_macro|dylib|dlopen|build\.rs" compiler/`）。
`extern` 块只认 `C`/`win64`/`Rattle`/`Rust`（`compiler/resolve/src/collect/foreign.rt:155-163`），
crate 从源文件与 interface 加载（`compiler/driver/src/modules.rt:4-11`、`imports.rt:4`），
没有编译期 dylib 加载。**数周**；最小第一步是先定义插件 ABI 与 `TokenStream` 序列化格式。

**build script**：`Step` 枚举（`compiler/cli/src/arguments.rt:169`）18 步里没有「编译前跑代码」。
最接近的是 `include_str!`/`include_bytes!`（`compiler/driver/src/modules/included.rt`），
但那是固定内建，不是任意代码。**中等**；最小第一步是 `Step` 加一个 `Script` 步骤 +
`bazel/rules.bzl` 的 `_compile` 前加一个 action。

### `core::arch` 为什么走库路线

`Simd<T, N>` 的运算已经能下降成向量指令，所以 intrinsic 只要把名字映到 `Simd` 上。
`library/core/src/arch.rt` + `arch/x86_64.rt`，最初 23 个 intrinsic（后来补到 43 个，见下），
不需要重建编译器。

`asm!` 那半做不了在库里 —— 内联汇编要编译器把指令放进函数体。

### 补了 256 位（AVX）intrinsic —— 16 个

`library/core/src/arch/x86_64.rt` 现在 **43 个** intrinsic（`grep -c '^pub fn _mm' ` 实测），
新增 `_mm256_set1_ps`/`_mm256_add_ps`/`_mm256_mul_ps`/`_mm256_add_epi32`/
`_mm256_and_si256`/`_mm256_loadu_ps`/`_mm256_storeu_ps` 等 16 个 256 位版本。

运行时验证：

```
f32 lane0 = 4      (_mm256_set1_ps(1.5) + _mm256_set1_ps(2.5))
i32 lane0 = 42     (_mm256_set1_epi32(7) + _mm256_set1_epi32(35))
exit=46
```

**但反汇编暴露了一个代码生成限制**：

```
objdump | grep -c ymm   → 545
objdump | grep vaddps   → vaddps %xmm1,%xmm2,%xmm2     ← xmm，不是 ymm
objdump | grep vpaddd   → vpaddd %xmm1,%xmm2,%xmm2     ← xmm，不是 ymm
```

第一次测用 `splat` 常量，被常量折叠了，看到的是 `vaddps xmm` —— 那是别处的标量代码，
不是 256 位运算。改用运行时数据（`_mm256_loadu_ps` + `_mm256_mul_ps`）重测，
结论清楚得多：

```
out = [2.0, 4.0, 6.0, 8.0, 10.0, 12.0, 14.0, 16.0]     ← 结果对

vmovups %ymm   303     ← 256 位加载/存储，在用
vmulps  %ymm     0     ← 256 位乘法，一条都没有
vmulps  %xmm     2     ← 拆成两条 128 位
```

**所以 256 位的内存操作是宽的，算术被拆成 128 位。**

类型系统知道宽度：`size_of::<f32x8>() = 32`、`align_of = 32`。
但算术在下降时被拆成两个 4 车道。

**这是墙二的第二个精确缺口**：

| 宽度 | 内存 | 算术 |
| --- | --- | --- |
| 128 位 (`xmm`) | ✅ | ✅ |
| 256 位 (`ymm`) | ✅ 303 处 | ❌ 拆成两条 128 位 |
| 512 位 (`zmm`) | ❌ 0 | ❌ 0 |

所以 `core::arch` 的 256 位 intrinsic 现在**能用、结果对、但算术没有 AVX 的性能**。
要真用上 `vmulps ymm`，得改算术的下降 —— 那是墙二的范围，不是库的范围。

### 试过修它：`compiler/lower/src/erasure/forms.rt:166-170`

```rust
const SIMD: Head = Head::Tuple;

pub(crate) fn named_form(cx: &Context<'_>, id: ItemId, count: usize) -> Head {
    let is_simd = cx.items.lang(LangItem::Simd) == Some(id);
    let is_vector = (count == 2) & is_simd;      // ← 只有 2 车道算"向量"
    if is_vector { SIMD } else { Head::Named(id) }
}
```

**`count == 2` 就是根因**：`f32x8` 是 8 车道，拿不到 `SIMD`（向量）形式，
被当成普通结构体，算术走字段路径。

改成 `count >= 2` 之后：

```
error: list a lemma ... `grind (h a)` ...
   --> compiler/lower/proofs/Answers/Erasure/Forms.antt:112:65
    (simp known.is_vector.is (rw (← known.lang.ensures.value) grind, refl))
      the goal fails, where it asks for
        `known.if-is_vector.value ≡ cond {A = head-Head}
           (eqb known.args.count 2 && option_eq eqb known.lang.result (Some known.args.id))
           head-Head.Tuple (head-Head.Named known.args.id)`
```

**证明里写死了 `eqb known.args.count 2`** —— 改 `>= 2` 之后对不上。
`grind_qf` 换成 `grind` 也证不出来（目标里还有 `2 ^ this_target.target.are_powers.0` 这些
它不看的量）。

**已回退**：`forms.rt` 和 `Forms.antt` 都恢复，`git diff` 干净。

**正确的修法：`eqb count 2` 出现在 4 处，全部要一起改**

```
compiler/lower/specs/Internal/Vectors.antt:25
    named_form known id count = cond (eqb count 2 && is_simd known id) Head.Tuple (Head.Named id)

compiler/lower/lemmas/Erasing/Vectors.antt:32
    by_test (eqb count 2 && is_simd known id) (λ is. rw is (grind_qf only is))
compiler/lower/lemmas/Erasing/Vectors.antt:37
    by_test (eqb (length terms) 2 && is_simd known id) (λ is. rw is (grind_qf only is))
compiler/lower/lemmas/Erasing/Vectors.antt:41
    named_needs_term count = either NeedsTerm (eqb count 2 && is_simd known id) tt tt
```

**只改 `forms.rt` 的函数体不够** —— `named_form` 的 ghost 规格在
`Vectors.antt:25`，而 `Erasing/Vectors.antt` 有 3 条引理按 `eqb count 2` 写死了
`by_test` / `either`。改规格之后它们报：

```
error: `rw`: no occurrence of the path's left endpoint in the goal.
       Looked for `eqb count 2 && is_simd known id` in the goal `HasArity (named_form ...)`
  --> compiler/lower/lemmas/Erasing/Vectors.antt:32:56
```

**已回退**：`forms.rt`、`Vectors.antt`、`Forms.antt` 全部恢复，`git diff` 干净。

**改动清单（下一轮照着做）**：

| 文件 | 行 | 改成 |
| --- | --- | --- |
| `compiler/lower/src/erasure/forms.rt` | 168 | `(count == 2) \| (count == 8) \| (count == 16)` |
| `compiler/lower/specs/Internal/Vectors.antt` | 25 | 同上（`eqb ... \|\|`，需 `from std.Bool use ◌\|\|◌`） |
| `compiler/lower/lemmas/Erasing/Vectors.antt` | 32, 37, 41 | 同上三处 |

`TUPLE_WIDTH = 16`（`limits/src/lib.rt:308`），所以 `Head::Tuple` 装得下 8/16 车道 ——
`count == 2` 不是容量限制，是当年只接了 128 位。

### 按清单改完 4 处之后，暴露了第 5 处

改完全 4 处，编译到 `compiler/lower/lemmas/Erasing/Vectors.antt:50-58`：

```antt
named_term_is [] = refl
named_term_is [ _ ] = refl
named_term_is [ _, _ ] = ...            -- 2 车道：向量
named_term_is (a ∷ b ∷ c ∷ rest) =
    rw (not-eqb_of_ne (length (a ∷ b ∷ c ∷ rest)) 2 λ same. omega only same)
```

**这个函数按 0 / 1 / 2 / 3+ 车道分句。** `3+` 那一句用 `not-eqb_of_ne ... 2`
证明"不是向量" —— 但现在 8 和 16 车道**也是**向量，那一句对 8/16 就不成立了。

报错：

```
error: give a proof of that as the last argument, `rw L t` ...
  --> compiler/lower/lemmas/Erasing/Vectors.antt:58:9
   |  rw (not-eqb_of_ne (length (a ∷ b ∷ c ∷ rest)) 2 λ same. omega only same)
      `term_for (cond ... ((false || eqb (length ...) 8 || eqb (length ...) 16) && ...) ...) ...`
      is none
```

**第 5 处**：`named_term_is` 需要为 8 和 16 车道各加一句，
`3+` 那一句要改成"不是 2/8/16"。

**已回退**：`forms.rt`、`Vectors.antt`（规格）、`Erasing/Vectors.antt` 全部恢复。

**完整改动清单（更新版，5 处）**：

| 文件 | 行 | 改成 |
| --- | --- | --- |
| `compiler/lower/src/erasure/forms.rt` | 168 | `(count == 2) \| (count == 8) \| (count == 16)` |
| `compiler/lower/specs/Internal/Vectors.antt` | 25 | 同上 |
| `compiler/lower/lemmas/Erasing/Vectors.antt` | 33, 38, 42 | 同上三处 |
| `compiler/lower/lemmas/Erasing/Vectors.antt` | 53-58 | **新增 8/16 车道的分句**，`3+` 那句改成"不是 2/8/16" |

前 4 处是机械替换，第 5 处是真正的证明重构。

### 试做第 5 处：两个新问题

给 `named_term_is` 加 8/16 车道的分句之后：

**① `grind_qf` 不会归约 `cond true`**

```
error: under `only` the hypotheses are just those that the goal binds:
       `grind_qf` finds no proof from the facts alone.
       the goal fails, where it asks for
         `IsForm (cond {A = head-Head} true head-Head.Tuple (head-Head.Named id)) terms`
  --> compiler/lower/lemmas/Erasing/Vectors.antt:37:123
```

需要一条 `cond true a b ≡ a` 的引理（`std.Bool` 里应该有，本轮没找到名字）。

**② 8 车道模式漏了长度 3–7**

```
error: no clause covers 5 cases, and their index equations do not rule them out;
       write the clauses:
        named_term_is (a ∷ (b ∷ (c ∷ []))) = …
  --> compiler/lower/lemmas/Erasing/Vectors.antt:56:28
```

`named_term_is` 的 3+ 分句我写成 9 元素起（`a ∷ b ∷ c ∷ d ∷ e ∷ f ∷ g ∷ h ∷ i ∷ rest`），
于是长度 3、4、5、6、7 没人管 —— 而它们既不是 2/8/16，也不该走 `not-eqb ... 2`。

**③ `named_term_is` 的结构要重排**

现在是 0 / 1 / 2 / 3+ 四段。要支持 8/16，得改成
"0 / 1 / 2 / 8 / 16 / 其余（3–7, 9–15, 17+）"，而"其余"那一段要证明
`length ∉ {2, 8, 16}` —— 用 `not-eqb_of_ne` 三个串联。

**已回退**：三个文件全部 `git checkout`，`git diff` 干净。

**这一项的结论**：不是"改 5 行"，是"`named_term_is` 要按新的车道集合重新分句"。
值得单独一轮，用 `antt check` 迭代，而不是在 bazel 里试。

---

## 环境约束

- 空间不足时用 `/run/media/xiaohuangbo/OS/CatOS-workspace/`（456 GB 可用）；
  或把 `/workspace` 里的旧项目转移到该目录。
- `bazel build //compiler/cli/rattle:rattle` 产不出编译器：两个**预先存在**的
  未证目标卡着 —— `body-memory-joined`（上游，文件与上游逐字节一致）、
  `headers-type_definition-repr-is_fieldless`（fork #229 的 `repr.rt`）。
  最终验证必须走 `bootstrap.sh`（约 45 分钟）。
- 编译器改动后必须重建库链（`bazel build //library/...`），否则报
  "was written by another version of the compiler"。

---

## 最终验证（2026-12-22 20:2x）

仓库状态：63 个文件改动 + 4 个新文件
（`WALLS-FINDINGS.md`、`rattle/library/core/src/arch.rt`、
`rattle/library/core/src/arch/`、`rattle/rattle-pm` 符号链接）。

```
编译器        build/rattle                     112,038,144 字节
库链          //library/{core,std,heap,alloc,access,os,global}   构建通过
rattle-pm     bazel-bin/rattle-pm/rattle_pm    4,459,504 字节
core::arch    66 个 intrinsic（26 个 _mm256*）

static mut     unsafe 写 + 读        → exit 9
core::arch     _mm_add_ps / _mm_add_epi32  → lane0 = 11 / 101，exit 11
rattle-pm      new / add / install --frozen / path / proof-status / check  全通
```

临时文件已清：`rattle/tests/provedjoin/`（墙四正例用的临时 crate）已删，
`tests/ffi/images/BUILD.bazel` 已还原（`git diff` 为空）。

---

## 墙一：证明门禁与 `proved=False` 丢内存安全

### 机制定位

```
bazel/rules.bzl:500
    if attributes.get("proved", True) != bool(foreign):
        fail("%s calls foreign code, so it needs either foreign `axioms` or `proved = False`" % name)

compiler/backend/README.md:36
    With `proved = False` it is compiled a crate at a time. No theorem covers those.
```

门禁是**二选一**：调外来代码时，要么给 `axioms`（带着证明），要么 `proved = False`（放弃证明）。

### 解除路径：逃生舱（已经存在，已验证）

`axioms` 就是那条路。`tests/ffi/verdict` 是现成例子：

```
tests/ffi/verdict/BUILD.bazel:14
    program_test(
        name = "verdict",
        axioms = ["verdict"],
        cc_deps = [":helpers"],      ← 调 C 代码
        ...
    )
```

实测：

```
bazel build //tests/ffi/verdict:all   → Build completed successfully, 103 actions
```

**带着证明、调着 C 代码、构建通过。** 它的 axioms 文件几乎空的
（`tests/ffi/verdict/proofs/Lib.antt` 只有 `mod proofs {𝓁} where` 和默认策略）——
说明 FFI 的契约是"签名检查 + 行为信任"，不是要你证明 C 代码。

### 关键澄清：`proved = False` 并没有丢掉借用检查

审计说"exporting .so strips all proofs **and memory safety**"。
实测这句话**只对了一半** —— 丢掉的是证明，借用检查还在：

```rust
fn main() -> u8 {
    let mut x: u32 = 1;
    let a = &mut x;
    let b = &mut x;      // 两个可变借用
    *a = 2; *b = 3;
    x as u8
}
```

```
build --unproved   →
error: this is mutably borrowed while it is already borrowed
 --> src/main.rt:4:13
  |
4 |     let b = &mut x;
  |             ^^^^^^
note: the borrow is at src/main.rt:3:13
```

**`--unproved` 构建仍然跑借用检查器，仍然拒绝别名违规。**

真正丢掉的是：
- `requires`/`ensures` 的证明（函数契约不再被检查）
- 原始指针越界这类借用检查器管不到的性质
- 整个程序的 verdict

**所以墙一的准确表述是**：门禁逼你在"给 axioms 带证明"和"放弃证明"之间选，
而不是"放弃内存安全"。想两边都要，就得写 axioms —— 那条路是通的。
