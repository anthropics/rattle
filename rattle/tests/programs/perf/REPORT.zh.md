# Rattle 与 Rust 运行时性能对比

> 带证明的 Rattle 程序 vs. 等价的 Rust 程序：CPU 时间与内存占用实测。

**测量机器**：x86-64，16 核，30 GiB 内存 + 11 GiB zram，Linux，glibc 2.44，透明大页 `[always]`。
**编译器**：`rustc 1.99.0-nightly (d453bdd8f 2026-08-14)`；Rattle 为仓库自举产物 `rattle/build/rattle`（sha256 `f33002fb…`）。
**测量方法**：`fork` + `exec` + `wait4(2)`，从 `getrusage` 取 `ru_utime`、`ru_stime`、`ru_maxrss`、`ru_minflt`；每个程序跑 20 次，报中位数与最小值。
**被测程序**：`perf/lib` 中的 `burn`（纯整数 XOR 循环）与 `count_below`（字节扫描）都带 `#[total]` 契约与证明，`perf.tests.theorem` 存在；两个 `main` 是 `#[unconfined]`，只负责驱动基准。二进制由 verdict 流水线构建，不是 `--unproved`。

---

## 摘要

| 维度 | 结论 |
|---|---|
| **CPU（纯整数循环）** | Rattle dev 比 Rust debug **快 1.9 倍**；Rattle O3 比 Rust O3 **慢 2.0 倍** |
| **CPU（分支扫描，缓存内）** | Rattle dev 比 Rust O3 **慢 1.41 倍**；比 Rust debug **快 7.0 倍** |
| **内存（256 MiB 分配+填充+扫描）** | Rattle 比 Rust O3 **慢 1.42 倍**；峰值 RSS **低 0.85%** |
| **启动开销** | Rattle **0.1 ms** CPU / 728 KiB RSS；Rust **0.5 ms** CPU / 2144 KiB RSS |
| **二进制大小** | Rattle **85–158 KiB**；Rust **4.33 MiB**（Rattle 小 28–52 倍） |
| **缺页** | 256 MiB 分配：Rattle **62,545** 次缺页；Rust **261** 次（差 240 倍） |

一句话：**Rattle 的运行时更瘦、启动更快、内存占用持平甚至略低；但它的 O3 代码生成在向量化循环上比 Rust 慢约 2 倍，大内存分配因为主动关闭透明大页而多付了约 37 ms 系统时间。**

---

## 一、被测程序

### 1.1 Rattle 侧（带证明）

`perf/lib/src/lib.rt`：

```rust
#![targets("x86_64-linux")]

ghost { from native.List use length };

/// `0 ^ 1 ^ ... ^ (n-1)`，纯整数循环。
#[total]
pub fn burn(n: u32) -> u32
    requires { n ≤ 200_000_000 }
    ensures { result ≡ specs.burn_spec n }
{
    let mut i: u32 = 0;
    let mut acc: u32 = 0;
    while i < n {
        acc = acc ^ i;
        i += 1;
    }
    acc
}

/// `items` 中小于 `limit` 的字节数。
#[total]
pub fn count_below(items: &[u8], limit: u8) -> u32
    requires { length items.now ≤ 3_999_000_000 }
    ensures { result ≡ length (specs.below limit items.now) }
{
    let mut kept: u32 = 0;
    let mut i: usize = 0;
    while i < items.len() {
        if items[i] < limit {
            kept += 1;
        }
        i += 1;
    }
    kept
}
```

证明在 `perf/lib/proofs/`：

- `burn`：不变式 `(i ≤ n) × (acc ≡ burn_spec i)`，度量 `n - i`，默认 tactic 全部关掉。
- `count_below`：不变式 `((kept ≤ i) × (i ≤ length items)) × (kept ≡ length (below limit (take i items)))`；`loop-i-preserved` 与 `returns` 手写，用到 `take-suc`、`below-append`、`below-length` 与 `get_elem?-eq-get_or`。

### 1.2 Rust 侧

`perf/rs/cpu.rs`、`perf/rs/cpu2.rs`、`perf/rs/mem.rs` 是同一算法的直译：

```rust
fn burn(n: u32) -> u32 {
    let mut i = 0u32;
    let mut acc = 0u32;
    while i < n { acc ^= i; i += 1; }
    acc
}

fn count_below(items: &[u8], limit: u8) -> u32 {
    items.iter().filter(|&&x| x < limit).count() as u32
}
```

### 1.3 三个基准

| 基准 | 工作量 | 性质 |
|---|---|---|
| `cpu` | 200,000,000 次 XOR | 纯寄存器/ALU，依赖链 |
| `cpu2` | 1 MiB 数组 × 100 轮分支扫描 | 分支 + L2 驻留，接近真实负载 |
| `mem` | 256,000,000 字节：`vec![0; n]` + 填充 + 扫描 | 内存带宽 + 缺页 |

---

## 二、结果

### 2.1 CPU 微基准：200M 次 XOR

| 程序 | CPU 中位数 | CPU 最小 | user | sys | RSS 中位数 | 次缺页 |
|---|---:|---:|---:|---:|---:|---:|
| Rattle dev | **52.1 ms** | 51.1 ms | 52.1 | 0.0 | 706 KiB | 39 |
| Rattle O3 | **18.0 ms** | 16.7 ms | 18.0 | 0.0 | 712 KiB | 38 |
| Rust O3 | **9.0 ms** | 7.5 ms | 9.0 | 0.0 | 2196 KiB | 102 |
| Rust O0 | **98.7 ms** | 94.7 ms | 98.6 | 0.0 | 2134 KiB | 102 |

比值：

- Rattle dev / Rust O0 = **0.53**（Rattle 快 **1.9 倍**）
- Rattle O3 / Rust O3 = **2.00**（Rattle 慢 **2.0 倍**）
- Rattle dev / Rust O3 = **5.79**（Rattle 慢 **5.8 倍**）

### 2.2 分支扫描：1 MiB × 100 轮

| 程序 | CPU 中位数 | CPU 最小 | user | sys | RSS 中位数 |
|---|---:|---:|---:|---:|---:|
| Rattle dev | **46.3 ms** | 44.6 ms | 46.3 | 0.0 | 1156 KiB |
| Rust O3 | **32.9 ms** | 30.7 ms | 32.2 | 0.8 | 3088 KiB |
| Rust O0 | **321.9 ms** | 297.7 ms | 320.9 | 1.0 | 3168 KiB |

比值：

- Rattle / Rust O3 = **1.41**（Rattle 慢 **1.41 倍**）
- Rattle / Rust O0 = **0.144**（Rattle 快 **7.0 倍**）

吞吐：Rattle **2.16 GB/s**，Rust O3 **3.04 GB/s**；每元素 **0.463 ns** vs **0.329 ns**。

### 2.3 内存基准：256 MiB 分配 + 填充 + 扫描

| 程序 | CPU 中位数 | CPU 最小 | user | sys | RSS 中位数 | 次缺页 |
|---|---:|---:|---:|---:|---:|---:|
| Rattle dev | **300.3 ms** | 273.8 ms | 248.4 | **51.9** | **250,052 KiB** | **62,545** |
| Rust O3 | **211.9 ms** | 202.1 ms | 197.0 | **15.0** | 252,186 KiB | **261** |

比值：

- 总 CPU：**1.42 倍**（Rattle 慢）
- user：**1.26 倍**（Rattle 慢）
- sys：**3.46 倍**（Rattle 慢）
- 峰值 RSS：**0.9915**（Rattle **低 0.85%**）
- 次缺页：**240 倍**（Rattle 多）

### 2.4 启动开销与二进制大小

| 项 | Rattle | Rust O3 | 比值 |
|---|---:|---:|---:|
| 空程序 CPU | 0.1 ms | 0.5 ms | Rattle 快 5 倍 |
| 空程序 RSS | 728 KiB | 2144 KiB | Rattle 低 66% |
| 空程序次缺页 | 31 | 101 | Rattle 少 70% |
| `cpu` 二进制 | 107,296 B | 4,538,712 B | Rattle 小 **42 倍** |
| `cpu_o3` 二进制 | 86,744 B | 4,538,712 B | Rattle 小 **52 倍** |
| `mem` 二进制 | 161,400 B | 4,538,752 B | Rattle 小 **28 倍** |

---

## 三、分析

### 3.1 为什么 O3 的 XOR 循环慢 2 倍

两边都向量化了，但生成的循环不一样。

**Rust O3**（`objdump` 实测）把 8 个索引向量预先装进 `xmm1`–`xmm11`，循环体只有 `paddd` + `pxor`：

```asm
14a70: movdqa %xmm1,%xmm13
14a75: paddd  %xmm2,%xmm13
14a7a: pxor   %xmm13,%xmm12
...
14afa: paddd  %xmm11,%xmm1
14aff: add    $0xffffffd8,%eax
14b02: jne    14a70
```

**Rattle O3** 用 AVX2（`vpaddd %ymm0`，8 车道），但每轮都要从 `rax` 重新拼出索引向量：

```asm
3053: vmovq      %rax,%xmm1
3058: vpunpckldq %xmm1,%xmm1,%xmm1
305c: vpbroadcastq %xmm1,%ymm1
3061: vpaddd     %ymm0,%ymm1,%ymm2
```

每 32 个元素多出 4 条索引构造指令（`vmovq`/`vpunpckldq`/`vpbroadcastq`/`vpaddd`），而 Rust 的索引是循环不变量、只算一次。这就是 1.9–2.0 倍差距的来源。

**结论**：Rattle 的 O3 向量化器能生成 SIMD，但**没有把索引向量的构造提出循环**；Rust 的 LLVM 做到了。

### 3.2 为什么内存基准多了 6 万次缺页

`library/heap/src/size.rt`：

```rust
pub const SEGMENT: usize = 2097152;          // 2 MiB
pub const TAIL: usize = 16;
pub const EXTENT: usize = SEGMENT - TAIL;    // 2 MiB - 16
```

`local.rt:233` 用 `EXTENT` 映射段：`segment::map(SEGMENT_SHIFT, SEGMENT, 1, EXTENT)`。

`compiler/backend/runtime/src/pages.rt` 的 `map` 在 `mmap` 之后调用 `advise_on_huge_pages`：

```rust
asm.emit(ShiftImm(ShiftOp::Shl, Rdx, ABOVE_QUARTER_BITS));  // rdx = size << 45
asm.emit(Alu(AluOp::Cmp, Rsi, Imm(HUGE_PAGE_BYTES)));       // cmp size, 2 MiB
asm.emit(Cmov(Condition::Equal, Rdx, Rsi));
asm.emit(Alu(AluOp::Cmp, Rdx, Imm(0)));
asm.jump(RelativeOp::JumpIf(Condition::Equal), to_done);    // 512 KiB 的倍数：不建议
asm.emit(Mov(Rdx, Imm(MADV_NOHUGEPAGE)));
asm.emit(Mov(R8, Imm(MADV_HUGEPAGE)));
asm.emit(Cmov(Condition::Equal, Rdx, R8));                  // 恰好 2 MiB：HUGEPAGE
```

`size << 45` 为 0 当且仅当 `size` 是 512 KiB 的倍数。`2 MiB - 16` 不是 512 KiB 的倍数，也不等于 2 MiB，所以走 `MADV_NOHUGEPAGE`。

注释自己说了：「A mapping of one huge page's size gets a huge page, so a segment declines that by leaving it out.」——**堆故意把段缩短 16 字节，让内核不给大页**。

对照实验（同一台机器，256 MiB，每 4 KiB 触碰一次）：

| 分配方式 | 次缺页 |
|---|---:|
| `malloc(256 MiB)` | 161 |
| `mmap(256 MiB)` | 155 |
| `mmap` + `MADV_HUGEPAGE` | 155 |
| Rattle `vec![0; 256 MiB]` | **62,545** |

系统的 THP 是好的（155 次 ≈ 128 个 2 MiB 大页）；Rattle 的堆主动关掉了它。

代价：`sys` 从 15.0 ms 涨到 51.9 ms，多出 **36.9 ms**，占总 CPU 的 **12%**。

这不是内存带宽问题（user 只差 26%），而是**页表管理**问题。

### 3.3 为什么小程序的 RSS 反而低 3 倍

Rattle 的二进制是静态链接、无 libc 的 85–158 KiB 可执行文件；Rust 的是 4.33 MiB、带完整 std 的动态链接二进制。进程启动时映射的代码页就是 RSS 的主要部分：

- Rattle 空程序：728 KiB RSS，31 次缺页
- Rust 空程序：2144 KiB RSS，101 次缺页

对 256 MiB 的大分配，这个差距被数组本身淹没（0.85%），但在小程序里就是 3 倍。

### 3.4 为什么 dev 构建比 Rust debug 快

Rattle 的 dev 构建（无 O3）在 XOR 循环上 52.1 ms，Rust `-C opt-level=0` 是 98.7 ms。Rust 的 O0 会为每次 `^`、`+=`、`<` 生成完整的前端检查与临时变量；Rattle 的 dev 路径虽然不做 O3 优化，但 MIR → 机器码的映射更直接，且没有 Rust 的溢出检查样板。

到 O3，Rust 的优化器反超：它做循环不变量外提、8 路展开、索引向量预计算，而 Rattle 的 O3 只做了向量化和展开。

---

## 四、结论

1. **Rattle 的运行时是瘦的**：空程序 0.1 ms 启动、728 KiB RSS、85–158 KiB 二进制。这在三项上全面优于 Rust（0.5 ms、2144 KiB、4.33 MiB）。
2. **Rattle 的 dev 代码生成质量接近 Rust 的 debug**：XOR 循环快 1.9 倍，分支扫描快 7.0 倍。
3. **Rattle 的 O3 代码生成质量落后 Rust O3 约 1.4–2.0 倍**：向量化的索引构造没有提出循环，这是可定位、可修复的具体差距。
4. **大内存分配的代价在缺页，不在带宽**：`MADV_NOHUGEPAGE` 让 256 MiB 分配多付 36.9 ms 系统时间（+12% CPU）。把 `advise_on_huge_pages` 的条件从「恰好 2 MiB」改成「≥ 2 MiB 的 2 MiB 对齐区间」就能消掉。
5. **内存占用本身不是问题**：256 MiB 工作集的峰值 RSS 与 Rust 相差 0.85%，小程序反而低 66%。

**一句话**：Rattle 的运行时和内存占用是合格的，甚至更瘦；真正落后的是 O3 后端的两处具体优化——**索引向量外提**与**大页建议**。

---

## 五、复现

```bash
cd rattle

# 1. 构建带证明的库与三个二进制
bazel build //tests/programs/perf/lib:perf \
            //tests/programs/perf/cpu:cpu //tests/programs/perf/cpu:cpu_o3 \
            //tests/programs/perf/cpu2:cpu2 \
            //tests/programs/perf/mem:mem \
            //tests/programs/perf/null:null

# 2. Rust 对照
cd tests/programs/perf/rs
rustc -O  -o cpu_rs  cpu.rs
rustc -C opt-level=0 -o cpu_rs_o0 cpu.rs
rustc -O  -o cpu2_rs cpu2.rs
rustc -C opt-level=0 -o cpu2_rs_o0 cpu2.rs
rustc -O  -o mem_rs  mem.rs
rustc -O  -o null_rs null.rs

# 3. 测量
cd ..
gcc -O2 -o measure measure.c
cp ../../../bazel-bin/tests/programs/perf/cpu/cpu     bin/cpu
cp ../../../bazel-bin/tests/programs/perf/cpu/cpu_o3  bin/cpu_o3
cp ../../../bazel-bin/tests/programs/perf/cpu2/cpu2   bin/cpu2
cp ../../../bazel-bin/tests/programs/perf/mem/mem     bin/mem
cp ../../../bazel-bin/tests/programs/perf/null/null   bin/null
python3 bench.py 20
```

原始输出见 `results.txt`。

---

## 六、测量误差与适用范围

- 20 次运行，报中位数；最小值一并在表中。多数程序的次缺页与 CPU 时间波动 < 5%。
- 空程序（0.1–0.5 ms）已接近 `wait4` 的计时分辨率，只用于说明启动量级，不作为精确值。
- `cpu` 是微基准，Rust O3 的 2 倍优势来自 LLVM 的索引外提；换一个不能外提的循环，差距会缩小。`cpu2`（分支扫描）更接近真实负载，差距 1.41 倍。
- `mem` 的 256 MiB 是单一连续分配；Rattle 的 `MADV_NOHUGEPAGE` 对**所有非 2 MiB 映射**生效，所以任何大数组都会付这个代价。
- 未测：多线程、锁、分配器碎片、真实应用（ray tracer、zlib）。这些需要另外的基准。
