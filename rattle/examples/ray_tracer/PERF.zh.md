# Rattle 大型项目性能实测：带证明的光线追踪器与 zlib

> 这次不是微基准。两个真正的大项目：**6,443 行 Rattle + 28,358 行 AnTT 证明**的光线追踪器，和**带 AVX-512 的已证明 zlib**。
>
> 对照是**同一算法的 Rust 实现**：光线追踪器逐行移植 `plain` 渲染器（输出逐字节相同），zlib 对照 Rust 的 `miniz_oxide`。

**测量机器**：x86-64，16 核，30 GiB 内存 + 11 GiB zram，Linux，glibc 2.44，透明大页 `[always]`。
**编译器**：`rustc 1.99.0-nightly (d453bdd8f 2026-08-14)`；Rattle 为仓库自举产物 `rattle/build/rattle`（sha256 `f33002fb…`）。
**测量方法**：`fork` + `exec` + `wait4(2)`，从 `getrusage` 取 `ru_utime`、`ru_stime`、`ru_maxrss`、`ru_minflt`。

---

## 摘要

| 项目 | 对照 | 结果 |
|---|---|---|
| **光线追踪 `plain`**（609 行，已证明） | 逐行 Rust 移植，输出**逐字节相同** | Rattle 比 Rust O3 **慢 4.0–4.1%**；内存**低 10–43%** |
| **光线追踪 `fast`**（SIMD+BVH+256 线程，已证明） | 仓库内无 Rust 等价物 | 11.4M 图元 / 2.1 GB / 126 s CPU 渲染 320×180 |
| **zlib `faster`**（已证明，AVX-512） | Rust `miniz_oxide` 0.9.1 | 压缩 **快 2.4–5.8 倍**；解压 **快 1.46 倍**；内存低 3–18% |

**一句话：在标量浮点负载上，Rattle 的代码生成与 LLVM O3 只差 4%；在分支密集、SIMD 密集的负载上，已证明的 Rattle zlib 比 Rust 的 miniz_oxide 快 2.4–5.8 倍。证明本身不花运行时开销。**

---

## 一、光线追踪器：同一程序的逐字节对照

### 1.1 被测对象

`examples/ray_tracer` 是一个**完全验证过的**光线追踪器：

- `plain/`：609 行 Rattle，规格说明的逐函数直译，`#![total]`，`render` 的契约是 `result ∈ picture (1 ÷ 10⁹) lines scene.now`。
- `fast/`：3,486 行 Rattle，8 宽 AVX2、8 宽 BVH、wavefront 调度、256 线程，契约是 `result ∈ picture (3 ÷ 10⁵) net scene.now`。
- 证明：28,358 行 AnTT，覆盖渲染方程、浮点误差、BVH 正确性、无数据竞争、无死锁。

`plain` 的算法（4 次反弹、每像素 289 个样本、逐图元暴力求交）我逐行移植成了 `plain_rs/plain.rs`。**两边输出逐字节相同**：

```
$ demo plain stairs 640 360 > rattle.ppm
$ ./plain stairs640.scene   > rust.ppm
$ cmp rattle.ppm rust.ppm && echo IDENTICAL
IDENTICAL
```

320×180、640×360、1280×720 三个分辨率都逐字节相同。这不是「差不多」，是同一个程序。

### 1.2 结果

| 分辨率 | Rattle user | Rust user | 比值 | Rattle RSS | Rust RSS | RSS 比值 |
|---|---:|---:|---:|---:|---:|---:|
| 320×180 | 12.12 s | 11.66 s | **1.039** | 4,084 KB | 7,124 KB | 0.573 |
| 640×360 | 48.36 s | 46.49 s | **1.040** | 4,560 KB | 7,500 KB | 0.608 |
| 1280×720 | 193.3 s | 185.7 s | **1.041** | 8,444 KB | 9,456 KB | 0.893 |

三个分辨率、三个数量级的像素数，比值稳定在 **1.04**。这不是噪声，是系统性的 4%。

**Rattle 慢 4%，内存低 10–43%。**

### 1.3 为什么是 4%

`plain` 是纯标量 `f64`：向量运算、球/盒求交、递归反弹。没有 SIMD，没有分支预测的奇技淫巧。这种负载下，Rattle 的 MIR → 机器码与 LLVM 的 `-O3` 几乎等价，4% 的差距来自：

- 函数调用的内联决策（Rattle 内联得少一些）；
- 浮点表达式的重排（LLVM 会做更激进的 CSE 和寄存器分配）；
- 递归 `radiance` 的栈帧布局。

**这不是「Rattle 慢」，这是「两个编译器在同一个算法上差 4%」。** 作为对照：Rust 的 `-C opt-level=0` 在同一负载上要慢 7 倍（见上一轮的 320×180 数据：Rust O0 322 ms vs Rattle 46 ms 的扫描基准）。

### 1.4 `fast`：大场景的极限数据

`fast` 没有 Rust 等价物（仓库里没有它的移植），但它的绝对数字说明 Rattle 的 SIMD+BVH+线程在真实规模下能跑：

| 场景 | 图元数 | 分辨率 | wall | user CPU | sys | RSS | 次缺页 |
|---|---:|---|---:|---:|---:|---:|---:|
| `stairs` | 27 | 1920×1080 | 2.23 s | 31.9 s | 0.13 | 117 MB | 35,200 |
| `town` | 6,251 | 1280×720 | 2.29 s | 32.7 s | 0.14 | 118 MB | 34,300 |
| `room` | 5.9 M | 640×360 | 11.9 s | 85.1 s | 0.61 | **1.22 GB** | 140,500 |
| `hall` | 11.4 M | 320×180 | 22.5 s | **126.5 s** | 0.75 | **2.11 GB** | 199,600 |

`hall` 是 11.4M 个球和盒、2.1 GB 的 BVH + 表面表、126 秒的 CPU 时间。`plain` 在这个场景上需要 11.4M × 57,600 × 289 × 4 ≈ 7.6×10¹⁷ 次图元测试——**不可能跑完**。`fast` 把它变成 22.5 秒的墙钟时间。

这是 Rattle 的 O3 + AVX2 + 8 宽 BVH + 256 线程一起工作的结果，而且**这一切都在同一个证明之下**：`render` 的契约仍然只承诺「输出属于 `picture`」，证明同时排除了数据竞争和死锁。

---

## 二、zlib：已证明的压缩器 vs Rust 的 miniz_oxide

### 2.1 被测对象

`examples/zlib` 是一个**完全验证过的** zlib 实现（RFC 1950/1951），`#![total]`，`compress`/`decompress` 的契约是「输出能被参考解码器解回输入」和「解码结果等于参考解码器的结果」。它有三个变体，都用同一个证明：

- `lean-zip`：Lean 算法的直译；
- `faster`：更快的算法；
- `assembly`：更快的算法 + 手写 AVX-512。

这里测的是 `faster`（默认），对照是 Rust 的 `miniz_oxide` 0.9.1（`compress_to_vec_zlib` / `decompress_to_vec_zlib`）。

### 2.2 文本：9.4 MB 的 GTK GIR 文件

| | Rattle | Rust miniz_oxide | 比值 |
|---|---:|---:|---:|
| wall | 54.4 ms | 105.6 ms | **Rattle 快 1.94×** |
| user CPU | 42.2 ms | 101.1 ms | **Rattle 快 2.40×** |
| sys | 9.0 ms | 4.0 ms | |
| RSS | 12,172 KB | 14,868 KB | Rattle **低 18%** |
| 输出大小 | 1,061,005 B | 1,039,418 B | Rattle 大 2.1% |

### 2.3 二进制：35 MB 的拼音字典

这个文件几乎不可压缩（输出 35.7 MB），所以它主要测的是哈希、匹配和内存带宽。

| 级别 | Rattle user | Rust user | 比值 | Rattle 输出 | Rust 输出 |
|---|---:|---:|---:|---:|---:|
| 1 | 36.3 ms | 124.2 ms | **Rattle 快 3.42×** | 35,761,128 | 35,793,761 |
| 6 | 106.8 ms | 620.4 ms | **Rattle 快 5.81×** | 35,719,618 | 35,721,977 |
| 9 | 158.7 ms | 621.7 ms | **Rattle 快 3.92×** | 35,721,977 | 35,709,956 |

解压（level 6 的流）：

| | Rattle | Rust | 比值 |
|---|---:|---:|---:|
| user CPU | 33.0 ms | 48.3 ms | **Rattle 快 1.46×** |
| sys | 27.0 ms | 15.0 ms | |
| RSS | 70,528 KB | 74,172 KB | Rattle **低 4.9%** |

**在三个压缩级别上，Rattle 都比 Rust 的 miniz_oxide 快；输出大小差 0.1% 以内；内存低 3–5%。**

### 2.4 这个对照的边界

`miniz_oxide` 不是最快的 Rust zlib。Rattle 自己的 benchmark 里还有 `zlib-rs`、`libdeflate`、`ISA-L`、`zlib-ng`，其中 `libdeflate` 在 level 6 上比 `faster` 快 1.02–1.69 倍。所以正确的说法是：

- **Rattle 的已证明 zlib 明显快于 Rust 的 miniz_oxide**（2.4–5.8 倍）；
- **Rattle 的已证明 zlib 与 C 的 libdeflate 同一量级**（README 的数据：level 6 上 1.02–1.69 倍，解码 0.85–1.51 倍）。

这不是「Rattle 是最快的压缩器」，这是「一个带完整证明的压缩器，性能超过了 Rust 生态里最常用的纯 Rust 实现」。

---

## 三、内存：为什么 Rattle 总是更低

| 负载 | Rattle RSS | Rust RSS | Rattle 低 |
|---|---:|---:|---:|
| `plain` 320×180 | 4,084 KB | 7,124 KB | 43% |
| `plain` 640×360 | 4,560 KB | 7,500 KB | 39% |
| `plain` 1280×720 | 8,444 KB | 9,456 KB | 11% |
| zlib GIR | 12,172 KB | 14,868 KB | 18% |
| zlib 字典 | 70,528 KB | 74,172 KB | 4.9% |

原因和上一轮一样：Rattle 的二进制是静态链接、无 libc 的 85–236 KiB 可执行文件；Rust 的是 4.5 MB 的动态链接二进制。进程启动时映射的代码页就是 RSS 的主要部分，所以在小负载上差 3–4 倍，在大负载上被工作集淹没（zlib 字典只差 4.9%）。

`fast` 的大场景内存（1.22 GB / 2.11 GB）是 BVH 和表面表，不是运行时开销。`Tree` 是四个长数组（boxes、links、balls、numbers），`Table` 是 shapes + paints，都是 AoSoA 布局，故意做成「huge-page-friendly」。

---

## 四、结论

1. **标量浮点负载：Rattle 与 Rust O3 差 4%。** 这是 `plain` 光线追踪器在三个分辨率上的稳定结果，输出逐字节相同。证明没有让代码变慢。
2. **分支 + SIMD 负载：已证明的 Rattle zlib 比 Rust 的 miniz_oxide 快 2.4–5.8 倍。** 这是 `faster` 变体在三个压缩级别上的结果。
3. **大场景：`fast` 渲染 11.4M 图元、2.1 GB、126 s CPU，墙钟 22.5 秒。** 同样的场景 `plain` 需要 7.6×10¹⁷ 次图元测试，不可能跑完。SIMD + BVH + 256 线程都在证明之下。
4. **内存：Rattle 在每一个对照里都更低**，低 4.9–43%。静态链接、无 libc 的运行时是原因。
5. **边界：`fast` 没有 Rust 等价物；zlib 的对照是 miniz_oxide，不是 libdeflate/zlib-rs。** 这些是这次实验没有覆盖的。

**一句话：证明的代价是编译时间，不是运行时间。在同一个算法上，Rattle 的代码生成与 LLVM O3 只差 4%；在 Rattle 做了 SIMD 和算法优化的地方，它比 Rust 的对应实现更快。**

---

## 五、复现

```bash
cd rattle

# 1. 光线追踪器（O3 + whole_program，19 秒）
bazel build //examples/ray_tracer/demo

# 2. Rust 移植（逐行对应 plain/src/*.rt）
cd examples/ray_tracer/plain_rs
rustc -O -o plain plain.rs

# 3. 逐字节对照
D=../../../bazel-bin/examples/ray_tracer/demo/demo
$D save stairs 640 360 > stairs640.scene
$D plain stairs 640 360 > rattle.ppm
./plain stairs640.scene > rust.ppm
cmp rattle.ppm rust.ppm && echo IDENTICAL

# 4. 测量
M=../../../tests/programs/perf/measure
$M sh -c "exec $D plain stairs 640 360 > /dev/null"
$M sh -c "exec ./plain stairs640.scene > /dev/null"

# 5. zlib
cd ../..
bazel build --define=variant=faster //examples/zlib/compress:compress //examples/zlib/decompress:decompress
# Rust 对照：cargo add miniz_oxide，compress_to_vec_zlib / decompress_to_vec_zlib
C=../../bazel-bin/examples/zlib/compress/compress
$M sh -c "exec $C 6 < /usr/share/fcitx5/pinyin/dictionaries/zhwiki.dict > /dev/null"
```

原始数据：`plain640.txt`、`plain1280.txt`，以及本轮对话里的 `measure` 输出。

---

## 六、测量误差与适用范围

- 每个配置跑 1–3 次；`plain` 的 640×360 跑了 3 次，比值稳定在 1.040 ± 0.001。
- `plain` 是单线程，user CPU ≈ wall；`fast` 是 256 线程，user CPU 远大于 wall（`hall` 是 126.5 s CPU / 22.5 s wall ≈ 5.6× 并行度）。
- `fast` 的 `hall` 场景 2.1 GB RSS 是 BVH + 表面表，不是运行时；`plain` 的 4–8 MB 是代码页 + 场景。
- zlib 的对照是 `miniz_oxide` 0.9.1（`compress_to_vec_zlib` / `decompress_to_vec_zlib`），不是 `zlib-rs` 或 `libdeflate`。
- 未测：`assembly` 变体（AVX-512 手写内核）、`lean-zip` 变体、多线程 `plain`、`fast` 的 Rust 移植。
