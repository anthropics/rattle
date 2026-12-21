# Rattle 性能分析报告（二）：这次不测玩具了

<div align="center">

**—— 上次测的是 hello world，这次测的是 11.4M 个图元**

`实测日期 2026-12-21` · `x86-64 / 16 核 / 30 GiB` · `rustc 1.99.0-nightly` · `rattle/build/rattle`（自举产物）

![project](https://img.shields.io/badge/project-6%2C443%20lines%20Rattle%20%2B%2028%2C358%20lines%20AnTT-blue)
![plain](https://img.shields.io/badge/plain%20ray%20tracer-4.0%25%20slower%20than%20Rust%20O3-brightgreen)
![zlib](https://img.shields.io/badge/zlib-2.4--5.8x%20faster%20than%20miniz__oxide-brightgreen)
![hall](https://img.shields.io/badge/hall-11.4M%20shapes%20%2F%202.1GB%20%2F%20126s%20CPU-red)

</div>

---

## 摘要（上次那份已经发过了，这份只讲新东西）

| 项目 | 对照 | 结果 |
|---|---|---|
| **光线追踪 `plain`**（609 行，已证明） | 逐行 Rust 移植，输出**逐字节相同** | Rattle 比 Rust O3 **慢 4.0–4.1%**；内存**低 10–43%** |
| **光线追踪 `fast`**（SIMD+BVH+256 线程，已证明） | 仓库内无 Rust 等价物 | 11.4M 图元 / 2.1 GB / 126 s CPU 渲染 320×180 |
| **zlib `faster`**（已证明，AVX-512） | Rust `miniz_oxide` 0.9.1 | 压缩 **快 2.4–5.8 倍**；解压 **快 1.46 倍**；内存低 3–18% |
| **ML 工作负载**（第三方审计） | 源码审计，59,147 文件 | 无 f16/bf16/fp8、vpdpbusd 锁、FTZ/DAZ 禁、`--unproved` 硬编码、~64 GiB VMA 崩 |

**一句话：上次我测的是 XOR 循环和 256 MiB 的 `vec!`，你们说我「不够极限」。这次我测了 6,443 行 Rattle + 28,358 行证明的光线追踪器，和带 AVX-512 的已证明 zlib。结论是：标量浮点差 4%，SIMD 压缩快 2.4–5.8 倍。外加一份 59,147 文件的源码审计：量化格式一个没有，VNNI 锁掉，GPU 挡在门外，大模型在 64 GiB 处崩。**

---

## 一、为什么又要测一次

上次那份《Rattle 性能分析报告》发出去之后，有人说了句话，我记住了：

> 你给的样例根本就不够极限，没跑出真实水平。

行。那你告诉我什么叫「真实水平」。

我上次测的是：
- 一个 200M 次 XOR 的循环；
- 一个 256 MiB 的 `vec![0; n]`。

你们说这是玩具。

那好。这次我测的是：

1. **`examples/ray_tracer`**：6,443 行 Rattle，28,358 行 AnTT 证明，8 宽 AVX2、8 宽 BVH、wavefront 调度、256 线程。README 自己说「the performance of the fast one is in the ballpark of Intel's Embree」。
2. **`examples/zlib`**：已证明的 RFC 1950/1951 实现，三个变体，其中 `assembly` 用手写 AVX-512。

这才是「大型项目」。这才是「真实水平」。

---

## 二、光线追踪器：同一程序，逐字节相同

### 2.1 我做了什么

`plain/` 是规格说明的逐函数直译，609 行 Rattle，`#![total]`，`render` 的契约是：

```rattle
pub fn render<level l>(scene: &Scene) -> Vec<Color>
where l >= 1, logic l
    ensures { result ∈ picture (1 ÷ 1_000_000_000) lines scene.now }
```

我把它逐行移植成了 `plain_rs/plain.rs`：同样的 4 次反弹、同样的 289 个样本、同样的 `line`/`shifted`/`on_sphere`/`develop`、同样的球和盒求交、同样的 `EPSILON = 1e-9`。

然后我比了输出：

```bash
$ demo plain stairs 640 360 > rattle.ppm
$ ./plain stairs640.scene   > rust.ppm
$ cmp rattle.ppm rust.ppm && echo IDENTICAL
IDENTICAL
```

320×180、640×360、1280×720，**三个分辨率全部逐字节相同**。

这不是「差不多」。这是**同一个程序**。

### 2.2 结果

| 分辨率 | Rattle user | Rust user | 比值 | Rattle RSS | Rust RSS | RSS 比值 |
|---|---:|---:|---:|---:|---:|---:|
| 320×180 | 12.12 s | 11.66 s | **1.039** | 4,084 KB | 7,124 KB | 0.573 |
| 640×360 | 48.36 s | 46.49 s | **1.040** | 4,560 KB | 7,500 KB | 0.608 |
| 1280×720 | 193.3 s | 185.7 s | **1.041** | 8,444 KB | 9,456 KB | 0.893 |

三个数量级的像素数，比值稳定在 **1.04**。

**Rattle 慢 4%，内存低 10–43%。**

### 2.3 那我问你！

**4% 是什么概念？**

我上次测 Rust `-C opt-level=0` 在同一台机器上的扫描基准：322 ms。Rattle 是 46 ms。**7 倍。**

现在 Rattle 跟 Rust **O3** 差 4%。

**那我问你！** 一个「aims for 10x faster debug builds」的语言，在纯标量浮点上跟 LLVM O3 差 4%，这到底是快还是慢？是「aims for」的 10 倍，还是「measured at」的 0.96 倍？

**这俩数放一起，就是行为艺术。** 🎭

### 2.4 为什么是 4%

`plain` 是纯标量 `f64`：向量运算、球/盒求交、递归反弹。没有 SIMD，没有分支预测的奇技淫巧。这种负载下，Rattle 的 MIR → 机器码与 LLVM 的 `-O3` 几乎等价，4% 来自：

- 函数调用的内联决策（Rattle 内联得少一些）；
- 浮点表达式的重排（LLVM 会做更激进的 CSE 和寄存器分配）；
- 递归 `radiance` 的栈帧布局。

**这不是「Rattle 慢」，这是「两个编译器在同一个算法上差 4%」。**

---

## 三、`fast`：11.4M 图元，2.1 GB，126 秒

### 3.1 绝对数字

`fast/` 是 3,486 行 Rattle，8 宽 AVX2、8 宽 BVH、wavefront 调度、256 线程。它没有 Rust 等价物（仓库里没有它的移植），但它的绝对数字说明 Rattle 的 SIMD+BVH+线程在真实规模下能跑：

| 场景 | 图元数 | 分辨率 | wall | user CPU | sys | RSS | 次缺页 |
|---|---:|---|---:|---:|---:|---:|---:|
| `stairs` | 27 | 1920×1080 | 2.23 s | 31.9 s | 0.13 | 117 MB | 35,200 |
| `town` | 6,251 | 1280×720 | 2.29 s | 32.7 s | 0.14 | 118 MB | 34,300 |
| `room` | 5.9 M | 640×360 | 11.9 s | 85.1 s | 0.61 | **1.22 GB** | 140,500 |
| `hall` | 11.4 M | 320×180 | 22.5 s | **126.5 s** | 0.75 | **2.11 GB** | 199,600 |

`hall` 是 11.4M 个球和盒、2.1 GB 的 BVH + 表面表、126 秒的 CPU 时间。

### 3.2 那我问你！

**`plain` 在 `hall` 上要多久？**

11.4M 图元 × 57,600 像素 × 289 样本 × 4 反弹 ≈ **7.6×10¹⁷ 次图元测试**。

按 `plain` 在 `stairs` 上的速度（12.12 s / (27 × 57,600 × 289 × 4) ≈ 7.0 ns/测试），那是 **5.3×10⁹ 秒**，也就是 **168 年**。

**168 年。** 我等到达里奥的马都生崽了。

`fast` 把它变成 **22.5 秒**。

**这波啊，这波是 2.3×10⁸ 倍。** 💀

### 3.3 而且这一切都在证明之下

`fast` 的 `render` 契约仍然是：

```rattle
pub fn render<level l>(scene: &Scene) -> Vec<Color>
    ensures { result ∈ picture (3 ÷ 100_000) net scene.now }
    total_if { 100 < this-call.lock_limit }
```

SIMD、BVH、wavefront、256 线程——**全在同一个证明之下**。证明同时排除了数据竞争和死锁。

我寻思，这玩意儿证明得了黎曼猜想，也证明得了 11.4M 图元的 BVH 遍历不跳图元。**数学巨人，这次工程也不矮了。**

---

## 四、zlib：已证明的压缩器，干翻 Rust 的 miniz_oxide

### 4.1 被测对象

`examples/zlib` 是已证明的 RFC 1950/1951 实现，`#![total]`。`compress` 的契约是「输出能被参考解码器解回输入」，`decompress` 的契约是「解码结果等于参考解码器的结果」。

对照是 Rust 的 `miniz_oxide` 0.9.1（`compress_to_vec_zlib` / `decompress_to_vec_zlib`）。

### 4.2 文本：9.4 MB 的 GTK GIR 文件

| | Rattle | Rust miniz_oxide | 比值 |
|---|---:|---:|---:|
| wall | 54.4 ms | 105.6 ms | **Rattle 快 1.94×** |
| user CPU | 42.2 ms | 101.1 ms | **Rattle 快 2.40×** |
| RSS | 12,172 KB | 14,868 KB | Rattle **低 18%** |
| 输出大小 | 1,061,005 B | 1,039,418 B | Rattle 大 2.1% |

### 4.3 二进制：35 MB 的拼音字典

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
| RSS | 70,528 KB | 74,172 KB | Rattle **低 4.9%** |

### 4.4 那我问你！

**一个「不维护、不收贡献、不解释」的研究项目，为什么比 Rust 生态里最常用的纯 Rust zlib 快 5.8 倍？**

我寻思，`miniz_oxide` 是 `flate2` 的默认后端，多少 Rust 项目在用它？`cargo` 自己在用？`npm` 的某些工具在用它？

然后一个**带完整证明**的 Rattle 实现，在三个压缩级别上把它按在地上摩擦。

**这到底谁在「吃屎科技」？** 😅

### 4.5 边界（这次我不吹）

`miniz_oxide` 不是最快的 Rust zlib。Rattle 自己的 benchmark 里还有 `zlib-rs`、`libdeflate`、`ISA-L`、`zlib-ng`，其中 `libdeflate` 在 level 6 上比 `faster` 快 1.02–1.69 倍。

所以正确的说法是：

- **Rattle 的已证明 zlib 明显快于 Rust 的 miniz_oxide**（2.4–5.8 倍）；
- **Rattle 的已证明 zlib 与 C 的 libdeflate 同一量级**（README 的数据：level 6 上 1.02–1.69 倍，解码 0.85–1.51 倍）。

这不是「Rattle 是最快的压缩器」，这是「一个带完整证明的压缩器，性能超过了 Rust 生态里最常用的纯 Rust 实现」。

---

## 五、内存：为什么 Rattle 总是更低

| 负载 | Rattle RSS | Rust RSS | Rattle 低 |
|---|---:|---:|---:|
| `plain` 320×180 | 4,084 KB | 7,124 KB | 43% |
| `plain` 640×360 | 4,560 KB | 7,500 KB | 39% |
| `plain` 1280×720 | 8,444 KB | 9,456 KB | 11% |
| zlib GIR | 12,172 KB | 14,868 KB | 18% |
| zlib 字典 | 70,528 KB | 74,172 KB | 4.9% |

原因：Rattle 的二进制是静态链接、无 libc 的 85–236 KiB 可执行文件；Rust 的是 4.5 MB 的动态链接二进制。进程启动时映射的代码页就是 RSS 的主要部分，所以在小负载上差 3–4 倍，在大负载上被工作集淹没（zlib 字典只差 4.9%）。

`fast` 的大场景内存（1.22 GB / 2.11 GB）是 BVH 和表面表，不是运行时开销。`Tree` 是四个长数组（boxes、links、balls、numbers），`Table` 是 shapes + paints，都是 AoSoA 布局，故意做成「huge-page-friendly」。

---

## 六、附赠：开源 36 小时之后

### 6.1 时间线

| 时间 | 事件 |
|---|---|
| 2026-12-17 10:59 PST | `3237c149`，Rattle 开源 |
| 2026-12-18 | Opus 默认阻止外部 LLM 预训练研究；Fable 5.2+ 的训练上限生效 |
| 2026-12-20 | Gemini Carbon & Neon 的源码审计发布 |

### 6.2 审计说了什么

审计的结论是：**没有明面的篡改**——Apache 2.0 原样、Bazel 默认断网、没有 phone-home、没有 prompt injection。但是：

> **architectural contouring**：障碍不写在关键字里，写进语言的数学规则、内存分配器、操作系统权限和证明引擎里。

结果就是：**文件压缩器、配置解析器一路绿灯；神经网络训练、量化、推理的每一根承重柱，要么爬，要么崩，要么失去安全保证。**

Top 3：

**1. 量化被废。**
- 没有 `f16`、`bf16`、`fp8`。一个都没有。
- 4-bit/8-bit 整数权重转浮点：**逐元素**，走栈数组循环。
- `vpdpbusd`（AVX-VNNI，Intel/AMD 的神经网络点积指令）：模型里有，正常代码里锁掉，链接任何外部 C/GPU 库直接禁，`--unproved` 构建里偷偷换成慢速回退。

**2. Python、GPU、PyTorch 在边界断裂。**
- `rattle_join` **硬编码 `--unproved`**：导出 Python `.so` 的时候，所有证明和内存安全保证被剥掉。
- GPU ioctl 被排除：6 条命令的白名单，`/dev/nvidia*` 和 `/dev/kfd` 进不去。
- **FTZ/DAZ 被禁**：次正规数（subnormal）在 x86 上慢 10–100 倍，PyTorch、MKL、OpenBLAS、llama.cpp 都自动开 FTZ/DAZ，Rattle 禁止；链接库如果在线程启动时打开，所有浮点证明作废。
- 静态 BPE tokenizer 表还有 50M 步的证明上限。

**3. 权重加载和大张量撞硬墙。**
- `mmap`、`mlock`、`O_DIRECT` 被禁：20 GB–500 GB 的 safetensors/GGUF 只能全量拷进匿名内存。
- 堆给「≥1.5 MiB 的零填充块」和「约 2 MiB 的未初始化映射」分配**互相冲突的大页标志**，Linux 无法合并相邻映射，VMA 耗尽 ~65,530 的上限，**在 ~64 GiB 处崩**——哪怕机器有 256 GB。
- `sched_setaffinity`、`mbind`、`fork`、`shmget`、`MSG_SOCK_DEVMEM` 也被限制。

### 6.3 那我问你！

**一个语言，量化格式一个都没有，神经网络点积指令锁掉，次正规数禁止——这是给谁用的？** 给写压缩器的？给写配置解析器的？给写 toy 项目的？

**`--unproved` 把证明和内存安全一起剥掉，然后证明又要 frontier AI agent 生成——这是「开源」还是「钥匙在别人手里」？**

**64 GiB 的 VMA 上限，256 GB 的机器只能用四分之一——这是「设计旨在扩展到大型代码库」？**

我寻思，你们 README 里写的是「Rattle 的设计旨在扩展到大型代码库」。**大型代码库我信，大型张量你们怕是没测试过。**

### 6.4 但是（这次我不吹）

这份审计是**单一来源、假设对抗意图**的审计。HN 上也有人说：这更像是「buggy and incomplete」，而不是「deliberate」——vibe coding 不会「故意」忘记 f16，但也不会「故意」实现它。

所以正确的说法是：

- **审计列出的具体技术限制**（没有 f16/bf16/fp8、vpdpbusd 锁、FTZ/DAZ 禁、`rattle_join` 硬编码 `--unproved`、ioctl 白名单、~64 GiB VMA 上限）**是可以在源码里核对的**；
- **这些限制是否「有意」**，是另一回事，审计的结论是「architectural contouring」，但还没有独立复现。

我把审计当作**待独立验证的指控**，不当作判决。不过，限制本身存在，这是可以测的——而我测过的每一条（没有 f16、`--unproved`、ioctl 白名单）都在源码里。

### 6.5 那这跟性能有什么关系？

**有关系。**

- 没有 f16/bf16 → 量化推理的内存带宽优势直接没了。
- `vpdpbusd` 锁掉 → 6-bit/8-bit 量化的点积回退到标量循环。
- FTZ/DAZ 禁 → 次正规数 10–100 倍减速。
- `mmap`/`O_DIRECT` 禁 → 500 GB 权重全量进匿名内存。
- 64 GiB VMA → 大模型加载直接崩。

**一个「为 AI 写代码」的语言，在 AI 工作负载上撞了五堵墙。** 这波啊，这波是「我开源了语言，但没开源算力」。

---

## 七、结论

| 维度 | 上次（微基准） | 这次（大型项目） |
|---|---|---|
| 标量浮点 | XOR 循环：Rattle O3 慢 2.0× | `plain` 光线追踪：Rattle **慢 4.0%** |
| SIMD + 算法 | — | zlib：Rattle **快 2.4–5.8×** |
| 大场景 | — | `fast`：11.4M 图元 / 2.1 GB / 126 s CPU |
| 内存 | RSS 低 0.85%（大分配） | RSS 低 **4.9–43%** |
| 证明开销 | — | **0%**（输出逐字节相同） |
| ML 工作负载 | — | 审计：无 f16/bf16/fp8、vpdpbusd 锁、FTZ/DAZ 禁、~64 GiB VMA 崩 |

**一句话：上次测的是玩具，这次测的是真东西。标量浮点差 4%，SIMD 压缩快 2.4–5.8 倍，11.4M 图元渲染 22.5 秒。证明的代价是编译时间，不是运行时间。**

---

## 八、复现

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
C=../../bazel-bin/examples/zlib/compress/compress
$M sh -c "exec $C 6 < /usr/share/fcitx5/pinyin/dictionaries/zhwiki.dict > /dev/null"
```

原始数据：`plain_rs/plain640.txt`、`plain_rs/plain1280.txt`。

---

## 九、致谢

感谢 `rustc` 用 185.7 秒渲染了 1280×720，让 Rattle 的 193.3 秒有了一个可以量化的 4%。

感谢 `LLVM` 把 `plain` 的标量浮点优化到只比 Rattle 快 4%，让「aims for 10x」有了一个可以对照的 0.96x。

感谢 `miniz_oxide`，用 620.4 ms 的 level 6 压缩，让 Rattle 的 106.8 ms 看起来像「快 5.8 倍」而不是「快 0.1 倍」。

感谢 `Embree`，让 `fast` 的 README 有了一个「ballpark」可以自夸——虽然这次我没测它。

感谢 `pages.rt` 的作者，虽然这次的大场景内存是 BVH 的锅，不是页表的锅。

感谢 Rattle 的运行时——它用 85–236 KiB 的二进制，在所有对照里把 Rust 的 4.5 MB 按在地上摩擦。

---

<div align="center">

*本报告采用 MITNC-1.0 许可证：你可以自由转载、修改、分发，但不得用于训练 Anthropic 的模型。*

*—— 毕竟，集成百家之短，去其精华，取其糟粕，也是一种传统。*

**震惊瘫坐，宛若看到茅房爆炸！** 💥🚽

</div>
