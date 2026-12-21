# Benchmark

`./run.sh [WORK]` downloads the compilers, the other codecs and the data, builds them, times every codec, and writes `WORK/results`: `report.md`, plots, each timing in `timings.csv`, and the machine's state in `machine.txt`.

It needs x86-64 Linux with AVX2, glibc 2.34 or later, `bash`, coreutils, the commands that `run.sh` checks for, transparent huge pages set to `madvise`, 25 GB of disk below a path without spaces, and 4 GB of memory for each core. The builds take a quarter of an hour on several cores, and the timings about 35 hours of one core. Our own programs also need [Rattle's build](../../../README.md#building-from-source), and `rattle-assembly` is left out on a processor that can't run it. A second run in `WORK` repeats only the timings.

| Variable | Meaning |
|---|---|
| `CORES` | The cores to time on, such as `4,12,20`. Choose idle ones that share no cache. The default is `1`. |
| `REPEATS` | How many times everything is timed. The default is 5. |
| `FILES` | A regular expression, such as `canterbury`, that chooses two or more files to time |
| `MIRROR` | The URL of a folder that has each download under its own name |
| `PROGRAMS` | A folder with our three drivers, built already |
| `RUN_UNDER` | A command, such as a sandbox, that runs each step after the downloads. Give its full path. |

## Codecs

`sources.txt` pins every download, and `build.sh` has the builds. The other codecs run with the machine's own C library.

| Codec | Calls | Build |
|---|---|---|
| `rattle-*`, the three variants | `zip::compress`, `zip::decompress` | O3, with a verdict |
| libdeflate 1.26 | `libdeflate_zlib_compress`, `libdeflate_zlib_decompress` | GCC 16.2 and Clang 23.1, of which each result has the faster. `-O3 -march=native -flto`, with a profile of this benchmark on parts of Silesia. |
| ISA-L 2.32.1 | `isal_deflate_stateless`, `isal_inflate_stateless` | As libdeflate, and NASM 3.02 |
| zlib 1.4, zlib-ng 2.3.3 | `deflate`, `inflate`, with `Z_FINISH` | As libdeflate, and zlib-ng also by GCC without `-flto` |
| zlib-rs 0.6.8 | As zlib | Compiler 1.98, with the matching options and profile, and the feature `avx512` |
| miniz_oxide 0.9.1 | `deflate::core::compress`, `inflate::core::decompress` | The same, with the feature `simd` |
| lean-zip 2f7a63f | `ZlibEncode.compress`, `ZlibDecode.decompress` | As it ships, by `lake build` with Lean 4.35.0-rc2, which uses Clang 23 and `-O3 -flto` |
| `lean-zip-pgo` | As lean-zip | As libdeflate, on the C that Lean makes. Lean's own libraries come built. |

We also time the raw format, which has no header or checksum, by the matching calls. There lean-zip's `inflateSized` is told the output's size. Compare with lean-zip in that format, as its own benchmark does. Its checksum and its decoder for the zlib format are slow, and `rattle-lean-zip` uses our checksum.

We leave out other codecs, such as Zopfli, Wuffs and the forks of zlib by Chromium and Cloudflare.

## Method

A driver runs as `DRIVER TASK LEVEL [SIZE FILE]..`. It reads each file, times one call on it, and writes the output and the time. No process codes a file twice, since the branch predictor and the allocator would learn it, though it may code a file and a piece of it.

- **Warm** processes time a batch of files of all sizes, about 60 MiB. They first code another batch's files under 12 MiB.
- **Fresh** processes time one file, so the call pays for touching its output's pages. Starting the process isn't timed.
- Every codec but lean-zip writes to one buffer of 64 MiB that its driver allocates, in small pages.
- All codecs run on a batch one after the other, on one core. This is repeated five times, with other batches and in another order.
- In each repeat, a task that takes under a second runs up to three times, so an input has 5 to 15 samples. Its speed is the median over repeats of their medians, and we report the geometric mean over inputs.
- The output of every timed call is checked, and each decoder has to refuse a wrong checksum.
- Decoders are timed on the streams of ten encoders and levels, which `codecs.js` lists.
- Memory isn't measured.

