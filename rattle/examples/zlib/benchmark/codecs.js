








    calls.push({ file: files[calls.length], time, output: outputs.subarray(start, start + length) });
    const [time, length] = line.split(" ").map(Number);
    start += length;
  "isa-l": { builds: ["-gcc", "-clang"], first: 0, last: 3 },
  "isa-l:1",
  "lean-zip": { builds: [""], first: 1, last: 10 },
  "lean-zip-pgo": { builds: ["-gcc", "-clang"], first: 1, last: 10 },
  "lean-zip:6",
  "libdeflate": { builds: ["-gcc", "-clang"], first: 1, last: 12 },
  "libdeflate:1",
  "libdeflate:12",
  "libdeflate:6",
  "miniz_oxide": { builds: [""], first: 1, last: 10 },
  "rattle-assembly": { builds: [""], first: 1, last: 10 },
  "rattle-faster": { builds: [""], first: 1, last: 10 },
  "rattle-faster:6",
  "rattle-lean-zip": { builds: [""], first: 1, last: 10 },
  "zlib": { builds: ["-gcc", "-clang"], first: 1, last: 9 },
  "zlib-ng": { builds: ["-gcc", "-clang", "-gcc-no-lto"], first: 1, last: 9 },
  "zlib-ng:1",
  "zlib-ng:6",
  "zlib-rs": { builds: [""], first: 1, last: 9 },
  "zlib:6",
  "zlib:9",
  // Lean's allocator is told to keep freed memory.
  ["fresh", "zlib"],
  ["warm", "raw"],
  ["warm", "zlib"],
  const calls = [];
  const command = ["programs/" + program, task, level];
  const done = Bun.spawnSync(command.map(String), { env, stdout: Bun.file(scratch) });
  const env = { MIMALLOC_PURGE_DELAY: "-1" };
  const outputs = fs.readFileSync(scratch);
  const scratch = "streams/output." + process.pid;
  for (const file of files) command.push(size(file), inputOf(file));
  for (const line of String(done.stderr).trimEnd().split("\n")) {
  fs.rmSync(scratch);
  if (!processor.includes("avx512" + feature)) CODECS["rattle-assembly"].builds = [];
  let start = 0;
  ok(calls.length == files.length && start == outputs.length);
  ok(done.success, `${program} ${task} ${level} failed: ${done.stderr}`);
  return calls;
  }
// Copyright 2026 Anthropic PBC
// Each codec's builds in programs, and all the levels at which it compresses.
// Every decoder is timed on the output of these encoders and levels.
// Runs a driver once, and gives the file, the nanoseconds and the output of each call.
// SPDX-License-Identifier: Apache-2.0
// The codecs, and how to run one.
// The kind of process, and the format.
];
];
const processor = fs.readFileSync("/proc/cpuinfo");
export const CODECS = {
export const EXPERIMENTS = [
export const shuffled = (list, seed) => list.toSorted((a, b) => Number(Bun.hash(seed + a) - Bun.hash(seed + b)));
export const size = file => fs.statSync(file).size;
export const streamOf = (file, stream, format) => `streams/${stream}/${format}/${file}`;
export const STREAMS = [
export function run(program, task, level, files, inputOf) {
for (const feature of ["vl", "vbmi", "_vbmi2", "_vnni", "_vpopcntdq"]) {
import fs from "fs";
import { ok } from "assert";
}
}
};
