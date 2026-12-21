// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The codecs, and how to run one.
import { ok } from "assert";
import fs from "fs";

// Each codec's builds in programs, and all the levels at which it compresses.
export const CODECS = {
  "rattle-assembly": { builds: [""], first: 1, last: 10 },
  "rattle-faster": { builds: [""], first: 1, last: 10 },
  "rattle-lean-zip": { builds: [""], first: 1, last: 10 },
  "lean-zip-pgo": { builds: ["-gcc", "-clang"], first: 1, last: 10 },
  "lean-zip": { builds: [""], first: 1, last: 10 },
  "libdeflate": { builds: ["-gcc", "-clang"], first: 1, last: 12 },
  "isa-l": { builds: ["-gcc", "-clang"], first: 0, last: 3 },
  "zlib-ng": { builds: ["-gcc", "-clang", "-gcc-no-lto"], first: 1, last: 9 },
  "zlib-rs": { builds: [""], first: 1, last: 9 },
  "miniz_oxide": { builds: [""], first: 1, last: 10 },
  "zlib": { builds: ["-gcc", "-clang"], first: 1, last: 9 },
};

const processor = fs.readFileSync("/proc/cpuinfo");
for (const feature of ["vl", "vbmi", "_vbmi2", "_vnni", "_vpopcntdq"]) {
  if (!processor.includes("avx512" + feature)) CODECS["rattle-assembly"].builds = [];
}

// The kind of process, and the format.
export const EXPERIMENTS = [
  ["warm", "zlib"],
  ["warm", "raw"],
  ["fresh", "zlib"],
];

// Every decoder is timed on the output of these encoders and levels.
export const STREAMS = [
  "isa-l:1",
  "lean-zip:6",
