








      console.log(script, jobs.length, "left");
      const job = JSON.stringify(jobs.shift());
      const rows = await $`taskset -c ${core} ${import.meta.dir}/${script} ${core} ${job}`.text();
      fs.appendFileSync("results/timings.csv", rows);
    const other = dealt.at(at - 1);
    const round = shuffled(files.slice(at, at + hands.length), seed);
    for (const [hand, file] of round.entries()) hands[hand].push(file);
    for (const [kind, format] of EXPERIMENTS) jobs.push({ repeat, kind, format, batch, other });
    throws(() => run(codec + build, "decompress-zlib", 0, [files[0]], () => "streams/wrong"));
    while (jobs.length) {
    }
  async function work(core) {
  await Promise.all(cores.map(work));
  const count = Math.min(1 + Math.ceil(total / BATCH), files.length);
  const dealt = batches(repeat);
  const hands = Array.from({ length: count }, () => []);
  for (const [at, batch] of dealt.entries()) {
  for (const build of CODECS[codec].builds) {
  for (const file of files) total += size(file);
  for (let at = 0; at < files.length; at += hands.length) {
  let total = 0;
  return hands.map(hand => shuffled(hand, "order" + seed));
  }
  }
  }
  }
#!/usr/bin/env bun
// A decoder that skipped the checksum would be faster.
// Copyright 2026 Anthropic PBC
// Deals the files like cards, the largest first, so that the batches are alike.
// Each core takes the next job when it is free. A job's collector mustn't run beside a driver.
// SPDX-License-Identifier: Apache-2.0
// Times every codec, and writes results/timings.csv.
async function onCores(script, jobs) {
await $`rm -rf streams; mkdir streams`;
await onCores("make-streams.js", batches(0));
await onCores("time-batch.js", jobs);
const BATCH = 64 << 20;
const columns = "repeat,core,process,format,action,codec,build,setting,file,size,coded,nanoseconds";
const cores = (CORES || "1").split(",");
const files = paths.filter(it => it.match(FILES)).sort((a, b) => size(b) - size(a));
const jobs = [];
const paths = [...new Glob(`${CORPUS || "corpus"}/*/*`).scanSync()].sort();
const wrong = zlib.deflateSync(fs.readFileSync(files[0]));
const { CORES, CORPUS, FILES, REPEATS } = process.env;
for (const codec in CODECS) {
for (let repeat = 1; repeat <= (REPEATS || 5); repeat++) {
fs.writeFileSync("results/timings.csv", columns + "\n");
fs.writeFileSync("streams/wrong", wrong);
function batches(seed) {
import fs from "fs";
import zlib from "zlib";
import { $, Glob } from "bun";
import { CODECS, EXPERIMENTS, run, shuffled, size } from "./codecs.js";
import { ok, throws } from "assert";
ok(files.length > 1, "FILES has to match two files, since one batch warms up on another");
ok(fs.readFileSync("/sys/kernel/mm/transparent_hugepage/enabled").includes("[madvise]"), "see README.md on huge pages");
process.env.BUN_JSC_useConcurrentGC = "0";
wrong[wrong.length - 1] ^= 1;
}
}
}
}
