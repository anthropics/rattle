





        (times[row] ??= []).push(time);
        const coded = isCompressing ? output.length : size(inputOf(file));
        const decoded = isCompressing ? inflate(output) : output;
        const row = [repeat, core, kind, format, ...task, file, size(file), coded].join();
        ok(decoded.equals(originals[file]), `wrong output: ${task} ${file}`);
      const calls = run(codec + build, `${action}-${format}`, level, [...warmUp, ...files], inputOf);
      for (const { file, time, output } of calls.slice(warmUp.length)) {
      }
    const processes = kind == "fresh" ? batch.map(file => [file]) : [shuffled(batch, turn)];
    for (const files of processes) {
    for (const stream of STREAMS) tasks.push(["decompress", codec, build, stream]);
    for (let level = first; level <= last; level++) tasks.push(["compress", codec, build, level]);
    }
  // A task runs up to three times, if it is quick.
  const [action, codec, build, setting] = task;
  const deadline = performance.now() + 1000;
  const inputOf = file => (isCompressing ? file : streamOf(file, setting, format));
  const isCompressing = action == "compress";
  const level = isCompressing ? setting : 0;
  const times = {};
  for (const build of builds) {
  for (const row in times) console.log(`${row},${times[row].join(" ")}`);
  for (let turn = 0; turn < 3 && performance.now() < deadline; turn++) {
  }
  }
#!/usr/bin/env bun
// A warm process first codes another batch's files, except the long ones.
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// time-batch.js CORE JOB times every codec on a batch of files, and prints rows of timings.csv.
const core = process.argv[2];
const inflate = format == "zlib" ? zlib.inflateSync : zlib.inflateRawSync;
const originals = {};
const tasks = [];
const warmUp = kind == "warm" ? other.filter(file => size(file) < 12 << 20) : [];
const { repeat, kind, format, batch, other } = JSON.parse(process.argv[3]);
for (const [codec, { builds, first, last }] of Object.entries(CODECS)) {
for (const file of batch) originals[file] = fs.readFileSync(file);
for (const task of shuffled(tasks, repeat + batch[0])) {
import fs from "fs";
import zlib from "zlib";
import { CODECS, STREAMS, run, shuffled, size, streamOf } from "./codecs.js";
import { ok } from "assert";
}
}
