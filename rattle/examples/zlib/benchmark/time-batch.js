#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// time-batch.js CORE JOB times every codec on a batch of files, and prints rows of timings.csv.
import { ok } from "assert";
import fs from "fs";
import zlib from "zlib";
import { CODECS, STREAMS, run, shuffled, size, streamOf } from "./codecs.js";

const core = process.argv[2];
const { repeat, kind, format, batch, other } = JSON.parse(process.argv[3]);
const inflate = format == "zlib" ? zlib.inflateSync : zlib.inflateRawSync;
const originals = {};
for (const file of batch) originals[file] = fs.readFileSync(file);

// A warm process first codes another batch's files, except the long ones.
const warmUp = kind == "warm" ? other.filter(file => size(file) < 12 << 20) : [];

const tasks = [];
for (const [codec, { builds, first, last }] of Object.entries(CODECS)) {
  for (const build of builds) {
    for (let level = first; level <= last; level++) tasks.push(["compress", codec, build, level]);
    for (const stream of STREAMS) tasks.push(["decompress", codec, build, stream]);
  }
}
