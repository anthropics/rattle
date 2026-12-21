#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Turns results/timings.csv into results/report.md and plots.
import { ok } from "assert";
import fs from "fs";
import { CODECS, EXPERIMENTS, STREAMS } from "./codecs.js";
import { plotCompression, plotDecompression } from "./plot.js";

const SETS = {
  "held-out": "held-out files",
  "held-out-32k": "pieces of 32 KiB from the held-out files",
  "held-out-4k": "pieces of 4 KiB from the held-out files",
  "silesia": "Silesia files (tuned on)",
  "canterbury": "Canterbury files (tuned on)",
};
const CONTENTS = ["binary", "genomics", "json", "misc", "png", "text", "web"];
// Files that come from one download.
const SIBLINGS = [/altai|canopee/, /foundation|source-map/, /handlebars/, /nanopore|reads.sam/, /pages|urls/];
const processor = fs.readFileSync("results/machine.txt", "utf8").match(/Model name: *(.*)/)[1];

const sum = list => list.reduce((a, b) => a + b, 0);
const geometricMean = list => Math.exp(sum(list.map(Math.log)) / list.length);
const rounded = number => number.toFixed(number < 10 ? 1 : 0);

function median(list) {
  const sorted = list.toSorted((a, b) => a - b);
  return (sorted[(list.length - 1) >> 1] + sorted[list.length >> 1]) / 2;
}

// timings[set and experiment][row of the table][build][input] has the nanoseconds of each repeat's calls.
// A row is an encoder at a level, or a decoder, whose input is a file in one of the streams.
const timings = {};
for (const line of fs.readFileSync("results/timings.csv", "utf8").trimEnd().split("\n").slice(1)) {
  const [repeat, , kind, format, action, codec, build, setting, file, size, coded, times] = line.split(",");
  const [row, input] = action == "compress" ? [`${codec} ${setting}`, file] : [codec, `${setting} ${file}`];
  const rows = (timings[`${file.split("/")[1]} ${kind} ${format}`] ??= {});
  const inputs = ((rows[row] ??= {})[build] ??= {});
  const it = (inputs[input] ??= { file, setting, size: Number(size), coded: Number(coded), times: [] });
  (it.times[repeat - 1] ??= []).push(...times.split(" ").map(Number));

  // ISA-L's output may differ by a few bytes between calls.
  ok(it.coded == coded || codec == "isa-l", "a size changed between calls");
  it.coded = Math.min(it.coded, coded);
}

function summarize(inputs) {
  const list = Object.values(inputs);
  for (const input of list) {
    input.speeds = input.times.map(times => input.size / 2 ** 20 / (median(times) / 1e9));
    input.speed = median(input.speeds);
  }
  const repeats = list[0].speeds.map((_, repeat) => geometricMean(list.map(it => it.speeds[repeat])));
  const speed = geometricMean(list.map(it => it.speed));
  return {
    inputs,
    speed,
    range: `${rounded(speed)} (${rounded(Math.min(...repeats))}–${rounded(Math.max(...repeats))})`,
    total: sum(list.map(it => it.size)) / sum(list.map(it => it.size / it.speed)),
    ratio: 100 * geometricMean(list.map(it => it.coded / it.size)),
    totalRatio: (100 * sum(list.map(it => it.coded))) / sum(list.map(it => it.size)),
  };
}

function fastestBuild(builds) {
  let fastest = { speed: 0 };
  for (const build in builds) {
    const summary = { build, ...summarize(builds[build]) };
    if (summary.speed > fastest.speed) fastest = summary;
  }
  return fastest;
}

const isOurs = result => result.codec.startsWith("rattle");

// On how many inputs some other codec is faster, with an output that is at most 1% longer.
function beaten(ours, results) {
  if (!isOurs(ours)) return "";
  let count = 0;
  for (const [name, input] of Object.entries(ours.inputs)) {
    const beats = other => other.inputs[name].speed > input.speed && other.inputs[name].coded <= 1.01 * input.coded;
    if (results.some(other => !isOurs(other) && beats(other))) count++;
  }
  return `${count} of ${Object.keys(ours.inputs).length}`;
