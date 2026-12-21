




















        encoders.push({ codec, level, ...fastestBuild(rows[`${codec} ${level}`]) });
      "decoding": decoders,
      "level 1": encoders.filter(it => it.level == 1),
      "level 6": encoders.filter(it => it.level == 6),
      const others = results.filter(it => !isOurs(it));
      const sizes = [it.ratio.toFixed(2), it.totalRatio.toFixed(2)];
      const speeds = STREAMS.map(stream => rounded(geometricMean(streams[stream].map(input => input.speed))));
      const streams = Object.groupBy(Object.values(it.inputs), input => input.setting);
      decoders.push({ codec, ...fastestBuild(rows[codec]) });
      for (const it of results) line([it.codec, ...CONTENTS.map(content => onContent(it, content))]);
      for (const ours of results.filter(isOurs)) line([ours.codec, ...others.map(other => lead(ours, other))]);
      for (let level = first; level <= last; level++) {
      heading(["By content, " + name, ...CONTENTS]);
      heading(["Lead, " + name, ...others.map(it => it.codec)]);
      if (!rows[codec]) continue;
      if (set != "held-out") continue;
      line([it.codec + it.build, it.level, ...sizes, it.range, rounded(it.total), beaten(it, encoders)]);
      line([it.codec + it.build, it.range, rounded(it.total), beaten(it, decoders), ...speeds]);
      }
    (sources[source] ??= []).push(input.speed / other.inputs[name].speed);
    const [encoders, decoders] = [[], []];
    const beats = other => other.inputs[name].speed > input.speed && other.inputs[name].coded <= 1.01 * input.coded;
    const rows = timings[`${set} ${kind} ${format}`];
    const source = SIBLINGS.find(it => it.test(input.file)) ?? input.file.split("@")[0];
    const summary = { build, ...summarize(builds[build]) };
    const title = `${Object.keys(encoders[0].inputs).length} ${SETS[set]}, ${format} format, ${kind} process`;
    const usual = {
    for (const [codec, { first, last }] of Object.entries(CODECS)) {
    for (const [name, results] of Object.entries(usual)) {
    for (const it of decoders) {
    for (const it of encoders) {
    heading(["Decoder", "Speed", "Total", "Beaten", ...STREAMS]);
    heading(["Encoder", "Level", "Size, %", "Total", "Speed", "Total", "Beaten"]);
    if (!rows) continue;
    if (results.some(other => !isOurs(other) && beats(other))) count++;
    if (summary.speed > fastest.speed) fastest = summary;
    input.speed = median(input.speeds);
    input.speeds = input.times.map(times => input.size / 2 ** 20 / (median(times) / 1e9));
    inputs,
    plotCompression(`results/compress-${kind}-${format}-${set}.svg`, `${title}, ${processor}`, encoders);
    plotDecompression(`results/decompress-${kind}-${format}-${set}.svg`, `${title}, ${processor}`, decoders);
    range: `${rounded(speed)} (${rounded(Math.min(...repeats))}–${rounded(Math.max(...repeats))})`,
    ratio: 100 * geometricMean(list.map(it => it.coded / it.size)),
    report += `\n## ${title}\n`;
    speed,
    total: sum(list.map(it => it.size)) / sum(list.map(it => it.size / it.speed)),
    totalRatio: (100 * sum(list.map(it => it.coded))) / sum(list.map(it => it.size)),
    }
    }
    }
    }
    };
  "canterbury": "Canterbury files (tuned on)",
  "held-out": "held-out files",
  "held-out-32k": "pieces of 32 KiB from the held-out files",
  "held-out-4k": "pieces of 4 KiB from the held-out files",
  "silesia": "Silesia files (tuned on)",
  (it.times[repeat - 1] ??= []).push(...times.split(" ").map(Number));
  // ISA-L's output may differ by a few bytes between calls.
  const [middle, low, high] = [mean, mean - 2 * error, mean + 2 * error].map(it => Math.exp(it).toFixed(2));
  const [repeat, , kind, format, action, codec, build, setting, file, size, coded, times] = line.split(",");
  const [row, input] = action == "compress" ? [`${codec} ${setting}`, file] : [codec, `${setting} ${file}`];
  const error = Math.sqrt(sum(logs.map(it => (it - mean) ** 2)) / (logs.length - 1) / logs.length);
  const inputs = ((rows[row] ??= {})[build] ??= {});
  const inputs = Object.values(result.inputs).filter(it => it.file.includes(`/${content}-`));
  const it = (inputs[input] ??= { file, setting, size: Number(size), coded: Number(coded), times: [] });
  const list = Object.values(inputs);
  const logs = Object.values(sources).map(leads => Math.log(geometricMean(leads)));
  const mean = sum(logs) / logs.length;
  const repeats = list[0].speeds.map((_, repeat) => geometricMean(list.map(it => it.speeds[repeat])));
  const rows = (timings[`${file.split("/")[1]} ${kind} ${format}`] ??= {});
  const sorted = list.toSorted((a, b) => a - b);
  const sources = {};
  const speed = geometricMean(list.map(it => it.speed));
  const { ratio, speed } = summarize(inputs);
  for (const [kind, format] of EXPERIMENTS) {
  for (const [name, input] of Object.entries(ours.inputs)) {
  for (const [name, input] of Object.entries(ours.inputs)) {
  for (const build in builds) {
  for (const input of list) {
  if (!inputs.length) return "";
  if (!isOurs(ours)) return "";
  it.coded = Math.min(it.coded, coded);
  let count = 0;
  let fastest = { speed: 0 };
  ok(it.coded == coded || codec == "isa-l", "a size changed between calls");
  return (sorted[(list.length - 1) >> 1] + sorted[list.length >> 1]) / 2;
  return `${count} of ${Object.keys(ours.inputs).length}`;
  return `${middle} (${low}–${high})`;
  return `${ratio.toFixed(1)}%, ${rounded(speed)}`;
  return fastest;
  return {
  }
  }
  }
  }
  }
  };
#!/usr/bin/env bun
// A row is an encoder at a level, or a decoder, whose input is a file in one of the streams.
// Copyright 2026 Anthropic PBC
// Files that come from one download.
// How many times as fast ours is, within two standard errors over downloads.
// On how many inputs some other codec is faster, with an output that is at most 1% longer.
// SPDX-License-Identifier: Apache-2.0
// The size and speed on the files whose names start with a kind of content.
// timings[set and experiment][row of the table][build][input] has the nanoseconds of each repeat's calls.
// Turns results/timings.csv into results/report.md and plots.
`;
const CONTENTS = ["binary", "genomics", "json", "misc", "png", "text", "web"];
const geometricMean = list => Math.exp(sum(list.map(Math.log)) / list.length);
const heading = cells => (report += `\n| ${cells.join(" | ")} |\n${"|---".repeat(cells.length)}|\n`);
const isOurs = result => result.codec.startsWith("rattle");
const line = cells => (report += `| ${cells.join(" | ")} |\n`);
const processor = fs.readFileSync("results/machine.txt", "utf8").match(/Model name: *(.*)/)[1];
const rounded = number => number.toFixed(number < 10 ? 1 : 0);
const SETS = {
const SIBLINGS = [/altai|canopee/, /foundation|source-map/, /handlebars/, /nanopore|reads.sam/, /pages|urls/];
const sum = list => list.reduce((a, b) => a + b, 0);
const timings = {};
for (const line of fs.readFileSync("results/timings.csv", "utf8").trimEnd().split("\n").slice(1)) {
for (const set in SETS) {
fs.writeFileSync("results/report.md", report);
function beaten(ours, results) {
function fastestBuild(builds) {
function lead(ours, other) {
function median(list) {
function onContent(result, content) {
function summarize(inputs) {
has the fastest. "Beaten" counts the inputs on which another codec is faster, with an output at most 1% longer. A lead
import fs from "fs";
import { CODECS, EXPERIMENTS, STREAMS } from "./codecs.js";
import { ok } from "assert";
import { plotCompression, plotDecompression } from "./plot.js";
is our speed over another's at the same level, whatever the sizes, within two standard errors. It counts
let report = `# Results on ${processor}
range is that of single repeats. "Total" adds up all bytes and all time instead. Where a codec has more builds, a row
Speeds are in MiB/s of uncompressed data. Each is the geometric mean over inputs of the median over repeats, and the
the files of one download as one.
}
}
}
}
}
}
}
}
};
