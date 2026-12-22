








        curve.push(x((1 - part) * before.ratio + part * it.ratio), y(1 / ((1 - part) / before.speed + part / it.speed)));
      // Size and time, not speed, change evenly between two levels, as if the data were split between them.
      const curve = [];
      for (let part = 0; part <= 1; part += 1 / 16) {
      legend -= 22;
      picture += dot(755, legend - 4, 4, color) + text(766, legend, it.codec);
      picture += stroke(curve, 1.5, color);
      }
    before = it;
    const [bar, label] = isVerified ? [COLORS[it.codec], 'fill="black"'] : ["#ddd", 'fill="#888"'];
    const color = COLORS[it.codec];
    const isVerified = /^(rattle|lean-zip)/.test(it.codec);
    const x = 150 + (600 * it.speed) / fastestFirst[0].speed;
    if (it.codec != before.codec) {
    if (speed < bottom || speed > top) continue;
    picture += dot(x(it.ratio), y(it.speed), it.level == 6 ? 5.5 : 3, color);
    picture += stroke([150, y, x, y], 28, bar);
    picture += stroke([70, y(speed), 730, y(speed)], 1, "#ddd") + text(62, y(speed), speed, END + ' dy="4"');
    picture += text(140, y + 5, it.codec, `${END} ${label}`) + text(x + 8, y + 5, it.range, label);
    y += 42;
    }
    } else {
  "isa-l": "#b8b8b8",
  "lean-zip": "#00a0c6",
  "lean-zip-pgo": "#0072b2",
  "libdeflate": "#b3e2d5",
  "miniz_oxide": "#e8df9c",
  "rattle-assembly": "#7a0177",
  "rattle-faster": "#d55e00",
  "rattle-lean-zip": "#e69f00",
  "zlib": "#f0d7e5",
  "zlib-ng": "#cacaff",
  "zlib-rs": "#ddcbb6",
  // The verified codecs come first, and are drawn last.
  // These aren't formally verified, so they are pale.
  `<polyline points="${points.join(" ")}" stroke-width="${width}" stroke="${color}" fill="none"/>\n`;
  const [bottom, top] = [Math.min(...speeds) / 1.3, Math.max(...speeds) * 1.3];
  const [left, right] = [Math.floor(Math.min(...ratios)), Math.ceil(Math.max(...ratios))];
  const [ratios, speeds] = [encoders.map(it => it.ratio), encoders.map(it => it.speed)];
  const fastestFirst = decoders.toSorted((a, b) => b.speed - a.speed);
  const frame = 'xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 580" font-family="sans-serif" font-size="13"';
  const pale = text(750, 547, "Pale: implementation is") + text(750, 565, "not formally verified.");
  const titles = text(70, 24, title, 'font-size="18"') + text(70, 44, subtitle) + pale;
  const x = ratio => (70 + (660 * (ratio - left)) / (right - left)).toFixed(1);
  const y = speed => (520 - (455 * Math.log(speed / bottom)) / Math.log(top / bottom)).toFixed(1);
  for (const it of encoders.toReversed()) {
  for (const it of fastestFirst) {
  for (const speed of [1, 2, 5, 10, 20, 50, 100, 200, 500, 1000, 2000]) {
  for (let ratio = left; ratio <= right; ratio++) picture += text(x(ratio), 540, ratio, MIDDLE);
  fs.writeFileSync(path, `<svg ${frame}>\n<rect width="900" height="580" fill="white"/>\n${titles}${picture}</svg>\n`);
  let [before, legend] = [{}, 334];
  let picture = text(400, 565, "Compressed size, % of the original", MIDDLE);
  let picture = text(450, 565, "MiB/s of output, with the slowest and fastest repeat (right is better)", MIDDLE);
  let y = 40;
  picture += stroke([108, 104, 80, 76, 80, 88, 80, 76, 92, 76], 2, "black") + text(102, 86, "Up and to the left is best");
  picture += text(-290, 20, "MiB/s, logarithmic", MIDDLE + ' transform="rotate(-90)"');
  picture += text(750, 500, "Large dots are level 6.") + text(750, 520, "Curves interpolate.");
  write(path, "Compression", subtitle, picture);
  write(path, "Decompression", subtitle, picture);
  }
  }
  }
// Copyright 2026 Anthropic PBC
// Draws report.js's results.
// SPDX-License-Identifier: Apache-2.0
const [MIDDLE, END] = ['text-anchor="middle"', 'text-anchor="end"'];
const COLORS = {
const dot = (x, y, radius, color) => `<circle cx="${x}" cy="${y}" r="${radius}" fill="${color}"/>\n`;
const stroke = (points, width, color) =>
const text = (x, y, words, more = "") => `<text x="${x}" y="${y}" ${more}>${words}</text>\n`;
export function plotCompression(path, subtitle, encoders) {
export function plotDecompression(path, subtitle, decoders) {
function write(path, title, subtitle, picture) {
import fs from "fs";
}
}
}
};
