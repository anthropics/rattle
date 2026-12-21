// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Draws report.js's results.
import fs from "fs";

const COLORS = {
  "rattle-assembly": "#7a0177",
  "rattle-faster": "#d55e00",
  "rattle-lean-zip": "#e69f00",
  "lean-zip-pgo": "#0072b2",
  "lean-zip": "#00a0c6",
  // These aren't formally verified, so they are pale.
  "libdeflate": "#b3e2d5",
  "isa-l": "#b8b8b8",
  "zlib-ng": "#cacaff",
  "zlib-rs": "#ddcbb6",
  "miniz_oxide": "#e8df9c",
  "zlib": "#f0d7e5",
};
const [MIDDLE, END] = ['text-anchor="middle"', 'text-anchor="end"'];

const text = (x, y, words, more = "") => `<text x="${x}" y="${y}" ${more}>${words}</text>\n`;
const dot = (x, y, radius, color) => `<circle cx="${x}" cy="${y}" r="${radius}" fill="${color}"/>\n`;
const stroke = (points, width, color) =>
  `<polyline points="${points.join(" ")}" stroke-width="${width}" stroke="${color}" fill="none"/>\n`;

function write(path, title, subtitle, picture) {
  const frame = 'xmlns="http://www.w3.org/2000/svg" viewBox="0 0 900 580" font-family="sans-serif" font-size="13"';
  const pale = text(750, 547, "Pale: implementation is") + text(750, 565, "not formally verified.");
  const titles = text(70, 24, title, 'font-size="18"') + text(70, 44, subtitle) + pale;
  fs.writeFileSync(path, `<svg ${frame}>\n<rect width="900" height="580" fill="white"/>\n${titles}${picture}</svg>\n`);
}

export function plotCompression(path, subtitle, encoders) {
  const [ratios, speeds] = [encoders.map(it => it.ratio), encoders.map(it => it.speed)];
  const [left, right] = [Math.floor(Math.min(...ratios)), Math.ceil(Math.max(...ratios))];
  const [bottom, top] = [Math.min(...speeds) / 1.3, Math.max(...speeds) * 1.3];
  const x = ratio => (70 + (660 * (ratio - left)) / (right - left)).toFixed(1);
  const y = speed => (520 - (455 * Math.log(speed / bottom)) / Math.log(top / bottom)).toFixed(1);

  let picture = text(400, 565, "Compressed size, % of the original", MIDDLE);
  picture += text(-290, 20, "MiB/s, logarithmic", MIDDLE + ' transform="rotate(-90)"');
  picture += text(750, 500, "Large dots are level 6.") + text(750, 520, "Curves interpolate.");
