#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// against_zlib.js FOLDER SAMPLE [SKIPPED].. tests the programs against the system's zlib.
// FOLDER has each executable as NAME/NAME, as Bazel lays them out.
// SAMPLE is any file of a few megabytes. SKIPPED is the name of a test to leave out.
import { deepStrictEqual as same, ok } from "assert";
import { dlopen, ptr } from "bun:ffi";
import fs from "fs";

const [folder, samplePath, ...skipped] = process.argv.slice(2);
const SAMPLE = fs.readFileSync(samplePath);
const [DONE, CALL_FAILED, INVALID, TOO_SMALL] = [0, 1, 2, 3];
const REFUSED = [INVALID, Buffer.alloc(0)];

const join = (...parts) => Buffer.concat(parts.map(it => Buffer.from(it)));
const upTo = (end, step = 1) => Array.from({ length: Math.ceil(end / step) }, (_, i) => i * step);

let seed = 1;
const below = n => ((seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0) / 2 ** 32 * n) | 0;
const choice = list => list[below(list.length)];
const noise = size => Buffer.alloc(size).map(() => below(256));

// ---- zlib

const returning = (returns, ...args) => ({ returns, args });
const [installed] = String(Bun.spawnSync(["/sbin/ldconfig", "-p"]).stdout).match(/\/\S*\/libz\.so\.1$/m);
const libz = dlopen(installed, {
  adler32: returning("u64", "u64", "ptr", "u32"),
  deflateInit2_: returning("int", "ptr", "int", "int", "int", "int", "int", "ptr", "int"),
  deflate: returning("int", "ptr", "int"),
  deflateEnd: returning("int", "ptr"),
  inflateInit2_: returning("int", "ptr", "int", "ptr", "int"),
  inflate: returning("int", "ptr", "int"),
  inflateEnd: returning("int", "ptr"),
}).symbols;
const [SYNC_FLUSH, FINISH, STREAM_END, RAW] = [2, 4, 1, -15];
const VERSION = Buffer.from("1\0");
const room = Buffer.alloc(2 * SAMPLE.length + (1 << 24));

// A z_stream's words begin with next_in, avail_in, total_in, next_out, avail_out and total_out.
function code(input, start, step, end) {
  const [state, held] = [new BigUint64Array(14), join(input, [0])];
  same(start(state), 0);
  state.set([ptr(held), input.length, 0, ptr(room), room.length, 0].map(BigInt));
  const status = step(state);
  end(state);
  return { status, out: join(room.subarray(0, Number(state[5]))), taken: held.subarray(0, Number(state[2])) };
}

function deflate(data, { level = 6, bits = 15, strategy = 0, flush = FINISH } = {}) {
  const start = it => libz.deflateInit2_(it, level, 8, bits, 8, strategy, VERSION, it.byteLength);
  return code(data, start, it => libz.deflate(it, flush), libz.deflateEnd).out;
}

// The output and the bytes that it took, if the input starts with a stream.
function inflate(stream, bits = 15) {
  const start = it => libz.inflateInit2_(it, bits, VERSION, it.byteLength);
  const done = code(stream, start, it => libz.inflate(it, FINISH), libz.inflateEnd);
  return done.status == STREAM_END ? done : null;
}

function wrapped(body, data) {
  const trailer = Buffer.alloc(4);
  trailer.writeUInt32BE(Number(libz.adler32(1, join(data, [0]), data.length)));
  return join([0x78, 0x9c], body, trailer);
}

// ---- The programs

function run(program, stdin, words = [], stdout = "pipe") {
  const done = Bun.spawnSync([`${folder}/${program}/${program}`, ...words.map(String)], { stdin, stdout });
  return [done.exitCode, done.stdout];
}

function compress(data, ...level) {
  const [status, stream] = run("compress", data, level);
  same(status, DONE);
  same(inflate(stream), { status: STREAM_END, out: data, taken: stream });
  return stream;
}

// Its checksum is mended, so that the damage decides.
function damagedStream() {
  const start = below(SAMPLE.length);
  const data = SAMPLE.subarray(start, start + choice([0, 1, 5, 40, 300, 2000]));
  const body = deflate(data, { level: below(10), bits: RAW, strategy: below(5) });
  for (const _ of upTo(below(4))) body[below(Math.min(body.length, choice([3, 20, 80, 2000])))] ^= 1 << below(8);
  const { out, taken } = inflate(body, RAW) ?? { out: data, taken: body };
  return wrapped(taken, out);
}

const HELLO = join("hello world".repeat(1000));

const tests = {
  round_trips() {
    for (const data of [join(""), join("a"), HELLO, noise(300000), SAMPLE]) {
      for (const level of [[], [0], [1], [6], [9], [10]]) {
        const stream = compress(data, ...level);
        same(run("decompress", stream), [DONE, data]);
        same(run("decompress", join(stream, "x")), REFUSED);
        same(run("decompress", stream.subarray(0, -1)), REFUSED);
      }
    }
    same(run("round_trip", join(""), ["hello hello hello"]), [DONE, join("")]);
  },

