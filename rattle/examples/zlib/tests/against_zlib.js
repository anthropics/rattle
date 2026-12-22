



























        const part = data.subarray(0, size);
        const stream = compress(data, ...level);
        const stream = deflate(part, { level });
        if (size > 0) same(run("sized", stream, [part.length - 1]), [TOO_SMALL, join("")]);
        same(run("decompress", join(stream, "x")), REFUSED);
        same(run("decompress", stream), [DONE, data]);
        same(run("decompress", stream.subarray(0, -1)), REFUSED);
        same(run("sized", stream, [part.length]), [DONE, part]);
      [deflate(SAMPLE), join(short, "x"), join(short.subarray(0, -1), [0])],
      const data = join(noise(2048), ...Array(20).fill(noise(size)));
      const data = noise(size);
      const done = inflate(stream);
      for (const [data, level] of [[SAMPLE, 0], [SAMPLE, 6], [HELLO, 6]]) {
      for (const level of [1, 2, 3]) ok(compress(data, level).length <= 1.05 * deflate(data, { level }).length);
      for (const level of [[], [0], [1], [6], [9], [10]]) {
      for (const level of upTo(11)) ok(compress(data, level).length <= 6 + size + 5 * (Math.floor(size / 65535) + 1));
      for (const packet of packets) fs.writeSync(ends[1], packet);
      for (let level = 4; level <= 10; level++) ok(compress(word, level).length <= deflate(word).length);
      fs.closeSync(ends[1]);
      pipe2: returning("int", "ptr", "int"),
      return done?.taken.length == stream.length ? framed(done.out) : join([255, 255, 255, 255]);
      same(readFrom(ends[0]), join(...packets));
      same(readFrom(fs.openSync(path)), fs.readFileSync(path));
      same(run("decompress", join(wrong, stream.subarray(2))), REFUSED);
      socketpair: returning("int", "int", "int", "int", "ptr"),
      upTo(1 << 16).map(header => join([header >> 8, header & 255], short.subarray(2))),
      upTo(50000).map(damagedStream),
      upTo(short.length).map(end => short.subarray(0, end)),
      }
      }
    ].flat();
    const [UNIX, SEQPACKET, ends] = [1, 5, new Int32Array(2)];
    const answers = streams.map(stream => {
    const body = join(...upTo(SAMPLE.length, 5000).map(part), deflate(join(""), { bits: RAW }));
    const data = noise(3000000);
    const data = SAMPLE.subarray(0, 100000);
    const framed = data => join(new Uint32Array([data.length]).buffer, data);
    const full = fs.openSync("/dev/full", "w");
    const inPackets = (...packets) => {
    const libc = dlopen("libc.so.6", {
    const part = at => deflate(SAMPLE.subarray(at, at + 5000), { bits: RAW, strategy: below(5), flush: SYNC_FLUSH });
    const readFrom = source => inflate(run("compress", source)[1]).out;
    const short = deflate(join("hi"));
    const stream = deflate(HELLO);
    const streams = [
    const zeros = Buffer.alloc(300 << 20);
    for (const data of [join(""), join("a"), HELLO, noise(300000), SAMPLE]) {
    for (const end of upTo(stream.length)) same(run("decompress", stream.subarray(0, end)), REFUSED);
    for (const level of upTo(10)) same(compress(join("x"), level)[1], deflate(join("x"), { level })[1]);
    for (const level of upTo(11)) same(compress(data, level).subarray(2), compress(data, 0).subarray(2));
    for (const path of [samplePath, "/proc/sys/kernel/pid_max"]) {
    for (const size of [0, 1, 2, 100, 322, 400, 5000, 70000]) {
    for (const size of [0, 1, 5, 100, 32768, 65534, 65535, 65536, 131070, 300000]) {
    for (const size of upTo(8).map(it => 20000 + it)) {
    for (const word of [fibonacci, thueMorse]) {
    for (const wrong of ["zlib", "11", "20", "100", "-1", "06", ""]) same(compress(data, wrong), compress(data, 6));
    for (const wrong of [[0x77, 0x09], [0x88, 0x1c], [0x78, 0x9d], [0x78, 0x20]]) {
    for (let bits = 9; bits <= 15; bits++) same(run("decompress", deflate(HELLO, { bits })), [DONE, HELLO]);
    inPackets(SAMPLE.subarray(0, 100000), SAMPLE.subarray(0, 100));
    inPackets(SAMPLE.subarray(0, 8192));
    let [before, fibonacci, thueMorse] = [join("a"), join("ab"), join("b")];
    ok(run("decompress", run("compress", zeros, [1])[1])[1].equals(zeros));
    same(libc.pipe2(ends, fs.constants.O_DIRECT), 0);
    same(libc.socketpair(UNIX, SEQPACKET, 0, ends), 0);
    same(run("compress", full), [CALL_FAILED, join("")]);
    same(run("compress", join("x"), [], full)[0], CALL_FAILED);
    same(run("decompress", join(stream.subarray(0, -1), [0])), REFUSED);
    same(run("decompress", wrapped(body, SAMPLE)), [DONE, SAMPLE]);
    same(run("reference", Buffer.concat(streams.map(framed))), [DONE, Buffer.concat(answers)]);
    same(run("round_trip", join(""), ["hello hello hello"]), [DONE, join("")]);
    while (fibonacci.length < 1 << 20) [before, fibonacci] = [fibonacci, join(fibonacci, before)];
    while (thueMorse.length < 1 << 20) thueMorse = join(thueMorse, thueMorse.map(it => it ^ 1));
    }
    }
    }
    }
    }
    }
    }
    }).symbols;
    });
    };
  adler32: returning("u64", "u64", "ptr", "u32"),
  console.log(name, "passed");
  const [state, held] = [new BigUint64Array(14), join(input, [0])];
  const [status, stream] = run("compress", data, level);
  const body = deflate(data, { level: below(10), bits: RAW, strategy: below(5) });
  const data = SAMPLE.subarray(start, start + choice([0, 1, 5, 40, 300, 2000]));
  const done = Bun.spawnSync([`${folder}/${program}/${program}`, ...words.map(String)], { stdin, stdout });
  const done = code(stream, start, it => libz.inflate(it, FINISH), libz.inflateEnd);
  const start = below(SAMPLE.length);
  const start = it => libz.deflateInit2_(it, level, 8, bits, 8, strategy, VERSION, it.byteLength);
  const start = it => libz.inflateInit2_(it, bits, VERSION, it.byteLength);
  const status = step(state);
  const trailer = Buffer.alloc(4);
  const { out, taken } = inflate(body, RAW) ?? { out: data, taken: body };
  deflate: returning("int", "ptr", "int"),
  deflateEnd: returning("int", "ptr"),
  deflateInit2_: returning("int", "ptr", "int", "int", "int", "int", "int", "ptr", "int"),
  end(state);
  for (const _ of upTo(below(4))) body[below(Math.min(body.length, choice([3, 20, 80, 2000])))] ^= 1 << below(8);
  headers_and_trailers() {
  if (skipped.includes(name)) continue;
  inflate: returning("int", "ptr", "int"),
  inflateEnd: returning("int", "ptr"),
  inflateInit2_: returning("int", "ptr", "int", "ptr", "int"),
  kinds_of_blocks() {
  kinds_of_files() {
  no_room_to_spare() {
  reference() {
  repeated_noise() {
  repetitive_words() {
  return [done.exitCode, done.stdout];
  return code(data, start, it => libz.deflate(it, flush), libz.deflateEnd).out;
  return done.status == STREAM_END ? done : null;
  return join([0x78, 0x9c], body, trailer);
  return stream;
  return wrapped(taken, out);
  return { status, out: join(room.subarray(0, Number(state[5]))), taken: held.subarray(0, Number(state[2])) };
  round_trips() {
  same(inflate(stream), { status: STREAM_END, out: data, taken: stream });
  same(start(state), 0);
  same(status, DONE);
  sizes() {
  state.set([ptr(held), input.length, 0, ptr(room), room.length, 0].map(BigInt));
  test();
  trailer.writeUInt32BE(Number(libz.adler32(1, join(data, [0]), data.length)));
  wrong_levels() {
  },
  },
  },
  },
  },
  },
  },
  },
  },
  },
#!/usr/bin/env bun
// ---- The programs
// ---- zlib
// A z_stream's words begin with next_in, avail_in, total_in, next_out, avail_out and total_out.
// against_zlib.js FOLDER SAMPLE [SKIPPED].. tests the programs against the system's zlib.
// Copyright 2026 Anthropic PBC
// FOLDER has each executable as NAME/NAME, as Bazel lays them out.
// Its checksum is mended, so that the damage decides.
// SAMPLE is any file of a few megabytes. SKIPPED is the name of a test to leave out.
// SPDX-License-Identifier: Apache-2.0
// The output and the bytes that it took, if the input starts with a stream.
const [DONE, CALL_FAILED, INVALID, TOO_SMALL] = [0, 1, 2, 3];
const [folder, samplePath, ...skipped] = process.argv.slice(2);
const [installed] = String(Bun.spawnSync(["/sbin/ldconfig", "-p"]).stdout).match(/\/\S*\/libz\.so\.1$/m);
const [SYNC_FLUSH, FINISH, STREAM_END, RAW] = [2, 4, 1, -15];
const below = n => ((seed = (Math.imul(seed, 1664525) + 1013904223) >>> 0) / 2 ** 32 * n) | 0;
const choice = list => list[below(list.length)];
const HELLO = join("hello world".repeat(1000));
const join = (...parts) => Buffer.concat(parts.map(it => Buffer.from(it)));
const libz = dlopen(installed, {
const noise = size => Buffer.alloc(size).map(() => below(256));
const REFUSED = [INVALID, Buffer.alloc(0)];
const returning = (returns, ...args) => ({ returns, args });
const room = Buffer.alloc(2 * SAMPLE.length + (1 << 24));
const SAMPLE = fs.readFileSync(samplePath);
const tests = {
const upTo = (end, step = 1) => Array.from({ length: Math.ceil(end / step) }, (_, i) => i * step);
const VERSION = Buffer.from("1\0");
for (const [name, test] of Object.entries(tests)) {
function code(input, start, step, end) {
function compress(data, ...level) {
function damagedStream() {
function deflate(data, { level = 6, bits = 15, strategy = 0, flush = FINISH } = {}) {
function inflate(stream, bits = 15) {
function run(program, stdin, words = [], stdout = "pipe") {
function wrapped(body, data) {
import fs from "fs";
import { deepStrictEqual as same, ok } from "assert";
import { dlopen, ptr } from "bun:ffi";
let seed = 1;
}
}
}
}
}
}
}
}
}).symbols;
};
