#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// Makes corpus/SET/FILE from sources, and checks it against corpus.sha256.
import { ok } from "assert";
import { $, Glob } from "bun";
import fs from "fs";
import path from "path";
import zlib from "zlib";

const LONGEST = 32 << 20;

const find = pattern => [...new Glob("sources/" + pattern).scanSync()].filter(it => fs.lstatSync(it).isFile()).sort();
function joined(pattern, read) {
  const files = find(pattern);
  ok(files.length, pattern);
  return Buffer.concat(files.map(it => read(it)));
}
const whole = pattern => joined(pattern, fs.readFileSync);
const unzipped = pattern => zlib.gunzipSync(whole(pattern));
const lines = list => Buffer.from(list.map(it => it + "\n").join(""));

// What the encoder of each PNG image gave to deflate.
const pixels = pattern =>
  joined(pattern, file => {
    const [bytes, stream] = [fs.readFileSync(file), []];
    for (let at = 8; at < bytes.length; at += bytes.readUInt32BE(at) + 12) {
      const chunk = bytes.subarray(at + 4, at + 8 + bytes.readUInt32BE(at));
      if (chunk.toString("latin1", 0, 4) === "IDAT") stream.push(chunk.subarray(4));
    }
    return zlib.inflateSync(Buffer.concat(stream));
  });

const pages = String(unzipped("crawl/*")).trimEnd().split("\n").map(it => JSON.parse(it));
const alignments = unzipped("python3-nanoget-examples/**/alignment.bam.gz");

const heldOut = {
  "binary-cargo": whole("cargo/usr/bin/cargo"),
  "binary-classes": await $`bsdtar -xOf ${find("scala/**/scala-compiler*.jar")} "*.class"`.bytes(),
  "binary-libwebkit": whole("libwebkit*/**/libwebkit2gtk-4.1.so*"),
  "binary-libxml2": whole("libxml2/**/libxml2.so*"),
  "binary-mariadbd": whole("mariadb*/usr/sbin/mariadbd"),
  "binary-sunpinyin": whole("sunpinyin-data/**/lm_sc.t3g"),
  "genomics-illumina.fq": unzipped("seqprep-data/**/multiplex_bad_contam_1.fq.gz"),
  "genomics-nanopore.fq": unzipped("python3-nanoget-examples/**/reads.fastq.gz"),
  "genomics-reads.bam": zlib.gunzipSync(unzipped("drop-seq-testdata/**/human_mouse_smaller.bam.gz")),
  "genomics-reads.sam": await $`samtools view --with-header --no-PG - < ${alignments}`.bytes(),
  "genomics-rrna.fa": whole("microbiomeutil-data/**/rRNA16S.gold.fasta"),
  "json-counties": whole("us-atlas/*/counties-10m.json"),
  "json-ec2": whole("python3-botocore/**/ec2/2016-11-15/service-2.json"),
  "json-languages": whole("iso-codes/**/iso_639-3.json"),
