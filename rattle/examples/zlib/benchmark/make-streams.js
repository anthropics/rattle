

    await Bun.write(streamOf(file, stream, "raw"), output.subarray(2, -4));
    await Bun.write(streamOf(file, stream, "zlib"), output);
  const [codec, level] = stream.split(":");
  const program = codec + CODECS[codec].builds[0];
  for (const { file, output } of run(program, "compress-zlib", level, files, file => file)) {
  }
#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// make-streams.js CORE JOB compresses the job's files for the decoders.
// SPDX-License-Identifier: Apache-2.0
const files = JSON.parse(process.argv[3]);
for (const stream of STREAMS) {
import { CODECS, STREAMS, run, streamOf } from "./codecs.js";
}
