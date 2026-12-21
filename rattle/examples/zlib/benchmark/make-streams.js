#!/usr/bin/env bun
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// make-streams.js CORE JOB compresses the job's files for the decoders.
import { CODECS, STREAMS, run, streamOf } from "./codecs.js";

const files = JSON.parse(process.argv[3]);
