#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# bench/measure.sh — repeatable timing/memory table for the evaluator's benchmark set.
#
#   bench/measure.sh BIN [RUNS]          # BIN = a release 'antt' binary; RUNS defaults to 5
#   EXTRA="f1.antt f2.antt" ...          # extra files, each measured as 'antt check FILE'
#   PERF=1 ...                           # also perf-record nat-rec n64kR and memo-shared, top 20
#
# Per workload, RUNS runs under /usr/bin/time. Columns: wall-clock time (lower median, with
# min–max), user+sys CPU time (lower median), "admit": the sum of the per-item admission times
# 'antt check --timings' reports — wall-clock too, just without process start-up, parsing and
# printing (lower median) and peak resident set size (max over runs; for a multi-file row, the
# largest single process, not a sum; MB = KiB/1000, as bench/README.md counts). Wall,
# cpu and admit all move with the machine's load, so measure the two binaries being compared
# back to back and quote ranges; peak RSS barely moves.
#
# To compare a change: build base and change into two binaries (separate CARGO_TARGET_DIRs,
# same flags — the repo's .cargo/config.toml sets -Ctarget-cpu for x86-64, so build both from
# inside the checkout) and run this on each. Paths must not contain spaces or quotes. If the base
# tree comes from `git archive`, touch its sources before building into a target directory that
# has built anything before: archive stamps every file with the commit time, and cargo then takes
# an older build for fresh — the "base" binary silently stays whatever was built there last.
set -euo pipefail
shopt -s inherit_errexit # the $(…) re-runs below fail the script too, not just the timed runs
BIN=$(realpath -e "${1:?usage: bench/measure.sh BIN [RUNS]}")
RUNS=${2:-5}
EXTRA_FILES=()
for f in ${EXTRA:-}; do EXTRA_FILES+=("$(realpath -e "$f")"); done
cd "$(dirname "$0")/.."
TIME=/usr/bin/time
TMP=$(mktemp -d /tmp/measure-XXXX)
trap 'rm -rf "$TMP"' EXIT
label='(set-up)'
trap 'echo "measure.sh: failed at line $LINENO, workload $label" >&2' ERR

workloads=()
workloads+=("nat-rec n64k|nf bench/nat-rec.core.antt n64k")
workloads+=("nat-rec n64kR|nf bench/nat-rec.core.antt n64kR")
workloads+=("memo-shared|check bench/memo-shared.core.antt")
# every accept fixture, one process each, in sequence — the sum is the workload
ACCEPT=$(find fixtures/accept -name '*.antt' | sort | tr '\n' ' ')
workloads+=("fixtures/accept ($(wc -w <<<"$ACCEPT") files)|@each check $ACCEPT")
if [[ -d bench/workload ]]; then
  for f in $(find bench/workload -name '*.antt' | sort); do workloads+=("$f|check $f"); done
fi
for f in "${EXTRA_FILES[@]}"; do workloads+=("$(basename "$f")|check $f"); done

