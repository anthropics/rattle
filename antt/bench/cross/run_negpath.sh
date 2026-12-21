#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Run the negPath benchmark (bench/cross/README.md) on antt, cctt and cubical Agda.
#
#   run_negpath.sh CASE_DIR CCTT_BENCH_DIR OUT_TSV REPS [n …]      (n defaults to 1000 10000 100000 1000000)
#
# Binaries from the environment, absolute paths: ANTT=… CCTT=… AGDA=…  (unset = skip that system).
# ANTT_FLAGS as in run.sh (default: the step limit lifted — the transport at n = 10⁴ is already
# about a million kernel steps, at 10⁶ a hundred million, past the checker's default of fifty million).
# Rows as run.sh's, with case = <form>_<n>: antt_nf (antt nf FILE tN), antt_conv (check a file
# whose last definition decides the answer by conversion), cctt_nf (cctt FILE nf test: its
# "Normalized in" line is the detail), cctt_elab (cctt FILE on ‹test := val N›: elaboration only,
# which computes nothing — recorded to show that), cctt_conv (cctt FILE on ‹test : val N = false
# := refl›), agda_conv (BoolBenchN.agda: test = refl), and the bases (antt_base: the nf file
# merely checked; cctt_base; agda_base).
set -u
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
[[ $# -ge 4 ]] || { sed -n '2,12p' "$0"; exit 2; }
# absolute, because the cctt and Agda runs cd into their directories before appending their row
CASE_DIR=$(realpath -e "$1") || exit 2; CCTT_BENCH=$(realpath -e "$2") || exit 2; OUT=$(realpath -m "$3"); REPS=$4; shift 4
TIMEOUT=${TIMEOUT:-600}
# (--no-cache: --step-limit alone leaves the cache on, and a repetition would time a warm one)
read -r -a antt_flags <<< "${ANTT_FLAGS---no-cache --step-limit 1000000000000}"
sizes=("$@"); [[ ${#sizes[@]} -eq 0 ]] && sizes=(1000 10000 100000 1000000)
ulimit -s unlimited 2>/dev/null || true   # as run.sh: the same main-thread stack for every system
trap 'exit 130' INT
tmp=$(mktemp)
[[ -s "$OUT" ]] || printf 'system\tcase\trep\twall_s\tuser_s\tsys_s\tmaxrss_kb\texit\tload1\tdetail\n' > "$OUT"

one() { # system case rep -- cmd…
  local sys=$1 c=$2 rep=$3; shift 3
  local log; log=$(mktemp)
  local load1; load1=$(cut -d' ' -f1 /proc/loadavg)
  # MEMCAP_GB caps the benchmarked process's resident memory (rsscap.sh, beside this script) so
