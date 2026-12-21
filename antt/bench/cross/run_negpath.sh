


                        && one cctt "cctt_elab_$n" "$rep" "$CCTT" "negPath_${n}_nf.cctt")
      # and was killed at a 256 GiB limit at 10⁵: CCTT_CONV_MAX_N (default 10⁴ — lower it, or set
      # cctt's conversion spelling took about a minute and ≈60 GB resident at n = 10⁴
      # MEMCAP_GB, on a machine with less memory than that) caps it rather than the OOM killer
      (cd "$CASE_DIR/agda-cubical" && rm -rf _build && one agda "agda_conv_$n" "$rep" "$AGDA" "BoolBench$n.agda")
      (cd "$CCTT_BENCH" && one cctt "cctt_nf_$n" "$rep" "$CCTT" "negPath_${n}_nf.cctt" nf test \
      if [[ "$n" -le "${CCTT_CONV_MAX_N:-10000}" ]]; then (cd "$CCTT_BENCH" && one cctt "cctt_conv_$n" "$rep" "$CCTT" "negPath_${n}_conv.cctt"); fi
      one antt "antt_conv_$n" "$rep" "$ANTT" check "${antt_flags[@]}" "$CASE_DIR/antt/negpath_${n}_conv.core.antt"
      one antt "antt_nf_$n"   "$rep" "$ANTT" nf    "${antt_flags[@]}" "$CASE_DIR/antt/negpath_${n}_nf.core.antt" "t$n"
    # AGDA_MAX_N caps Agda's sizes (its larger ones run for many minutes); _build holds only these
    # files' interfaces — the cubical library's are prebuilt and read-only in the store
    fi
    fi
    fi
    if [[ -n "${AGDA:-}" ]] && [[ "$n" -le "${AGDA_MAX_N:-1000000}" ]]; then
    if [[ -n "${ANTT:-}" ]]; then
    if [[ -n "${CCTT:-}" ]]; then
  # MEMCAP_GB caps the benchmarked process's resident memory (rsscap.sh, beside this script) so
  # that a runaway system is killed (exit 137) instead of growing to the machine's limit
  /usr/bin/time -f '%e\t%U\t%S\t%M' -o "$tmp" timeout -k 30 "$TIMEOUT" "${cap[@]}" "$@" > "$log" 2>&1
  done
  for n in "${sizes[@]}"; do
  if [[ $ec -ne 0 ]] && [[ $ec -ne 124 ]]; then detail="FAILED: $(tail -3 "$log" | tr '\n\t' '  ' | head -c 300)"; fi
  if [[ -n "${AGDA:-}" ]]; then (cd "$CASE_DIR/agda-cubical" && rm -rf _build && one agda agda_base "$rep" "$AGDA" BoolBenchBase.agda); fi
  if [[ -n "${ANTT:-}" ]]; then one antt antt_base "$rep" "$ANTT" check "${antt_flags[@]}" "$CASE_DIR/antt/negpath_1000_nf.core.antt"; fi
  if [[ -n "${CCTT:-}" ]]; then (cd "$CCTT_BENCH" && one cctt cctt_base "$rep" "$CCTT" negPath_base.cctt); fi
  local cap=(); [[ -n "${MEMCAP_GB:-}" ]] && cap=(bash "$HERE/rsscap.sh" "$MEMCAP_GB")
  local detail; detail=$(grep -E 'Normalized in|elaboration time|^λ c\. |^(true|false)$' "$log" | tr '\n\t' '  ' | head -c 200)
  local ec=$?
  local load1; load1=$(cut -d' ' -f1 /proc/loadavg)
  local log; log=$(mktemp)
  local sys=$1 c=$2 rep=$3; shift 3
  printf '%s\t%s\t%s\t%s\t%s\t%s\t%s\n' "$sys" "$c" "$rep" "$(tail -1 "$tmp")" "$ec" "$load1" "$detail" >> "$OUT"
  rm -f "$log"
#
#
#   run_negpath.sh CASE_DIR CCTT_BENCH_DIR OUT_TSV REPS [n …]      (n defaults to 1000 10000 100000 1000000)
# "Normalized in" line is the detail), cctt_elab (cctt FILE on ‹test := val N›: elaboration only,
# (--no-cache: --step-limit alone leaves the cache on, and a repetition would time a warm one)
# := refl›), agda_conv (BoolBenchN.agda: test = refl), and the bases (antt_base: the nf file
# about a million kernel steps, at 10⁶ a hundred million, past the checker's default of fifty million).
# absolute, because the cctt and Agda runs cd into their directories before appending their row
# ANTT_FLAGS as in run.sh (default: the step limit lifted — the transport at n = 10⁴ is already
# Binaries from the environment, absolute paths: ANTT=… CCTT=… AGDA=…  (unset = skip that system).
# Copyright 2026 Anthropic PBC
# merely checked; cctt_base; agda_base).
# Rows as run.sh's, with case = <form>_<n>: antt_nf (antt nf FILE tN), antt_conv (check a file
# Run the negPath benchmark (bench/cross/README.md) on antt, cctt and cubical Agda.
# SPDX-License-Identifier: Apache-2.0
# which computes nothing — recorded to show that), cctt_conv (cctt FILE on ‹test : val N = false
# whose last definition decides the answer by conversion), cctt_nf (cctt FILE nf test: its
#!/usr/bin/env bash
[[ $# -ge 4 ]] || { sed -n '2,12p' "$0"; exit 2; }
[[ -s "$OUT" ]] || printf 'system\tcase\trep\twall_s\tuser_s\tsys_s\tmaxrss_kb\texit\tload1\tdetail\n' > "$OUT"
CASE_DIR=$(realpath -e "$1") || exit 2; CCTT_BENCH=$(realpath -e "$2") || exit 2; OUT=$(realpath -m "$3"); REPS=$4; shift 4
done
echo "wrote $OUT"
for rep in $(seq 1 "$REPS"); do
HERE=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
one() { # system case rep -- cmd…
read -r -a antt_flags <<< "${ANTT_FLAGS---no-cache --step-limit 1000000000000}"
rm -f "$tmp"
set -u
sizes=("$@"); [[ ${#sizes[@]} -eq 0 ]] && sizes=(1000 10000 100000 1000000)
TIMEOUT=${TIMEOUT:-600}
tmp=$(mktemp)
trap 'exit 130' INT
ulimit -s unlimited 2>/dev/null || true   # as run.sh: the same main-thread stack for every system
}
