#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# report.sh PROFILE COPY [ROWS]: sums a profile from `perf record` by source function, for each of its events.
#
# COPY is what `frames` printed, and has to be the file that ran. With ROWS as `stacks`, this prints
# each event's inlined stacks instead, outermost first, with their counts.
set -euo pipefail
[ $# -ge 2 ] || { echo "usage: report.sh PROFILE COPY [ROWS|stacks]" >&2; exit 2; }

profile=$1 copy=$(realpath "$2") rows=${3:-25}
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export LC_ALL=C DEBUGINFOD_URLS=

HEX='function hex(text, at, number) {
  sub(/^0x/, "", text)
  for (at = 1; at <= length(text); at++) number = 16 * number + index("123456789abcdef", substr(text, at, 1))
  return number
}'

# Prints an event, a count and a place, which is an address in the copy or another file's name.
samples() {
  readelf --segments --wide "$copy" | awk '$1 == "LOAD" { print $2, $3, $5 }' > "$work/segments"
  perf script --input "$profile" --hide-call-graph --fields period,event,ip,dso,dsoff | COPY=$copy awk "$HEX"'
    NR == FNR { start[NR] = hex($1); address[NR] = hex($2); size[NR] = hex($3); next }
    {
      file = substr($0, index($0, "(") + 1)
      offset = match(file, /\+0x[0-9a-f]+\)$/) ? hex(substr(file, RSTART + 1, RLENGTH - 2)) : 0
      sub(/(\+0x[0-9a-f]+)?\)$/, "", file)

      place = "(" file ")"
      if (file == ENVIRON["COPY"])
        for (n in start)
          if (start[n] <= offset && offset < start[n] + size[n]) place = sprintf("0x%x", address[n] + offset - start[n])
      sub(/:$/, "", $2)
      counts[$2 "\t" place] += $1
    }
    END { for (key in counts) printf "%s\t%.0f\n", key, counts[key] }' "$work/segments" -
}

# Adds each place's stack.
with_stacks() {
  cut -f 2 "$work/samples" | grep ^0x | sort -u > "$work/addresses" ||
    { echo "report.sh: $profile has no sample in $copy" >&2; exit 1; }

