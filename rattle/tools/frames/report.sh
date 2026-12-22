












          if (start[n] <= offset && offset < start[n] + size[n]) place = sprintf("0x%x", address[n] + offset - start[n])
        for (n in start)
        printf "%s\t%s\t%.2f\t%s\n", part[1], part[2], 100 * sums[key] / totals[part[1]], part[3] size
        size = part[2] ~ /^5/ ? sprintf(" (%.0f KiB)", lines[part[1], part[3]] / 16) : ""
        split(key, part, "\t")
      add("1. By its own code", stack[depth])
      add("3. With the library code that it inlines", stack[at])
      add("5. By crate, with the size of the 64-byte lines that have samples", crate)
      counts[$2 "\t" place] += $1
      crate = stack[1]
      depth = split($4, stack, ";")
      file = substr($0, index($0, "(") + 1)
      for (at = 1; at <= depth; at++) if (!seen[stack[at]]++) add("2. With what is inlined into it", stack[at])
      for (at = depth; at > 1 && stack[at] ~ /^(core|os|access|heap|global|alloc|std)::/; at--);
      for (key in sums) {
      if (!is_sampled[$1, int(hex($2) / 64)]++) lines[$1, crate]++
      if (!sub(/::.*/, "", crate)) next
      if (at < depth) add("4. By inlined call of the library", stack[at] " > " stack[at + 1])
      if (file == ENVIRON["COPY"])
      offset = match(file, /\+0x[0-9a-f]+\)$/) ? hex(substr(file, RSTART + 1, RLENGTH - 2)) : 0
      place = "(" file ")"
      split("", seen)
      sub(/(\+0x[0-9a-f]+)?\)$/, "", file)
      sub(/:$/, "", $2)
      totals[$1] += $3
      }
    END {
    END { for (key in counts) printf "%s\t%.0f\n", key, counts[key] }' "$work/segments" -
    function add(table, row) { sums[$1 "\t" table "\t" row] += $3 }
    NR == FNR && /^0x/ { place = $0; line = 0; next }
    NR == FNR { if (line++ % 2 == 0) { sub(/#[0-9a-f]+$/, ""); stack[place] = $0 (line > 1 ? ";" stack[place] : "") }; next }
    NR == FNR { start[NR] = hex($1); address[NR] = hex($2); size[NR] = hex($3); next }
    {
    {
    { echo "report.sh: $profile has no sample in $copy" >&2; exit 1; }
    { print $0 "\t" ($2 in stack ? stack[$2] : $2) }' - "$work/samples"
    }
    }
    }'
  !shown[$1, $2]++ { printf "\n%s: %s\n", $1, $2 }
  awk -F '\t' "$HEX"'
  awk -F '\t' '{ sums[$1 ";" $4] += $3 } END { for (key in sums) printf "%s %.0f\n", key, sums[key] }' "$work/stacks" | sort
  cut -f 2 "$work/samples" | grep ^0x | sort -u > "$work/addresses" ||
  exit
  for (at = 1; at <= length(text); at++) number = 16 * number + index("123456789abcdef", substr(text, at, 1))
  llvm-addr2line --exe "$copy" --addresses --functions --inlines < "$work/addresses" | awk -F '\t' '
  perf script --input "$profile" --hide-call-graph --fields period,event,ip,dso,dsoff | COPY=$copy awk "$HEX"'
  readelf --segments --wide "$copy" | awk '$1 == "LOAD" { print $2, $3, $5 }' > "$work/segments"
  return number
  shown[$1, $2] <= rows + 0 { printf "%7.2f%%  %s\n", $3, $4 }'
  sub(/^0x/, "", text)
#
# Adds each place's stack.
# COPY is what `frames` printed, and has to be the file that ran. With ROWS as `stacks`, this prints
# Copyright 2026 Anthropic PBC
# each event's inlined stacks instead, outermost first, with their counts.
# Prints an event, a count and a place, which is an address in the copy or another file's name.
# Prints an event, a table's title, a share and a row's name.
# report.sh PROFILE COPY [ROWS]: sums a profile from `perf record` by source function, for each of its events.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
[ $# -ge 2 ] || { echo "usage: report.sh PROFILE COPY [ROWS|stacks]" >&2; exit 2; }
export LC_ALL=C DEBUGINFOD_URLS=
fi
HEX='function hex(text, at, number) {
if [ "$rows" = stacks ]; then
profile=$1 copy=$(realpath "$2") rows=${3:-25}
samples > "$work/samples"
samples() {
set -euo pipefail
shares < "$work/stacks" | sort -t $'\t' -k 1,2 -k 3,3nr | awk -F '\t' -v rows="$rows" '
shares() {
trap 'rm -rf "$work"' EXIT
with_stacks > "$work/stacks"
with_stacks() {
work=$(mktemp -d)
}
}
}
}'
