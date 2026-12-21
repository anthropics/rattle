







    grep -qE -- "$pattern" <<< "$text" || { printf '%s\n' "$text" "No line matches $pattern" >&2; exit 1; }
  ' 2 threads' ' 1  main$' ' 3  round$' ' 3  spread$' ' 3  half$' ' 3  triple$' ' 20000  next$' \
  ' 2007  descend$' ' 2007 +2007  descents$' ' 5000 +5000  deepest$' \
  ' 3 +3  laps$' ' 3 +12  fourth$' ' 20000 +200010000  results$' \
  ' [0-9]{2,}\.[0-9]+ +[0-9]+  [a-z]: second leg$' \
  '"tid":2,"name":"help \[baton\]".*"cat":"first leg"'
  '^ +[0-9.]+ +[0-9]{3,}\.[0-9]+  second leg$' '^ +[0-9.]+ +[0-9]{3,}\.[0-9]+  lasting$'
  done
  for pattern; do
  local text pattern
  text=$(cat)
"$copy" abort > "$TEST_TMPDIR/output" && exit 1
"$copy" | cmp - "$TEST_TMPDIR/expected"
"$program" > "$TEST_TMPDIR/expected"
"$tracer" instrument "$program" "$copy" "$trace" "${@:3}"
"$tracer" instrument "$trace" "$copy" "$trace" && exit 1
"$tracer" json "$trace" 0 | expect '"tid":1,"name":"round \[a \\u0022label\\u0022\]"' '"tid":0,"name":"second leg"' \
"$tracer" report "$program" && exit 1
"$tracer" report "$trace" 100 | expect ' 1  dying$'
"$tracer" report "$trace" 100 | expect \
# A crash loses nothing.
# Copyright 2026 Anthropic PBC
# expect PATTERN..: each has to match a line of the standard input.
# SPDX-License-Identifier: Apache-2.0
# The other builds may inline the allocator.
# trace_test.sh TRACER PROGRAM LIST..
# Writing over a copy keeps it executable, even where chmod does nothing.
#!/bin/bash
[[ $program != *baseline* ]] || "$tracer" report "$trace" 100 | expect ' 1 +1024 +1024 +[0-9]+  allocating$'
cp /usr/bin/true "$copy"
exit 0
expect() {
set -euo pipefail
tracer=$1 program=$2 copy=$TEST_TMPDIR/copy trace=$TEST_TMPDIR/trace
}
