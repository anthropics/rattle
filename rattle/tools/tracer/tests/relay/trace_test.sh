#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# trace_test.sh TRACER PROGRAM LIST..
set -euo pipefail

tracer=$1 program=$2 copy=$TEST_TMPDIR/copy trace=$TEST_TMPDIR/trace

# expect PATTERN..: each has to match a line of the standard input.
expect() {
  local text pattern
  text=$(cat)
  for pattern; do
    grep -qE -- "$pattern" <<< "$text" || { printf '%s\n' "$text" "No line matches $pattern" >&2; exit 1; }
  done
}

# Writing over a copy keeps it executable, even where chmod does nothing.
cp /usr/bin/true "$copy"
"$tracer" instrument "$program" "$copy" "$trace" "${@:3}"
"$program" > "$TEST_TMPDIR/expected"
