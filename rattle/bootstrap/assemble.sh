#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# assemble.sh OUTPUT: compiles the MIR in this folder's module Whole, a `Source`, to an executable.
#
# The program has the statics that it reaches, or those whose ids are in the file `statics`, in order.

set -euo pipefail
shopt -s inherit_errexit

here=$(dirname "$(realpath "$0")") output=$(realpath "$1")
export imports=$here/imports
source "$here/modules.sh"
rm -f "$output"

# Hints for the backend, which checks them. Each round surveys the items that the last one found.
survey() {
  echo "$2" | evaluate "$1" 'List String' "${@:3}"
  tr ';' '\n' < "$1" | grep -oE '(needs|code|stub|missing|constant|data|zeros|local) [^"]*[^" ]' > "$1.lines" || [ $? = 1 ]
}
survey_batch() { survey "Survey$1" "survey Whole [ $(paste -sd, "$1") ]" Whole; }
export -f survey survey_batch

rm -f _* Survey* Entries* Piece* Count src/{StepSurvey,StepPiece,Entries}*
sed -Ei '/Survey|Piece|Entries|Compiled/d' src/Lib.antt
survey SurveyRuntime "survey_runtime"
survey SurveyMain "first_need Whole" Whole
[ ! -e statics ] || sed 's/^/needs static_item /' statics > SurveyStatics.lines
: > seen
for ((round = 1000; ; round++)); do
  sed -n 's/^needs //p' Survey*.lines | sort -u | comm -23 - seen > new
  [ -s new ] || break
  count=$(wc -l < new)
  echo "survey: $count items" >&2
  sort -o seen seen new
  lines=$(((count + JOBS - 1) / JOBS))
  split --lines=$((lines < 40 ? 40 : lines > ${BATCH:=300} ? BATCH : lines)) new "_${round}_"
  printf '%s\n' "_${round}_"* | each survey_batch
done

# Each line has an item's kind, hash, size, alignment and count of pointers, and then the item.
cat Survey*.lines | grep -v '^needs' | sort -u | sort -s -k2,2n > items
if grep '^missing' items | cut -d' ' -f6- | sed 's/^/error: the program needs, and has no MIR or layout for, /' | grep . >&2; then exit 1; fi
if cut -d' ' -f2 items | uniq -d | sed 's/^/error: two items have the hash /' | grep . >&2; then exit 1; fi
grep '^stub' items | cut -d' ' -f6- > stubs || :
echo "$(wc -l < stubs) functions aren't compiled, and overflow if they are called; $PWD/stubs lists them" >&2

# Writes a module of entries for each batch, and the term for the hints.
awk -v batch="$BATCH" -v bytes="${BATCH_BYTES:-300000}" '
  function pages(size) { return (int(size / 4096) + 1) * 4096 }
  function entries(low, high,   middle) {
    if (low > high) return "no_entries"
    middle = int((low + high) / 2)
    return "(entry " entries(low, middle - 1) " " key[middle] " (at (" item[middle] ") " offset[middle] ") " entries(middle + 1, high) ")"
  }
  function batches(low, high,   middle) {
    if (low == high) return term[low]
    middle = int((low + high + 1) / 2)
    return "(split " batches(low, middle - 1) " " first_key[middle] " " start[middle] " " batches(middle, high) ")"
  }
