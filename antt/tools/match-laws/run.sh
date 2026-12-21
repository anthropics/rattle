#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh BIN WORK [YARD]: both laws of the compiler of matches under one program (README.md). The last line begins MATCH-LAWS GREEN or RED.
set -u
export PYTHONDONTWRITEBYTECODE=1
T=$(cd "$(dirname "$0")" && pwd); B=$1; W=$2; YARD=${3:-}; L=run; red=0
say_red() { echo "RED: $*"; red=1; }
# holds FILE PATTERN WHAT: red unless a line of FILE matches
holds() { grep -qE "$2" "$1" || say_red "$3"; }
[[ -z "$(ls -A "$W" 2> /dev/null)" ]] || { echo "MATCH-LAWS RED: $W is not empty; old reports would be scored again"; exit 1; }
mkdir -p "$W/law1" "$W/sieve"
for set in dim wide old own; do
  bash "$T/law2/full.sh" "$W/law2" $set $L "$B" > "$W/law2-$set.txt" || say_red "Law 2, $set: a step failed"
  grep -E '^(LAW 2|THE SCORE|NO SCORE)' "$W/law2-$set.txt"
  holds "$W/law2-$set.txt" '^THE SCORE: of [1-9][0-9]* admitted bases, 0 fail the law' "Law 2, $set: the law fails"
  holds "$W/law2-$set.txt" 'files without a report: v 0, e 0; files with a panic: v 0, e 0' "Law 2, $set: a file with no report, or a panic"
done
