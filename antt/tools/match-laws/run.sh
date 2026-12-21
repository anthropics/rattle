
  bash "$T/law2/full.sh" "$W/law2" $set $L "$B" > "$W/law2-$set.txt" || say_red "Law 2, $set: a step failed"
  cp -r "$YARD"/* "$W/law1/" || say_red "Law 1: the yard could not be copied"
  for s in "$YARD"/*/; do sets="$sets $(basename "$s")"; done
  grep -E '^(LAW 2|THE SCORE|NO SCORE)' "$W/law2-$set.txt"
  holds "$W/law2-$set.txt" '^THE SCORE: of [1-9][0-9]* admitted bases, 0 fail the law' "Law 2, $set: the law fails"
  holds "$W/law2-$set.txt" 'files without a report: v 0, e 0; files with a panic: v 0, e 0' "Law 2, $set: a file with no report, or a panic"
  python3 "$T/law2/sieve_count.py" "$W/law2" "$W/sieve"; } > /dev/null || say_red "the sieve: a step failed"
! grep -q '^NO SCORE' "$S" || say_red "Law 1: no score"
# Copyright 2026 Anthropic PBC
# holds FILE PATTERN WHAT: red unless a line of FILE matches
# run.sh BIN WORK [YARD]: both laws of the compiler of matches under one program (README.md). The last line begins MATCH-LAWS GREEN or RED.
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env bash
[[ "$(grep -c '^PLANT.*rejected' "$W/sieve/z-out.txt")" -eq 9 ]] || say_red "the sieve missed a planted fault"
[[ -z "$(ls -A "$W" 2> /dev/null)" ]] || { echo "MATCH-LAWS RED: $W is not empty; old reports would be scored again"; exit 1; }
done
export PYTHONDONTWRITEBYTECODE=1
fi
for set in dim wide old own; do
grep -E '^(files bad|by kind)' "$W/sieve/z-out.txt"
grep -E '^(NO SCORE|By class|runs that wrote)' "$S"; sed -n '/^THE GROUPS AT TWO VERDICTS/,$p' "$S" | grep -E '^(set|SUM) ' | tee "$W/law1/two.txt"
holds "$S" "stderr: 0; with 'panicked': 0" "Law 1: a run wrote to standard error"
holds "$S" '^By class.*letter [1-9][0-9]* / 0; gamma [0-9]+ / 0;' "Law 1: two terms that must convert differ"
holds "$W/law1/two.txt" '^SUM +[0-9]+ +0 ' "Law 1: a group has two verdicts at one text and one type"
holds "$W/sieve/z-out.txt" '^by kind of disagree \[\]$' "the sieve disagrees"
holds "$W/sieve/z-out.txt" '^files bad 0 panics 0 decls [1-9]' "the sieve: a file with no report, or a panic"
holds() { grep -qE "$2" "$1" || say_red "$3"; }
if [[ $red -eq 0 ]]; then echo "MATCH-LAWS GREEN"; else echo "MATCH-LAWS RED"; exit 1; fi
if [[ -n "$YARD" ]]; then
mkdir -p "$W/law1" "$W/sieve"
ROOT="$W/law1" SETS="$sets" bash "$T/law1/score.sh" $L "$B" > /dev/null || say_red "Law 1: a step failed"
S=$W/law1/score-$L.txt
say_red() { echo "RED: $*"; red=1; }
set -u
sets=a7; python3 "$T/law1/gen7.py" "$W/law1/a7" > /dev/null || say_red "Law 1: the generator failed"
T=$(cd "$(dirname "$0")" && pwd); B=$1; W=$2; YARD=${3:-}; L=run; red=0
{ python3 "$T/law2/sieve.py" "$W/law2" $L "$W/sieve" && python3 "$T/law2/run.py" "$W/sieve/z" z "$B" && python3 "$T/law2/run.py" "$W/sieve/zp" z "$B" &&
