













    "$program" || status=$?
    [ $status = "$1" ] || { echo "$program exited with $status at depth $depth"; exit 1; }
    echo "let inner = Level$level { inner };"
    echo "let Level$level { inner } = inner;"
    echo "struct Level$level { inner: Level$((level - 1)) }"
    status=0
    { echo "$3 at depth $2 should say: $1"; cat errors; exit 1; }
  ! step "$2" "$3" refused "${@:4}" 2> errors && grep -qF -- "$1" errors ||
  "$rattle" "$2" --crate-name app --threads 8 --max-type-depth "$1" --output "$3" "${@:4}"
  "$rattle" mir --library-crates core --crate-name core --max-type-depth "$depth" --output core.mir "$core"
  [ "$runs" = run ] || return 0
  cmp layouts other-layouts
  cp bodies built.rtb
  done
  done
  done
  done
  echo 'fn main() -> u8 { let inner = 7;'
  echo 'fn pass<T>(value: T) -> T { value }'
  echo 'inner }'
  echo 'let inner = pass(inner);'
  echo 'struct Level1 { inner: u8 }'
  exit_with 7 ./*.exe
  for ((level = $1; level >= 1; level--)); do
  for ((level = 1; level <= $1; level++)); do
  for ((level = 2; level <= $1; level++)); do
  for program in "${@:2}"; do
  grep -q "^$outcome" outcome
  grep -qx 'returned 7' outcome
  if grep -E 'declined|failed a check' notes; then exit 1; fi
  local level
  local program status
  logic+=(--logic "$1=$(realpath -s "$2")")
  mixed="was built with \`--max-type-depth $depth\`"
  other=$((depth + 1))
  refuses "bodies $mixed" $other export bodies
  refuses "bodies $mixed" $other object bodies
  refuses "bodies $mixed" $other verdict "${logic[@]}" --bodies bodies typing
  refuses "built.rtb $mixed" $other build --unproved -O3 app=built.rti
  refuses "mir $mixed" $other interpret mir
  refuses "object $mixed" $other imports object
  refuses "object $mixed" $other link --unproved object
  refuses "specialized $mixed" $other link --unproved specialized
  refuses 'nests too deeply' $((depth - 1)) object --baseline app.rt
  shift 2
  step "$depth" interpret outcome core.mir mir
  step "$depth" mir mir --interface core.rti "$here/nested.rt"
  step $depth bodies bodies app.rt
  step $depth build baseline.exe --unproved --baseline app=app.rt
  step $depth build dev.exe --unproved app=app.rt
  step $depth build o3.exe --unproved -O3 --whole-program app=built.rti 2> notes
  step $depth codegen-interface layouts app.rt
  step $depth contracts contracts "${logic[@]}" app.rt
  step $depth export export bodies
  step $depth interpret outcome mir
  step $depth link linked.exe --unproved object
  step $depth link specialized.exe --unproved specialized
  step $depth mir mir app.rt
  step $depth object object --baseline app.rt
  step $depth object specialized bodies
  step $depth theorem theorem "${logic[@]}" --contracts contracts app.rt
  step $depth typing typing "${logic[@]}" theorem
  step $depth verdict proved-baseline.exe "${logic[@]}" --baseline typing
  step $depth verdict proved-dev.exe "${logic[@]}" --no-fallback --bodies bodies typing
  step $depth verdict proved-o3.exe "${logic[@]}" -O3 --whole-program --bodies bodies typing
  step $other codegen-interface other-layouts app.rt
  write_program $depth > app.rt
"$rattle" interface --library-crates core --crate-name core --output core.rti "$core"
# A program that passes a value of this depth through generic code, and returns 7.
# Builds and proves programs in each way, at type depths below and above the default. It runs the
# Copyright 2026 Anthropic PBC
# executables only if its last argument is `run`.
# exit_with STATUS PROGRAM...
# refuses MESSAGE DEPTH STEP ARGUMENT...
# SPDX-License-Identifier: Apache-2.0
# step DEPTH STEP OUTPUT ARGUMENT...
# This program builds a type of depth 300 as it runs, and overflows if that is too deep.
#!/bin/bash
300 returned 0'
cd "$work"
core=$here/../../library/core/src/lib.rt
done
done
done <<< '299 aborted
exit_with() {
for depth in 12 160; do
here=$(realpath -s "$(dirname "$0")")
logic=(--logic-hashes "$(realpath -s "$LOGIC_HASHES")")
mkdir -p "$work"
rattle=$(realpath -s "$RATTLE")
refuses() {
runs=${1:-}
set -euo pipefail
shift
step() {
while (($# > 1)); do
while read -r depth outcome; do
work=$1
write_program() {
}
}
}
}
