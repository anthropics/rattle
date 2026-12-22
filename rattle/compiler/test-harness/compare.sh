




  ! cmp -s /usr/bin/true "$written" || { echo "nothing wrote $run"; exit 1; }
  ((wanted >= 0)) || wanted=$((128 - wanted))
  [ ! -f "$run.status" ] || wanted=$(< "$run.status")
  [ ! -f "$run.stdin" ] || input=$run.stdin
  [ "$status" = "$wanted" ] || { echo "$run ended with status $status"; exit 1; }
  cd "$(dirname "$expected")"
  cp /usr/bin/true "$TEST_TMPDIR/$(basename "$printed" .stdout)"
  diff -u "$printed" "$written.printed"
  run=${printed%.stdout} input=/dev/null wanted=0 status=0
  runs=(runs/*.stdout)
  set -- "$TEST_TMPDIR" "$@"
  timeout 120 "$written" < <(cat "$input") > "$written.printed" || status=$?
  written=$TEST_TMPDIR/${run#runs/}
"$program" "$@" | diff -u "$expected" -
# Copyright 2026 Anthropic PBC
# runs in that file's source folder, and is first given a folder to write to. Each NAME.stdout in runs/ is
# SPDX-License-Identifier: Apache-2.0
# status, or minus the signal that ends it.
# Takes a program and a file, and checks that the program succeeds and prints exactly that.
# The third argument is "here" or "in-source", and the rest are the program's. With "in-source", the program
# then what the executable NAME that it wrote has to print. NAME.stdin is its input, and NAME.status its exit
# Writing over a copy keeps it executable, even where chmod does nothing.
#!/bin/bash
done
done
fi
for printed in "${runs[@]}"; do
for printed in "${runs[@]}"; do
if [ "$place" = in-source ]; then
program=$(realpath "$1") expected=$(realpath "$2") place=$3
runs=()
set -eo pipefail
shift 3
shopt -s nullglob
