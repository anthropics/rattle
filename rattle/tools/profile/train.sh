













    --output "$shared/$3" "${@:4}" --counts "$shared/all")
    echo --interface "$shared/$crate.rti" --codegen-interface "$shared/$crate.rtc"
    echo >&$to
    edit $round "$copy/src/main.rt"
    read -r -u $from
  $RUN_UNDER "${command[@]}" &> /dev/null < /dev/null
  ((count % 20 != 12)) || { by_edits "$folder" --baseline; by_edits "$folder"; }
  ((count % 40 != 5)) || run "${whole[@]}" "${sources[@]}" "$(listed "$folder" "$PWD/$folder")"
  0 | 2) run "${whole[@]}" --baseline "${built[@]}" "$(listed "$folder" "$PWD/$folder")" ;;
  1) printf '\nfn trained(n: u32) -> u32 {\n    n / 2000\n}\n' >> "$2" ;;
  1) run "${whole[@]}" "${built[@]}" "$(listed "$folder" "$PWD/$folder")" ;;
  2) sed -i 's|n / 2000|n / 3000|' "$2" ;;
  3) by_steps "$folder" ;;
  3) printf '\n#[derive(Clone, Copy)]\nstruct Trained {\n    n: u32,\n}\n' >> "$2" ;;
  4) sed -i 's|fn trained(n: u32) -> u32|fn trained(n: u64) -> u64|' "$2" ;;
  5) printf '\n// A comment.\n' >> "$2" ;;
  6) sed -i 's|n / 3000|not_in_scope|' "$2" ;;
  7) sed -i 's|not_in_scope|n / 4000|' "$2" ;;
  [ -f "$folder/BUILD.bazel" ] || continue
  built+=("$crate=$shared/$crate.rti")
  case $((count % 4)) in
  case $1 in
  command=("$compiler" "$1" --library-crates core,os,access,heap,global,alloc,std --crate-name "$2"
  coproc $RUN_UNDER "${command[@]}" 2> /dev/null
  copy=$(mktemp -d -p "$edited")
  count=$((count + 1))
  cp -rL "$1/src" "$copy"
  crate=${library[at]} root=$PWD/library/${library[at]}/src/lib.rt
  dependencies "$1" | sed -n 's|^library/\([a-z]*\)$|\1|p' | awk '!seen[$0]++'
  done
  done
  echo "$(name "$1")=$2/src/main.rt,$(below "$1" | paste -sd ,)"
  esac
  esac
  eval "exec ${COPROC[1]}>&-"
  exec {from}<&"${COPROC[0]}" {to}>&"${COPROC[1]}"
  exec {to}>&- {from}<&-
  folder=${root%/src/main.rt}
  for crate in "${@:2}"; do echo "$shared/$crate.$1"; done
  for crate in $(below "$1"); do
  for round in {1..7}; do
  local copy round from to
  local crate
  local crate
  local crate=$(name "$1") root=$PWD/$1/src/main.rt
  read -r -u $from
  run bodies $crate $crate.rtb $(interfaces library/$crate) "$root"
  run bodies $crate app.rtb $(interfaces "$1") "$root"
  run export $crate $crate.rtg "$shared/$crate.rtb"
  run interface $crate $crate.rti --codegen-output "$shared/$crate.rtc" $(interfaces library/$crate) "$root"
  run link $crate app --unproved $(files rto app "${library[@]}")
  run link $crate app --unproved $(files rts app "${library[@]}")
  run object $crate $crate.rto --baseline $(interfaces library/$crate) "$root"
  run object $crate $crate.rts "$shared/$crate.rtb" $(files rtg "${library[@]:0:at}")
  run object $crate app.rto --baseline $(interfaces "$1") "$root"
  run object $crate app.rts "$shared/app.rtb" $(files rtg "${library[@]}")
  sources+=("$crate=$root$(below library/$crate | sed 's/^/,/' | paste -sd '')")
  wait
  whole=(build "$(name "$folder")" app --unproved --threads 1)
  words "$@"
  words build "$(name "$1")" app --unproved --incremental --threads 1 "${@:2}" "${built[@]}" "$(listed "$1" "$copy")"
#
# and then write those lines of a profile, calls or functions, to SHARED/out.txt.
# by_edits FOLDER OPTION.. An incremental build prints a line after each round, and starts the next on a
# by_steps FOLDER
# Copyright 2026 Anthropic PBC
# Each command runs under $RUN_UNDER and writes to SHARED. The sources that are edited lie in EDITED.
# edit ROUND FILE
# files EXTENSION CRATE..
# line of input.
# Programs that are refused train the reports of errors.
# SPDX-License-Identifier: Apache-2.0
# The library's crates that a folder's build file names.
# train.sh COMPILER SHARED EDITED LINES: has a counting compiler build the library and the tests' programs,
# words STEP CRATE OUTPUT ARGUMENT..
#!/bin/bash
$RUN_UNDER "$compiler" "$4" --output "$shared/out.txt" --counts "$shared/all"
: "${RUN_UNDER:?name a sandbox for the unproved compiler}"
below() {
built=() sources=()
by_edits() {
by_steps() {
cd "$(dirname "$0")/../.."
compiler=$1 shared=$2 edited=$3
count=0
done
done
edit() {
files() {
for ((at = 0; at < ${#library[@]}; at++)); do
for root in $(find library/std/tests tests/{dialect,language,library,programs} -path '*/src/main.rt' | sort); do
interfaces() {
library=(core os access global alloc heap std)
listed() {
run object alloc alloc.o3 -O3 $(files rtb alloc core os access global)
run() {
set -uo pipefail
source bootstrap/steps.sh
trap '' PIPE
words() {
}
}
}
}
}
}
}
}
}
