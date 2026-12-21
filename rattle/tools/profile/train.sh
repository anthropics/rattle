#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# train.sh COMPILER SHARED EDITED LINES: has a counting compiler build the library and the tests' programs,
# and then write those lines of a profile, calls or functions, to SHARED/out.txt.
#
# Each command runs under $RUN_UNDER and writes to SHARED. The sources that are edited lie in EDITED.
# Programs that are refused train the reports of errors.
set -uo pipefail
cd "$(dirname "$0")/../.."
source bootstrap/steps.sh
: "${RUN_UNDER:?name a sandbox for the unproved compiler}"

compiler=$1 shared=$2 edited=$3
library=(core os access global alloc heap std)

# words STEP CRATE OUTPUT ARGUMENT..
words() {
  command=("$compiler" "$1" --library-crates core,os,access,heap,global,alloc,std --crate-name "$2"
    --output "$shared/$3" "${@:4}" --counts "$shared/all")
}

run() {
  words "$@"
  $RUN_UNDER "${command[@]}" &> /dev/null < /dev/null
}

# The library's crates that a folder's build file names.
below() {
  dependencies "$1" | sed -n 's|^library/\([a-z]*\)$|\1|p' | awk '!seen[$0]++'
}

# files EXTENSION CRATE..
files() {
  local crate
  for crate in "${@:2}"; do echo "$shared/$crate.$1"; done
}

interfaces() {
  local crate
  for crate in $(below "$1"); do
    echo --interface "$shared/$crate.rti" --codegen-interface "$shared/$crate.rtc"
  done
}

listed() {
  echo "$(name "$1")=$2/src/main.rt,$(below "$1" | paste -sd ,)"
}

built=() sources=()
for ((at = 0; at < ${#library[@]}; at++)); do
  crate=${library[at]} root=$PWD/library/${library[at]}/src/lib.rt
  run interface $crate $crate.rti --codegen-output "$shared/$crate.rtc" $(interfaces library/$crate) "$root"
  run object $crate $crate.rto --baseline $(interfaces library/$crate) "$root"
  run bodies $crate $crate.rtb $(interfaces library/$crate) "$root"
  run export $crate $crate.rtg "$shared/$crate.rtb"
  run object $crate $crate.rts "$shared/$crate.rtb" $(files rtg "${library[@]:0:at}")
  built+=("$crate=$shared/$crate.rti")
  sources+=("$crate=$root$(below library/$crate | sed 's/^/,/' | paste -sd '')")
done
run object alloc alloc.o3 -O3 $(files rtb alloc core os access global)
