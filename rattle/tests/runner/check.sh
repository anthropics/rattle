#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Tests the test runner, in the folder that it is given. It runs unproved programs, so it needs a sandbox.
set -eu
RATTLE=$(realpath -s "$RATTLE")
here=$(realpath -s "$(dirname "$0")")
mkdir -p "$1"
cd "$1"

below=(--interface core.rti --codegen-interface core.rtc --interface std.rti --codegen-interface std.rtc)

# library FOLDER NAME ROOT [OPTION]..: writes everything that a library ships.
library() {
  mkdir -p "$1"
  for step in interface:rti codegen-interface:rtc mir:rtm 'object --baseline:rto'; do
    $RATTLE ${step%:*} --crate-name "$2" --library-crates "$2" --output "$1/$2.${step#*:}" "${@:3}"
  done
}

test_list() {
  $RATTLE test-list --crate-name "$1" --output "$1.tests" "${below[@]}" "$2"
}

# harness CRATE ROOT
harness() {
  local tested=(--interface "$1.rti" --codegen-interface "$1.rtc")

  $RATTLE object --baseline --crate-name harness --output harness.rto "${below[@]}" "${tested[@]}" "$here/../../bazel/harness/$2.rt" &&
    $RATTLE link --unproved --crate-name harness --output "$1.$2.unproved" {core,os,access,heap,global,alloc,std,"$1",harness}.rto
}

run_tests() {
  test_list "$1" "$2" &&
    library . "$1" "$2" --tests "${below[@]}" &&
    harness "$1" plain &&
    harness "$1" with_io &&
