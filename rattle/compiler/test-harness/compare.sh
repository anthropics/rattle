#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes a program and a file, and checks that the program succeeds and prints exactly that.
# The third argument is "here" or "in-source", and the rest are the program's. With "in-source", the program
# runs in that file's source folder, and is first given a folder to write to. Each NAME.stdout in runs/ is
# then what the executable NAME that it wrote has to print. NAME.stdin is its input, and NAME.status its exit
# status, or minus the signal that ends it.
set -eo pipefail
shopt -s nullglob

program=$(realpath "$1") expected=$(realpath "$2") place=$3
shift 3
runs=()
if [ "$place" = in-source ]; then
  cd "$(dirname "$expected")"
  set -- "$TEST_TMPDIR" "$@"
  runs=(runs/*.stdout)
fi
