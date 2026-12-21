#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# check.sh SCRIPT SOURCE: the cache that a crate's .dev target keeps must not hide an edit.
set -eu
script=$1 source=$2
export RATTLE_DEV_STATE=$TEST_TMPDIR/state

# The script reads its source from the runfiles, so edit a copy of those.
cp -r "$TEST_SRCDIR" "$TEST_TMPDIR/runfiles"
cd "$TEST_TMPDIR/runfiles/$TEST_WORKSPACE"
original=$(cat "$source")

run_with() {
  rm -f "$source"
  sed "$1" <<< "$original" > "$source"
  "./$script" > "$TEST_TMPDIR/log" 2>&1
}

passes() {
