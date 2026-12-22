





    cat "$TEST_TMPDIR/log"
    echo "not refused for $3: $1"
    exit 1
  "./$script" > "$TEST_TMPDIR/log" 2>&1
  fi
  if run_with "$2" || ! grep -q "$3" "$TEST_TMPDIR/log"; then
  rm -f "$source"
  run_with "$2" || { cat "$TEST_TMPDIR/log"; echo "refused: $1"; exit 1; }
  sed "$1" <<< "$original" > "$source"
# check.sh SCRIPT SOURCE: the cache that a crate's .dev target keeps must not hide an edit.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The script reads its source from the runfiles, so edit a copy of those.
#!/bin/bash
cd "$TEST_TMPDIR/runfiles/$TEST_WORKSPACE"
cp -r "$TEST_SRCDIR" "$TEST_TMPDIR/runfiles"
echo 'an earlier theorem' > "$RATTLE_DEV_STATE/theorem"
export RATTLE_DEV_STATE=$TEST_TMPDIR/state
fails "a contract that breaks its caller's proof" '5s/≡ 1/≡ 2/; s/^    1$/    2/' '`same` has goals'
fails 'a body that breaks its contract' 's/^    1$/    2/' '`one` has goals'
fails() {
grep -q 'passes its trial' "$TEST_TMPDIR/log"
mkdir -p "$RATTLE_DEV_STATE"
original=$(cat "$source")
passes 'a new function' '$a pub fn added() {}'
passes 'that edit undone' ''
passes 'the source as it is' ''
passes() {
run_with() {
script=$1 source=$2
set -eu
test -n "$(ls "$RATTLE_DEV_STATE/theorem.cache")"
}
}
}
