



        # broken over several, or a [workspace.dependencies.libc] table
        # the tables kept whole; the libc entry kept to its end, be it one line, an inline table
        (keep || libc) && !/^[[:space:]]*(#|$)/ { print }
        /^\[/ { keep = /^\[workspace\.package\]|^\[profile\.|^\[workspace\.dependencies\.libc\]/; libc = 0 }
        /^libc[[:space:]]*=/ { libc = 1 }
        libc && !/[{\[,][[:space:]]*(#.*)?$/ { libc = 0 }' "$MANIFEST" \
      && awk '
      && grep -A3 '^name = "libc"$' "$LOCK" \
      && rustc --version
    sha256sum "$CRATE/src/raw.rs" "$CRATE/src/raw/tests.rs" "$CRATE/miri.sh" \
  both "$road" "" ""
  both "$road" threads "-Zmiri-many-seeds=$SEEDS"
  echo "$BEFORE"
  echo "== miri $road"
  echo "Miri passed on src/raw.rs with this key on $(date -u +%Y-%m-%d) ($(cargo miri --version), $(rustc --version)): its tests under Stacked Borrows and under Tree Borrows, with and without tools/cfg/any-unix.toml, each with $COMMON; those with threads over seeds $SEEDS. Written by kernels/judge/miri.sh; a claim by whoever ran it, which the gate checks for staleness and cannot check for truth."
  echo "miri.sh: the files changed while Miri ran; nothing recorded. Run it again." >&2
  echo "miri.sh: this toolchain lacks the miri or the rust-src component. Run: rustup component add miri rust-src. On a machine that times antt, do so under a separate RUSTUP_HOME." >&2
  echo "usage: kernels/judge/miri.sh [key]" >&2
  exit 0
  exit 1
  exit 2
  exit 2
  key
  local road=$1 flags=$3 stacked
  MIRIFLAGS="$COMMON $flags -Zmiri-tree-borrows" cargo miri test -q -p antt-judge --lib ${road:+"$road"} "raw::tests::$2"
  MIRIFLAGS="$COMMON $flags" cargo miri test -q -p antt-judge --lib ${road:+"$road"} "raw::tests::$2" &
  stacked=$!
  wait "$stacked"
  {
  || { command -v rustup >/dev/null && ! rustup component list --installed | grep '^rust-src' >/dev/null; }; then
  } | sha256sum | cut -d' ' -f1
#
#   kernels/judge/miri.sh       # run; when green, record it in kernels/judge/miri-checked (commit it)
#   kernels/judge/miri.sh key   # print the key, which devloop.sh compares with the record; needs no Miri
# (a fresh directory, so that no other checkout's program is run)
# Copyright 2026 Anthropic PBC
# Miri over src/raw.rs, the crate's file of unsafe code: its own tests (src/raw/tests.rs), under both aliasing
# models, on Linux's road and on that of other systems. crates/antt-appendvec/miri.sh says where to run it.
# shellcheck source=/dev/null
# SPDX-License-Identifier: Apache-2.0
# The tests whose names hold $2, on the road $1, under the two models side by side.
# The two files and this one, and of the workspace what antt-appendvec's key takes. The crate's other files cost no run.
#!/usr/bin/env bash
[[ ! -f tools/workspace/workspace.toml ]] || MANIFEST=tools/workspace/workspace.toml LOCK=tools/workspace/workspace.lock
BEFORE=$(key)
both() {
CARGO_TARGET_DIR=$(mktemp -d "${TMPDIR:-/tmp}/antt-judge-miri.XXXXXX")
cd "$(dirname "$0")/../.."
COMMON="-Zmiri-strict-provenance -Zmiri-symbolic-alignment-check"
CRATE=kernels/judge
done
echo "miri green (antt-judge's raw.rs); recorded in $RECORD: key $BEFORE"
export CARGO_TARGET_DIR
fi
fi
fi
fi
for road in "" "--config=tools/cfg/any-unix.toml"; do
if ! cargo miri --version >/dev/null 2>&1 \
if [[ "$(key)" != "$BEFORE" ]]; then
if [[ $# -eq 1 && $1 == key ]]; then
if [[ $# -ne 0 ]]; then
key() {
MANIFEST=Cargo.toml LOCK=Cargo.lock
own_workspace
RECORD=$CRATE/miri-checked
SEEDS=0..16
set -euo pipefail
source tools/workspace/own-workspace.sh
trap 'rm -rf -- "$CARGO_TARGET_DIR"; leave_own_workspace' EXIT
unset CARGO_UNSTABLE_FINE_GRAIN_LOCKING CARGO_BUILD_BUILD_DIR
{
}
}
} >"$RECORD"
