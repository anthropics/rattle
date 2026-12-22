



      && awk '/^\[/ { keep = /^\[workspace\.package\]|^\[profile\./ } keep && !/^[[:space:]]*(#|$)/' "$MANIFEST" \
      && rustc --version
    sha256sum "$STORE"/src/{hint,life,pool,raw}.rs "$STORE"/src/{raw,life}/*.rs "$CRATE"/src/{lib,shelf}.rs "$CRATE"/{tests/*.rs,miri.sh} \
  echo "$BEFORE"
  echo "Miri passed with this key ($(cargo miri --version), $(rustc --version)): the tests under Stacked Borrows and under Tree Borrows, each with $COMMON; those with threads over seeds $SEEDS. Written by kernels/proved/miri.sh; a claim by whoever ran it, which the gate checks for staleness and cannot check for truth."
  echo "miri.sh: the files changed while Miri ran; nothing recorded. Run it again." >&2
  echo "miri.sh: this toolchain lacks the miri or the rust-src component. Run: rustup component add miri rust-src. On a machine that times antt, do so under a separate RUSTUP_HOME." >&2
  echo "usage: kernels/proved/miri.sh [key]" >&2
  exit 0
  exit 1
  exit 2
  exit 2
  key
  local stacked
  MIRIFLAGS="$COMMON $1 -Zmiri-tree-borrows" cargo miri test -q -p antt-proved-store -p antt-proved --lib --tests -- "${@:2}"
  MIRIFLAGS="$COMMON $1" cargo miri test -q -p antt-proved-store -p antt-proved --lib --tests -- "${@:2}" &
  stacked=$!
  wait "$stacked"
  {
  || { command -v rustup >/dev/null && ! rustup component list --installed | grep '^rust-src' >/dev/null; }; then
  } | sha256sum | cut -d' ' -f1
#
#   kernels/proved/miri.sh       # run; when green, record it in kernels/proved/miri-checked (commit it)
#   kernels/proved/miri.sh key   # print the key, which devloop.sh compares with the record; needs no Miri
# (a fresh directory, so that no other checkout's program is run)
# (no address is used twice, so that a tree which has ended cannot be read as a newer one)
# aliasing models. A tree holds an address as a number, so provenance is not strict. crates/antt-appendvec/miri.sh says where to run it.
# Copyright 2026 Anthropic PBC
# Miri over the unsafe code of the proved kernel: the tests of antt-proved-store and small sessions of this crate, under both
# shellcheck source=/dev/null
# SPDX-License-Identifier: Apache-2.0
# The files that make, lend and empty heaps, their tests and this script; the edition, the profiles and the compiler.
# With the flags $1, the tests that the other arguments choose, under the two models side by side.
#!/usr/bin/env bash
[[ ! -f tools/workspace/workspace.toml ]] || MANIFEST=tools/workspace/workspace.toml
BEFORE=$(key)
both "" --skip threads
both "-Zmiri-many-seeds=$SEEDS" threads
both() {
CARGO_TARGET_DIR=$(mktemp -d "${TMPDIR:-/tmp}/antt-proved-miri.XXXXXX")
cd "$(dirname "$0")/../.."
COMMON="-Zmiri-permissive-provenance -Zmiri-symbolic-alignment-check -Zmiri-address-reuse-rate=0"
CRATE=kernels/proved STORE=kernels/proved/store
echo "miri green (the proved kernel); recorded in $RECORD: key $BEFORE"
export CARGO_TARGET_DIR
fi
fi
fi
fi
if ! cargo miri --version >/dev/null 2>&1 \
if [[ "$(key)" != "$BEFORE" ]]; then
if [[ $# -eq 1 && $1 == key ]]; then
if [[ $# -ne 0 ]]; then
key() {
MANIFEST=Cargo.toml
own_workspace
RECORD=$CRATE/miri-checked
SEEDS=0..8
set -euo pipefail
source tools/workspace/own-workspace.sh
trap 'rm -rf -- "$CARGO_TARGET_DIR"; leave_own_workspace' EXIT
unset CARGO_UNSTABLE_FINE_GRAIN_LOCKING CARGO_BUILD_BUILD_DIR
{
}
}
} >"$RECORD"
