#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Miri over the unsafe code of the proved kernel: the tests of antt-proved-store and small sessions of this crate, under both
# aliasing models. A tree holds an address as a number, so provenance is not strict. crates/antt-appendvec/miri.sh says where to run it.
#
#   kernels/proved/miri.sh       # run; when green, record it in kernels/proved/miri-checked (commit it)
#   kernels/proved/miri.sh key   # print the key, which devloop.sh compares with the record; needs no Miri
set -euo pipefail
cd "$(dirname "$0")/../.."
CRATE=kernels/proved STORE=kernels/proved/store
RECORD=$CRATE/miri-checked
MANIFEST=Cargo.toml
[[ ! -f tools/workspace/workspace.toml ]] || MANIFEST=tools/workspace/workspace.toml

# The files that make, lend and empty heaps, their tests and this script; the edition, the profiles and the compiler.
key() {
  {
    sha256sum "$STORE"/src/{hint,life,pool,raw}.rs "$STORE"/src/{raw,life}/*.rs "$CRATE"/src/{lib,shelf}.rs "$CRATE"/{tests/*.rs,miri.sh} \
      && awk '/^\[/ { keep = /^\[workspace\.package\]|^\[profile\./ } keep && !/^[[:space:]]*(#|$)/' "$MANIFEST" \
      && rustc --version
  } | sha256sum | cut -d' ' -f1
}
if [[ $# -eq 1 && $1 == key ]]; then
  key
  exit 0
fi
if [[ $# -ne 0 ]]; then
  echo "usage: kernels/proved/miri.sh [key]" >&2
  exit 2
fi

if ! cargo miri --version >/dev/null 2>&1 \
  || { command -v rustup >/dev/null && ! rustup component list --installed | grep '^rust-src' >/dev/null; }; then
