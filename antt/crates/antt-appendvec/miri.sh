#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Miri over antt-appendvec, antt's own unsafe code that antt-terms depends on: its tests run under
# both aliasing models (Stacked Borrows, Tree Borrows) with strict provenance, symbolic alignment
# checking, Miri's data-race detector and its weak-memory emulation, over sixteen scheduler
# seeds. The flags are fixed here: a MIRIFLAGS of the caller's is replaced, not extended. What
# the run shows and what it cannot: docs/parallelism.md, "Tested how".
#
#   crates/antt-appendvec/miri.sh       # run; when green, record what was checked in
#                                       # crates/antt-appendvec/miri-checked (commit it)
#   crates/antt-appendvec/miri.sh key   # print the key of the crate as it stands (devloop.sh
#                                       # compares it with the recorded one; needs no Miri)
#
# WHERE: a Linux workstation or VM (it needs sha256sum, as devloop.sh does), after
# `rustup component add miri rust-src`. On a machine that times antt use a separate RUSTUP_HOME:
# with rust-src present rustc embeds other source paths in every crate it builds, which moves
# the layout of the binaries. Four minutes to half an hour, by the machine's load.
set -euo pipefail
cd "$(dirname "$0")/../.."
RECORD=crates/antt-appendvec/miri-checked
MANIFEST=Cargo.toml LOCK=Cargo.lock
[[ ! -f tools/workspace/workspace.toml ]] || MANIFEST=tools/workspace/workspace.toml LOCK=tools/workspace/workspace.lock

# What a Miri verdict is a verdict ON: every file of the crate but the record, what Bazel alone reads and the manifest's comments (this script
# counts, and so does a stray file, which errs the safe way); what the crate takes from the
# workspace manifest — the [workspace.package] table (its edition), the [profile.*] tables (debug
# assertions, overflow checks) and the libc entry (its features), comments apart, so that another
# crate's new dependency there costs nobody a Miri run —; libc's locked version (the crate's one
# dependency; a second would want its stanza here too); and the compiler's version, which is
# Miri's and the standard library's too. (Not cargo configuration
# outside the workspace manifest — a .cargo/config.toml above it, RUSTFLAGS or CARGO_PROFILE_*
# in the environment — which whoever runs this answers for.)
key() {
  {
    find crates/antt-appendvec \( -type f -o -type l \) ! -path "$RECORD" ! -name BUILD.bazel ! -path crates/antt-appendvec/Cargo.toml -print0 \
      | LC_ALL=C sort -z | xargs -0 sha256sum \
      && awk '/^[[:space:]]*\[/ { bazel = /^\[+package\.metadata\./ } !bazel && !/^[[:space:]]*(#|$)/' crates/antt-appendvec/Cargo.toml \
      && awk '
        # the tables kept whole; the libc entry kept to its end, be it one line, an inline table
        # broken over several, or a [workspace.dependencies.libc] table
        /^\[/ { keep = /^\[workspace\.package\]|^\[profile\.|^\[workspace\.dependencies\.libc\]/; libc = 0 }
        /^libc[[:space:]]*=/ { libc = 1 }
        (keep || libc) && !/^[[:space:]]*(#|$)/ { print }
        libc && !/[{\[,][[:space:]]*(#.*)?$/ { libc = 0 }' "$MANIFEST" \
      && grep -A3 '^name = "libc"$' "$LOCK" \
      && rustc --version
  } | sha256sum | cut -d' ' -f1
}
if [[ $# -eq 1 && $1 == key ]]; then
  key
  exit 0
fi
if [[ $# -ne 0 ]]; then
  echo "usage: crates/antt-appendvec/miri.sh [key]" >&2
