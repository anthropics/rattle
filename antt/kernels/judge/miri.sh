#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Miri over src/raw.rs, the crate's file of unsafe code: its own tests (src/raw/tests.rs), under both aliasing
# models, on Linux's road and on that of other systems. crates/antt-appendvec/miri.sh says where to run it.
#
#   kernels/judge/miri.sh       # run; when green, record it in kernels/judge/miri-checked (commit it)
#   kernels/judge/miri.sh key   # print the key, which devloop.sh compares with the record; needs no Miri
set -euo pipefail
cd "$(dirname "$0")/../.."
CRATE=kernels/judge
RECORD=$CRATE/miri-checked
MANIFEST=Cargo.toml LOCK=Cargo.lock
[[ ! -f tools/workspace/workspace.toml ]] || MANIFEST=tools/workspace/workspace.toml LOCK=tools/workspace/workspace.lock

# The two files and this one, and of the workspace what antt-appendvec's key takes. The crate's other files cost no run.
key() {
  {
    sha256sum "$CRATE/src/raw.rs" "$CRATE/src/raw/tests.rs" "$CRATE/miri.sh" \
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
  echo "usage: kernels/judge/miri.sh [key]" >&2
  exit 2
fi

