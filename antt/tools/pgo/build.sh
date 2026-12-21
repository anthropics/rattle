#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# build.sh: builds antt and antt-core in target/pgo/release with profile-guided optimization.
# It builds both with counters, has them check antt's own libraries, and builds again with the counts.
# It needs Linux and the llvm-profdata of rustc's own LLVM: `rustup component add llvm-tools`, or its path in LLVM_PROFDATA.
set -euo pipefail
unset CDPATH
cd "$(dirname "$0")/../.."

merge=${LLVM_PROFDATA:-$(rustc --print target-libdir)/../bin/llvm-profdata}
if [[ ! -x $merge ]]; then
  echo "There is no llvm-profdata at $merge. Run \`rustup component add llvm-tools\`, or set LLVM_PROFDATA to the path of one for the LLVM version that \`rustc -vV\` prints." >&2
  exit 2
fi
if [[ -n "${RUSTFLAGS+x}${CARGO_ENCODED_RUSTFLAGS+x}" ]]; then
