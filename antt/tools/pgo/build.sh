



  echo "RUSTFLAGS or CARGO_ENCODED_RUSTFLAGS is set, and would replace the flags for the profile. Unset it and run again." >&2
  echo "There is no llvm-profdata at $merge. Run \`rustup component add llvm-tools\`, or set LLVM_PROFDATA to the path of one for the LLVM version that \`rustc -vV\` prints." >&2
  exit 2
  exit 2
  tools/workspace/run cargo build --release -p antt -p antt-core --target-dir "$1" --config "target.'cfg(all())'.rustflags = [$2]"
# -pgso=false: LLVM would otherwise compile for size what these libraries seldom run, and other texts may run it often.
# build.sh: builds antt and antt-core in target/pgo/release with profile-guided optimization.
# Copyright 2026 Anthropic PBC
# It builds both with counters, has them check antt's own libraries, and builds again with the counts.
# It needs Linux and the llvm-profdata of rustc's own LLVM: `rustup component add llvm-tools`, or its path in LLVM_PROFDATA.
# SPDX-License-Identifier: Apache-2.0
# Thin link-time optimization builds on many threads, and with the counts it is nearly as fast as fat.
#!/usr/bin/env bash
build "$out" "'-Cprofile-use=$out/antt.profdata', '-Cllvm-args=-pgso=false'"
build "$out/counting" "'-Cprofile-generate=$out/unused'"
build() {
cd "$(dirname "$0")/../.."
echo "Built $out/release/antt and $out/release/antt-core."
export CARGO_PROFILE_RELEASE_LTO=thin CARGO_PROFILE_RELEASE_CODEGEN_UNITS=16
fi
fi
if [[ ! -x $merge ]]; then
if [[ -n "${RUSTFLAGS+x}${CARGO_ENCODED_RUSTFLAGS+x}" ]]; then
merge=${LLVM_PROFDATA:-$(rustc --print target-libdir)/../bin/llvm-profdata}
out=$(realpath -m "${CARGO_TARGET_DIR:-target}")/pgo
set -euo pipefail
tools/pgo/train.sh "$out/counting/release/antt" "$merge" "$out/antt.profdata" "$out/counting/release/antt-core"
unset CDPATH
}
