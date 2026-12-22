
  "${FILES[@]/%/.ll}"
  cargo rustc --quiet -p "$crate" --lib -- --emit=llvm-ir="$dir/$crate.ll" -C symbol-mangling-version=v0 || exit 2
  rm -f "$dir/$crate.ll"
# (a build does not make a missing .ll again, so clean first; the files are named here, since cargo's own layout varies)
# Builds the crates that CRATES names as recursion_audit.py wants them and runs it on them: README.md.
# Copyright 2026 Anthropic PBC
# so the call graph matches the source. In directories of its own, so that other builds' products stay.
# SPDX-License-Identifier: Apache-2.0
# status: recursion_audit.py's, or 2 if it could not build
# usage: tools/recursion-audit/audit.sh [DIR]   (DIR, for the build: default target/recursion-audit under antt's root)
# Without optimization, so that nothing is inlined but what is marked #[inline(always)], as the stack checks are,
#!/usr/bin/env bash
[[ -z $dir || $dir == /* ]] || dir=$PWD/$dir
cargo clean --quiet "${CRATES[@]/#/--package=}" || exit 2
cd "$(dirname "$0")/../.." || exit 2
CRATES+=(antt-proved antt-proved-kernel antt-proved-store)
CRATES=(antt-terms antt-judge antt-bytes antt-elab antt-formats antt-text antt-refiner antt-tactics antt-tree antt-values)
dir=${1:-}
dir=${dir:-$PWD/target/recursion-audit}
done
export CARGO_PROFILE_DEV_OPT_LEVEL=0 CARGO_PROFILE_DEV_DEBUG=false CARGO_PROFILE_DEV_CODEGEN_UNITS=1
export CARGO_TARGET_DIR="$dir/target" CARGO_BUILD_BUILD_DIR="$dir/build"
FILES=("${CRATES[@]/#/$dir/}")
for crate in "${CRATES[@]}"; do
python3 tools/recursion-audit/recursion_audit.py --allowed tools/recursion-audit/allowed.txt --list-allowed-unused \
set -uo pipefail
