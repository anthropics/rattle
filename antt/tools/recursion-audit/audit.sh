#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Builds the crates that CRATES names as recursion_audit.py wants them and runs it on them: README.md.
# usage: tools/recursion-audit/audit.sh [DIR]   (DIR, for the build: default target/recursion-audit under antt's root)
# status: recursion_audit.py's, or 2 if it could not build
set -uo pipefail
dir=${1:-}
[[ -z $dir || $dir == /* ]] || dir=$PWD/$dir
cd "$(dirname "$0")/../.." || exit 2
dir=${dir:-$PWD/target/recursion-audit}
# Without optimization, so that nothing is inlined but what is marked #[inline(always)], as the stack checks are,
# so the call graph matches the source. In directories of its own, so that other builds' products stay.
