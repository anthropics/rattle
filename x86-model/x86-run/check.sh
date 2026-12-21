#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Builds the runner, boots a tiny kernel and compares the output and status of a few programs with native runs.
# BUILD_ONLY skips the runs, and BOOT_ONLY all but the boots.
set -e
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "The runner needs x86-64 Linux."; exit 1; }
export LC_ALL=C  # some systems map a file of 200 MB for other locales, which is slow on the model
cd "$(dirname "$0")"
if [ -n "${SUDO_USER:-}" ] && [ "$(stat -c %u .)" != "$(id -u)" ]; then echo "Run this without sudo."; exit 1; fi
lake build --wfail
if grep -nwE "sorry|axiom|native_decide|unsafe|_unsafe_rec|implemented_by" -r X86Run X86Run.lean; then exit 1; fi
if grep -nwE "extern|csimp" -r X86Run/Boot X86Run/Fast; then exit 1; fi
[ -z "$BUILD_ONLY" ] || exit 0
runner=$PWD/.lake/build/bin/x86-run examples=$PWD/../x86-user/examples

observe() { { echo some input | timeout 600 "$@" && echo status 0 || echo status $?; } 2> /dev/null; }

same() {
  model=$(observe "$runner" "$@") native=$(observe "$@")
  [ "$model" = "$native" ] && return
