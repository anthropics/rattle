#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the searches through types go as deep as `--max-type-depth` allows.
# It runs no code that the compiler emits.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/src/lib.rt")
mkdir -p "$1"
cd "$1"

# repeated TEXT
repeated() { printf "%0.s$1" $(seq 200); }

deep="$(repeated 'Wrap<')u8$(repeated '>')"
made="$(repeated 'Wrap(')0u8$(repeated ')')"
cat > app.rt << END
#[derive(Clone, Copy)]
struct Wrap<T>(T);
impl<T> core::ops::Deref for Wrap<T> {
