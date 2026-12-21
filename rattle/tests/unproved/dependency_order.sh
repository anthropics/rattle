#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the order in which a crate names its dependencies changes no byte, in a session too.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

echo 'pub fn get() -> u8 { 3 }' > low.rt
echo 'fn main() -> u8 { low::get() }' > app.rt
