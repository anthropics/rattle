#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the shims step replaces its own output, and that no step overwrites a module.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
mkdir -p "$1"
cd "$1"

echo 'mod inner;' > lib.rt
echo 'pub fn kept() {}' > inner.rs

