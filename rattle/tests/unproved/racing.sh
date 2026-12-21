#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that builds which race for one output all succeed, and leave a whole file.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

build() {
