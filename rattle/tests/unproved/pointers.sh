#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that a static links if it copies a pointer to a dependency's private function. It runs those
# programs, so it needs a sandbox.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

# exits STATUS LIBRARY STATIC: `STATIC` is the program's pointer, which takes 1.
