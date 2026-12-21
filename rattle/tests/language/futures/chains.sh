#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the limit on a chain of generic awaits doesn't depend on the order of its functions.
# It takes core as Bazel built it, and runs no code that the compiler emits.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../../library/core/core.rti")
mkdir -p "$1"
cd "$1"

# build LENGTH ORDER
