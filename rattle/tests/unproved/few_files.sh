#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that a link of many objects works where a process may open few files.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

below=(--interface "$core.rti" --codegen-interface "$core.rtc")
all=("${below[@]}") objects=("$core.rto") sum=0u8
for crate in c{1..20}; do
