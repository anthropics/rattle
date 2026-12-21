#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes NAME FOLDER PATH.., and prints the line that compiler/proving/known-logic expects.
set -euo pipefail

name=$1 folder=$2
shift 2

zero=$(mktemp)
trap 'rm "$zero"' EXIT
printf '\0' > "$zero"
