#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# cut.sh ids|buckets: cuts the compiler's hashes short. Run it at the root of a copy of the workspace.
set -euo pipefail

# edit FILE OLD NEW
edit() {
    local text
    text=$(< "compiler/$1")
    [[ $text == *"$2"* ]] || { echo "compiler/$1 no longer has: $2" >&2; exit 1; }
    printf '%s\n' "${text/"$2"/"$3"}" > "compiler/$1"
}

# to_two_bits FILE EXPRESSION
to_two_bits() {
    edit "$1" "$2" "($2) % 4"
}

case $1 in
ids)
