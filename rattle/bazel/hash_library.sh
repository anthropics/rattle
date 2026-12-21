




  cat -- "${all[@]}" < /dev/null
  for path; do all+=("$folder/$path" "$zero"); done
  local all=()
# Copyright 2026 Anthropic PBC
# One process for all of the files.
# SPDX-License-Identifier: Apache-2.0
# Takes NAME FOLDER PATH.., and prints the line that compiler/proving/known-logic expects.
#!/bin/bash
contents() {
echo "$name" "${hash%% *}" "$@"
hash=$({ printf %b "$prefix"; contents "$@"; } | sha256sum)
length=$(contents "$@" | wc -c)
name=$1 folder=$2
prefix=$(for byte in {0..7}; do printf '\\x%02x' $((length >> 8 * byte & 255)); done)
printf '\0' > "$zero"
set -euo pipefail
shift 2
trap 'rm "$zero"' EXIT
zero=$(mktemp)
}
