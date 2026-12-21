# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# What the scripts here share. Each sources it, with a scratch folder and each library's name and folder as arguments.
set -euo pipefail

work=$1
shift
libraries=()
while (($#)); do
  libraries+=(--logic "$1=$2")
  shift 2
done
logic=(--logic-hashes "$LOGIC_HASHES" "${libraries[@]}")
