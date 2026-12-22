

# build.sh COMPILER FOLDER OPTION..: builds the compiler, in a copy of the tree, under $RUN_UNDER.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
: "${RUN_UNDER:?name a sandbox for the unproved compiler}"
link "$1" "$2" rattle --image $image
mkdir -p "$2"
optimize "$1" "$2" "${@:3}"
set -euo pipefail
source bootstrap/steps.sh
