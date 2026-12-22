



    "core=$here/../../../library/core/src/lib.rt" "app=$here/declared.rt,core" 2> notes
"$rattle" build --unproved --crate-name app --library-crates core --output app \
# Checks that a dev build declares copies of the callees that it exposes. It runs no code.
# Copyright 2026 Anthropic PBC
# Only pointers lead to this function, at eight types. The shared body and eight copies are named, and five thunks.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
(($(grep -aoF app::second app | wc -l) >= 14))
cd "$1"
here=$(realpath -s "$(dirname "$0")")
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
set -euo pipefail
