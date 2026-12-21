

  "$source/facade.rt" > "$1/facade.rt"
  s/pub type (\w+).*/#[derive(Drop)]\n    pub struct \1;/; s/pub safe fn/pub fn/; /^ /s/\};$/}\n    {\n        loop {}\n    }/' \
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The reference has no foreign functions, and compiler/cli/listing calls none of these.
# without-antt.sh FOLDER: copies compiler/antt's source, with each import as a function that never returns.
#!/bin/bash
cp -rT "$source" "$1"
sed -E '/^#\[rust_path|^unsafe extern|#\[rust_name/d; /^unsafe impl Drop/,$d; /^}$/d
set -euo pipefail
source=$(dirname "$(realpath "$0")")/../../compiler/antt/src
