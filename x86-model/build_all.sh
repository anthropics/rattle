
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
(cd x86-demo && lake build)
(cd x86-user/lean && lake build)
(cd x86/lean && lake build)
[[ $(uname -sm) != "Linux x86_64" ]] || (cd x86-run && lake build)
antt check x86-user/antt/X86User
antt check x86/antt/X86
cd "$(dirname "$0")"
echo "All builds and checks passed."
set -e
