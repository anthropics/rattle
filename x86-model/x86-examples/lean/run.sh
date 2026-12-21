# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/sh
. ../common.sh
cd "$(dirname "$0")" || exit
echo "Checking Jump.lean. Lean prints nothing until near the end."
environment="LEAN_PATH=$lean/lib/lean:$top/x86/lean/.lake/build/lib/lean"
lean=$(cd "$top/x86/lean" && lean --print-prefix)
prepare
status run "$lean/bin/lean" -j1 Jump.lean | sed 's/^Jump.lean:[0-9:]* //' | expect
