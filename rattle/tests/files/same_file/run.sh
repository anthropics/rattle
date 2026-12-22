



"$program"
"$program"
# Copyright 2026 Anthropic PBC
# run.sh PROGRAM: it works in its working directory.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
[[ $? == 0 && ! -s out ]] || exit 1
[[ $? == 2 && $(< in) == kept ]]
cd "$TEST_TMPDIR"
echo kept > in
echo lost > out
ln -f in out || exit 1
program=$(realpath "$1")
set -uo pipefail
