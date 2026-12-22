


  RATTLE_DEV_STATE=$state "./$script" > "$state.log" 2>&1 &
  state=$TEST_TMPDIR/$(basename "$script")
#
# "Error:" has words from its error. Any other error fails the test. A third, "Wrong:", says why a
# A case starts with two comments. "Limit:" has the first sentence of its line in the README, and
# check.sh README SCRIPT...: each limit that the README lists has a case, and that still fails.
# Copyright 2026 Anthropic PBC
# program must never prove.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
awk -f "$here/compare.awk" "$readme" "$here"/*/src/*.rt "$TEST_TMPDIR"/*.log
done
for script in "$@"; do
here=$(dirname "$readme")/tests/unsupported
readme=$1
set -eu
shift
wait
