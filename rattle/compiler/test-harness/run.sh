



    [[ -n $panic && $status = "$aborted" && $output = *"$panic"* ]]; then
    echo "passed: $name"
    failed=1
    printf 'failed: %s, with status %s\n%s\n' "$name" "$status" "$output"
  else
  fi
  if [[ -z $panic && $status = 0 && $output = *returned ]] ||
  output=$("$1" "$name" 2>&1 < /dev/null)
  status=$?
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Takes a program of tests, and runs each in a process of its own, since a panic aborts.
#!/bin/bash
aborted=132 failed=0
done <<< "$tests"
exit $failed
set -uo pipefail
tests=$("$1" | grep .) || exit
while read -r name panic; do
