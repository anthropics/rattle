
    "$program" $way 2>&1 | cat
  done 2> /dev/null | diff "$(dirname "$0")/messages.txt" - || exit
  for way in add borrow divide index key radix range remove sum unwrap within zero; do
# Copyright 2026 Anthropic PBC
# Runs each build of the program in each way that it panics.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
done
for program; do
