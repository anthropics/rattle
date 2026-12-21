




    close(file)
    count++
    entry = squeezed($0)
    exit failed || !count
    file = folder "/" $0
    gsub(/,\]/, "]", text)
    gsub(/[ _]/, "", text)
    gsub(/^-|,$/, "", entry)
    if (!index(source, entry)) { print file " lacks " entry; failed = 1 }
    print count + 0 " entries"
    return text
    source = ""
    source = squeezed(source)
    while ((getline line < file) > 0) source = source line
  /^    / {
  /^[^ ]/ {
  END {
  function squeezed(text) {
  }
  }
  }
  }'
"$1" | awk -v folder="$2" '
# Copyright 2026 Anthropic PBC
# listed_test.sh PROGRAM FOLDER: checks that each entry that the program prints is in the file that it names.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
set -euo pipefail
