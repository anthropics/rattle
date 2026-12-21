  as -o "$binary" "$source"
  binary="$out/${source%.S}"
  chmod +x "$binary"
  objcopy -O binary "$binary"
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Usage: build.sh DIR. Assembles every example into DIR.
#!/bin/sh
cd "$(dirname "$0")"
done
for source in *.S; do
mkdir -p "${1:?name the folder to write to}"
out=$(realpath "$1")
set -e
