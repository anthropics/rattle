
    (cd "$d" && ANTT_FLIP=${how#kept} ANTT_CACHE_DIR="$W/$how" "$A" check -j "${J:-8}" --allow-holes ${FLAGS:-} . > "$W/$how.log" 2>&1)
  [[ "$files" -gt 1 ]] && [[ -z "$apart" ]] || bad=1
  apart=$(diff -rq -x 'judged*' "$W/kept" "$W/fresh" | awk '{print $2 ($1 == "Only" ? " " $3 $4 : "")}')
  done
  echo "$d: $files files, $(echo -n "$apart" | grep -c .) differ $(echo $apart | cut -c1-300)"
  files=$(find "$W/kept" -name '*.oantt' | wc -l)
  for how in kept fresh; do
  rm -rf "$W/kept" "$W/fresh"
# (a program with flips stops at a name that it does not know)
# Copyright 2026 Anthropic PBC
# fresh.sh ANTT WORK DIR… : what a check leaves in the cache does not turn on what was kept from group to group. ANTT is built with
# shellcheck disable=SC2086 # FLAGS and the list of files are words
# SPDX-License-Identifier: Apache-2.0
# tools/cfg/second-reading.toml. Each DIR is checked twice, the second time under the flip `fresh`; the files must be equal byte for byte.
#!/bin/bash
(cd "$1" && ANTT_FLIP=none-such "$A" check --no-cache . 2>&1) | grep -q "no flip is called" || { echo "$A has no flips"; exit 2; }
[[ $# -ge 3 ]] || { sed -n 2,3p "$0"; exit 2; }
A=$(realpath "$1"); mkdir -p "$2"; W=$(realpath "$2"); shift 2; bad=0
done
exit $bad
for d in "$@"; do
set -u
