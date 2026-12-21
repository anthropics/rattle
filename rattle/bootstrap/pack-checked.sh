





    [ -d "bazel-bin/$crate/${crate#*/}.$step.record" ] || { echo "error: $crate had no $step step" >&2; exit 1; }
  "${crates[@]/#///}" //tests/programs/cat:cat_test
  ((${#entries[@]} == 1)) || { echo "error: $record has to hold one entry" >&2; exit 1; }
  done
  entries=("$record"/*)
  for step in contracts theorem typing; do
  gzip -n > build/checked.tar.gz
# An option of the user's could have left a step out.
# BAZEL_TEST replaces the command "bazel test".
# Checks the logic and the library with build/rattle, and packs the results as build/checked.tar.gz.
# Copyright 2026 Anthropic PBC
# Every step runs again, and nothing from an earlier build gets in.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
${BAZEL_TEST:-bazel test --//bazel:rattle=//:bootstrapped} --disk_cache= --remote_cache= --define checked=record \
bazel clean
cd "$(dirname "$0")/.."
cp bazel-bin/{bazel,library/*}/*.record/*.tar "$work/checked"
crates=("${crates[@]%/*}")
crates=(library/*/BUILD.bazel)
done
done
for crate in "${crates[@]}"; do
for record in bazel-bin/{bazel,library/*}/*.record; do
mkdir "$work/checked"
rm -f build/checked.tar.gz
set -euo pipefail
sha256sum build/checked.tar.gz
shopt -s nullglob
tar --sort=name --mtime=@0 --owner=0 --group=0 --numeric-owner --mode=u=rwX,go=rX,a-st -cf - -C "$work" checked |
trap 'rm -rf "$work"' EXIT
work=$(mktemp -d)
