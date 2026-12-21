#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks the logic and the library with build/rattle, and packs the results as build/checked.tar.gz.
# BAZEL_TEST replaces the command "bazel test".

set -euo pipefail
shopt -s nullglob
cd "$(dirname "$0")/.."

# Every step runs again, and nothing from an earlier build gets in.
rm -f build/checked.tar.gz
bazel clean

crates=(library/*/BUILD.bazel)
crates=("${crates[@]%/*}")
${BAZEL_TEST:-bazel test --//bazel:rattle=//:bootstrapped} --disk_cache= --remote_cache= --define checked=record \
  "${crates[@]/#///}" //tests/programs/cat:cat_test
