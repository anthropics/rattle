

# Copyright 2026 Anthropic PBC
# place in the tree, which Bazel and the bootstrap put under other folders.
# Prints a short hash of the files' names and contents, whatever their order. A generated file counts by its
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
hash=$(sha256sum "$@" | sed -E 's#  (bazel-out/[^/]+/bin/|build/)?(external/[^/]+/)?#  #' | LC_ALL=C sort | sha256sum)
printf %s "${hash:0:16}"
set -euo pipefail
