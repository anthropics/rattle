


  # antt follows links, which lead out of the sandbox.
  cp -L "$project" "$to/antt-project.json"
  cp -rL "$(dirname "$project")/src" "$to"
  mkdir -p "$to"
  to=$tree/${word%%=*} project=${word#*=}
# Copyright 2026 Anthropic PBC
# Projects mount each other by relative paths, which hold there whichever repository each came from.
# SPDX-License-Identifier: Apache-2.0
# Takes TREE FOLDER=PROJECT.., and copies each project file, and the src/ beside it, to FOLDER below TREE.
#!/bin/bash
done
for word; do
set -euo pipefail
shift
tree=$1
