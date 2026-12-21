#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes TREE FOLDER=PROJECT.., and copies each project file, and the src/ beside it, to FOLDER below TREE.
# Projects mount each other by relative paths, which hold there whichever repository each came from.
set -euo pipefail

tree=$1
