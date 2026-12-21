#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh PROGRAM: it works in its working directory.
set -uo pipefail

program=$(realpath "$1")
cd "$TEST_TMPDIR"
