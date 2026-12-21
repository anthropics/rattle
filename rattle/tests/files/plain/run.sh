#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# run.sh FIELDS IN_DIALECT NO_CLAUSES SIGNATURES: they write to their working directory.
set -euo pipefail

programs=($(realpath "$@"))
cd "$TEST_TMPDIR"

"${programs[0]}"
