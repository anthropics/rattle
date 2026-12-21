#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# mir.sh COMPILER FOLDER: prints the file of MIR that the compiler's step `mir` makes of that program.
# Leave THREADS at 1 for a compiler that antt built.

set -euo pipefail
shopt -s inherit_errexit
compiler=$(realpath "$1")
