#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# make.sh ANTT: writes crates/antt-native/modules/Nat/Arith.core.antt from src/Lib.antt.
# The text is checked beside copies of the extension's modules, which are bound to nothing, so no literal gets into the print.
set -euo pipefail
here=$(cd "$(dirname "$0")" && pwd); from=$here/../../crates/antt-native/modules; work=$(mktemp -d); trap 'rm -r "$work"' EXIT
