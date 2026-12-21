#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# score.sh LABEL BIN [VAR=VAL ...]: everything in a row for one way of running antt, and score-LABEL.txt.
# ROOT: the folder that holds the sets; SETS: their names; REUSE=1 keeps LABEL's first-half reports and runs from the questions on.
set -eu
H=$(cd "$(dirname "$0")" && pwd); ROOT=${ROOT:?the folder that holds the sets}
L=$1; B=$2; shift 2
read -r -a ALL <<< "${SETS:?the names of the sets}"
