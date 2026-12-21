#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# plant.sh WORK SET LABEL BIN [VAR=VAL ...] : the planted control (plant.py's head says what is planted)
set -u
H=$(cd "$(dirname "$0")" && pwd); cd "$1" || exit 1; W=$2; L=$3; B=$4; shift 4
python3 "$H"/plant.py "$W" "$L" plant || exit 1
