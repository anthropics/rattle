#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# full.sh WORK SET LABEL BIN [VAR=VAL ...]: SET is old, wide, dim or own. Writes the set under WORK if it is not there, runs both halves, sorts the failures.
set -eu
