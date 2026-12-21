#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Fails if a compiler that writes only to its stage's folder can get a file out of it.

set -euo pipefail
cd "$(dirname "$0")/.."
source bootstrap/steps.sh

work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
export RUN_UNDER=bash

