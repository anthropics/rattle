#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that the reference and stage 0 agree with the compiler's specs and declarations.

set -euo pipefail
cd "$(dirname "$0")"
