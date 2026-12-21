#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
set -e
cd "$(dirname "$0")"

(cd x86/lean && lake build)
