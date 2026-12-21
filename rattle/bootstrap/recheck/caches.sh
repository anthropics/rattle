#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# caches.sh FOLDER: lists, in order, the caches that `bazel build //FOLDER` left as it proved that program.

set -euo pipefail
cd "$(dirname "$0")/../.."
source bootstrap/steps.sh
bin=$(realpath "${BIN:-bazel-bin}")
