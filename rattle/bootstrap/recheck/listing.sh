#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# listing.sh OUTPUT: builds compiler/cli/listing as ../../bootstrap.sh builds stage 1, with only antt.
# Run it after that script, which builds antt and writes the generated crates.

set -euo pipefail
shopt -s inherit_errexit
output=$(realpath -m "$1")
cd "$(dirname "$0")/../.."
source bootstrap/steps.sh
