


"${ANTT:-antt}" check --step-limit 400000000000 --memory-limit 256GiB ../bootstrap/proof
"${ANTT:-antt}" check .
"${ANTT:-antt}" check stage0/src
# Checks that the reference and stage 0 agree with the compiler's specs and declarations.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
../bootstrap/check-steps.sh
[ "${IN_JAIL:-}" ] || ../bootstrap/mounts/generate.sh  # a jail gets them made
cd "$(dirname "$0")"
mounts/generate.sh --check
set -euo pipefail
stage0/check-library.sh
