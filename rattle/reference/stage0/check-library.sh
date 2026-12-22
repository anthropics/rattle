




    # The backend leaves these out, so stage 1 mustn't run them.
    [[ $name =~ ^(user_abort|heap_overflow|copy_sign|sqrt|to_whole)$ ]] && continue
    grep -q "\"$name\"" $lang $vectors || echo "$lang lacks $name"
    grep -rqw "$name" $backend || echo "$backend lacks $name"
  # The reference defines uninit and stage itself.
  done
  done
  for name in $(grep -oE '\bMir\.[a-z_0-9]+' $lang | cut -d . -f 2 | sort -u); do
  for name in $(intrinsics | grep -vxE 'uninit|stage'); do
  grep -RhoE --include='*.rt' '#\[intrinsic = "\w+' library/{core,os,std}/src | cut -d '"' -f 2 | sort -u
! gaps | grep . >&2
# Copyright 2026 Anthropic PBC
# Fails if the library has an intrinsic that the reference lacks, or the reference has an intrinsic
# just the few that the compiler makes, and stage0.sh stops if a program needs another.
# SPDX-License-Identifier: Apache-2.0
# that the backend lacks. It compares only names. Of std's system calls the reference has
#!/bin/bash
backend=bootstrap/backend/src
cd "$(dirname "$0")/../.."
gaps() {
intrinsics() {
lang=reference/src/Encoding/Lang.antt vectors=reference/src/Encoding/Vectors.antt
set -euo pipefail
}
}
