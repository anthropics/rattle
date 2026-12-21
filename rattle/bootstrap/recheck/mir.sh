


  ${RUN_UNDER:-} "$compiler" mir --threads "${THREADS:-1}" --library-crates core,os,access,heap,global,alloc,std "${words[@]}"
  folders+=("$(dirname "$(root "$crate")")")
  words+=("$(name "$crate")=$(root "$crate")$(for below in $(dependencies "$crate"); do printf ,%s "$(name "$below")"; done)")
# Copyright 2026 Anthropic PBC
# Leave THREADS at 1 for a compiler that antt built.
# mir.sh COMPILER FOLDER: prints the file of MIR that the compiler's step `mir` makes of that program.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
cd "$(dirname "$0")/../.."
compiler=$(realpath "$1")
done
find "${folders[@]}" -name '*.rt' | tar c --format=ustar --dereference --hard-dereference -T - |
for crate in $(crates "$2"); do
set -euo pipefail
shopt -s inherit_errexit
source bootstrap/steps.sh
words=() folders=()
