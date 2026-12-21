






    --max-type-depth 30000 --stack-size 100000000 "${@:4}"
  "$rattle" "$1" --crate-name "$2" --library-crates core --output "$2.$3" \
  [ $status = 1 ]
  compile app "${core[@]}" "$source"
  echo "$source"
  echo "$source"
  grep -qx 'returned 0' app.outcome
  status=0
  step bodies "$1" rtb "${@:2}"
  step build app optimized --unproved -O3 --whole-program --threads 1 core=core.rti app=app.rti
  step export "$1" rtg "$1.rtb"
  step interface "$1" rti --codegen-output "$1.rtc" "${@:2}"
  step interpret app outcome core.rtm app.rtm
  step link app linked --unproved core.rto app.rto
  step mir "$1" rtm "${@:2}"
  step object "$1" rto --baseline "${@:2}"
  step object app rto --baseline "${core[@]}" "$source" 2> errors || status=$?
  step object app rts app.rtb core.rtg
"$here/deep" . 20000
# Checks that no step runs out of stack on source that nests deeply. It runs no code that the compiler emits.
# compile CRATE ARGUMENT...
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE EXTENSION ARGUMENT...
#!/bin/bash
cd "$1"
compile core "$here/../../library/core/src/lib.rt"
compile() {
core=(--interface core.rti --codegen-interface core.rtc)
done
done
for source in accepted_*.rt; do
for source in refused_*.rt; do
here=$(realpath -s "$(dirname "$0")")
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
set -euo pipefail
step() {
}
}
