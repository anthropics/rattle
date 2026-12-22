



  echo "$(name "$crate") $PWD/$(root "$crate")" $(for below in $(dependencies "$crate"); do name "$below"; done)
  reference/stage0/stage0.sh --unproved "$output.crates" "$output"
# Copyright 2026 Anthropic PBC
# Each job takes up to 4 GiB.
# listing.sh OUTPUT: builds compiler/cli/listing as ../../bootstrap.sh builds stage 1, with only antt.
# Run it after that script, which builds antt and writes the generated crates.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
bootstrap/recheck/without-antt.sh build/without-antt
cd "$(dirname "$0")/../.."
done | sed "s|/compiler/antt/src/|/build/without-antt/|" > "$output.crates"
export ANTT_CACHE_DIR=$output.cache
fit=$(awk '/^MemAvailable/ { print ($2 < 4.3e6 ? 1 : int($2 / 4.3e6)) }' /proc/meminfo)
for crate in $(crates compiler/cli/listing); do
JOBS=${JOBS:-$((fit < $(nproc) ? fit : $(nproc)))} WORK=$output.work SKIPPED=$PWD/bootstrap/skipped UNCOMPILED=$PWD/bootstrap/uncompiled \
output=$(realpath -m "$1")
rm -rf build/without-antt "$output".{work,cache}
set -euo pipefail
shopt -s inherit_errexit
source bootstrap/steps.sh
