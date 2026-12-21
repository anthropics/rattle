



    "$rattle" interface --crate-name $crate "${below[@]}" --output $crate.rti --codegen-output $crate.rtc $crate.rt
    "$rattle" object --baseline --crate-name $crate "${below[@]}" --output $crate.rto $crate.rt
    all+=(--interface $crate.rti --codegen-interface $crate.rtc)
    echo '#[inline(never)] pub fn one() -> u8 { 1 }' > $crate.rt
    objects+=($crate.rto)
    sum+=".wrapping_add($crate::one())"
"$rattle" object --baseline --crate-name app "${all[@]}" --output app.rto app.rt
# Checks that a link of many objects works where a process may open few files.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
(ulimit -n 12 && "$rattle" link --unproved --threads 1 --crate-name app --output app "${objects[@]}" app.rto)
./app || status=$?
[[ $status == 20 ]]
all=("${below[@]}") objects=("$core.rto") sum=0u8
below=(--interface "$core.rti" --codegen-interface "$core.rtc")
cd "$1"
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
done
echo "fn main() -> u8 { $sum }" > app.rt
for crate in c{1..20}; do
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
set -euo pipefail
status=0
