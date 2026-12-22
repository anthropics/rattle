


    --interface "$work/core.rti" --codegen-interface "$work/core.rtc" "$work/app.rt"
    echo 'fn main() -> u8 { let mut x = SIZE();'
    echo 'fn size<T>() -> usize { core::mem::size_of::<T>() }'
    echo 'static SIZE: fn() -> usize = size::<u8>;'
    echo 'x as u8 }'
    for n in $(seq "$count"); do echo "#[inline(never)] fn f$n(x: usize) -> usize { x ^ $n }"; done
    for n in $(seq "$count"); do echo "x = f$n(x);"; done
  "$RATTLE" bodies --crate-name app --output "$work/app.rtb" \
  "$RATTLE" link --unproved --crate-name app --output "$work/app" "$work/app.rts"
  "$RATTLE" object --crate-name app --output "$work/app.rts" -O3 --whole-program "$work"/{app,core}.rtb
  {
  } > "$work/app.rt"
"$RATTLE" bodies "${core[@]}" --output "$work/core.rtb"
"$RATTLE" interface "${core[@]}" --output "$work/core.rti" --codegen-output "$work/core.rtc"
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The linker reads a file 64 items at a time, and has to find a static's slots wherever that cuts.
#!/bin/bash
core=(--crate-name core --library-crates core "$(dirname "$0")/../../library/core/src/lib.rt")
done
for count in $(seq 64 127); do
mkdir -p "$work"
set -euo pipefail
work=$1
