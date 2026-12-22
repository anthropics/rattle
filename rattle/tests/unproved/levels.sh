




  --output "$work/low.rti" --codegen-output "$work/low.rtc"
"$RATTLE" bodies "${core[@]}" --output "$work/core.rtb" --export-output "$work/core.rtg"
"$RATTLE" bodies --crate-name app "${below[@]}" --output "$work/app.rtb" "$work/app.rt"
"$RATTLE" bodies --crate-name low "${below[@]}" --output "$work/low.rtb" "$work/low.rt"
"$RATTLE" interface "${core[@]}" --output "$work/core.rti" --codegen-output "$work/core.rtc"
"$RATTLE" interface --crate-name low "${below[@]}" "$work/low.rt" \
"$RATTLE" link --unproved --crate-name app --output "$work/app" "$work"/{core,low,app}.rts
"$RATTLE" object --crate-name app --output "$work/app.rts" -O3 "$work"/{app,low,core}.rtb
"$RATTLE" object --crate-name core --library-crates core --output "$work/core.rts" "$work/core.rtb"
"$RATTLE" object --crate-name low --output "$work/low.rts" "$work/low.rtb" "$work/core.rtg"
# Copyright 2026 Anthropic PBC
# O3 copies whole bodies, so a dev object below has to keep what only its own code names.
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
below+=(--interface "$work/low.rti" --codegen-interface "$work/low.rtc")
below=(--interface "$work/core.rti" --codegen-interface "$work/core.rtc")
cat > "$work/low.rt" << END
core=(--crate-name core --library-crates core "$(dirname "$0")/../../library/core/src/lib.rt")
echo 'fn main() -> u8 { low::seen() }' > "$work/app.rt"
END
fn apply<F: Fn(u8) -> u8>(f: &F, n: u8) -> u8 { if n == 0 { f(1) } else { apply(f, n - 1) } }
fn step(x: u8) -> u8 { x ^ 7 }
mkdir -p "$work"
pub fn seen() -> u8 { apply(&step, 3) }
set -euo pipefail
work=$1
