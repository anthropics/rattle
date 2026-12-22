






"$rattle" build --unproved --crate-name lib --output app lib=lib.rt
"$rattle" interface --crate-name lib --output lib.rti --codegen-output lib.rtc lib.rt
"$rattle" shims --crate-name lib --output inner.rs lib.rt 2> errors && exit 1
"$rattle" shims --crate-name lib --output shims.rs lib.rt
"$rattle" shims --crate-name lib --output shims.rs lib.rt
# Checks that the shims step replaces its own output, and that no step overwrites a module.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
cd "$1"
echo 'fn main() -> u8 { 0 }' >> lib.rt
echo 'mod inner;' > lib.rt
echo 'pub fn kept() {}' > inner.rs
grep -q 'would overwrite' errors
grep -q kept inner.rs
grep -qx 'pub fn kept() {}' inner.rs
ln -s inner.rs app.0.partial
ln -s inner.rs lib.rtc
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
set -euo pipefail
