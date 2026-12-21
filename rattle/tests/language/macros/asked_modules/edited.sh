






    ! grep -qF "$file has changed" "$work/errors"; then
    cat "$work/errors"
    echo "an edit of $file went unseen"
    exit 1
  "$RATTLE" "$1" --crate-name app --library-crates app --threads 8 --output "$work/app.$1" "${@:2}"
  cp "$work/$file" "$work/kept"
  cp "$work/kept" "$work/$file"
  echo '// edited' >> "$work/$file"
  fi
  if proving_step verdict --fuel 0 --no-fallback "$work/app.theorem" 2> "$work/errors" ||
  logic+=(--logic "$1=$2")
  shift 2
  step "$@" "${logic[@]}" --checked-logic "$work/app.logic"
# A theorem covers the files that only an expansion names, so an edit of one puts it out of date.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# step STEP ARGUMENT...
#!/bin/bash
declare!(named #[path = "there.rs"] mod moved;);
done
done
echo '#[lang = "prelude"] pub mod prelude {} mod top; fn main() -> u8 { top::get() }' > "$work/app.rt"
echo 'macro_rules! declare { ($name:ident $($rest:item)*) => { mod $name; $($rest)* }; }
echo 'pub const SEVEN: u8 = 7;' > "$work/there.rs"
echo 'pub fn pass(value: u8) -> u8 { value }' > "$work/top/named.rs"
for file in top/named.rs there.rs; do
logic=(--logic-hashes "$LOGIC_HASHES")
mkdir -p "$work/top"
proving_step contracts "$work/app.rt"
proving_step theorem "$work/app.rt" --contracts "$work/app.contracts"
proving_step verdict --fuel 0 --no-fallback "$work/app.theorem"
proving_step() {
pub fn get() -> u8 { named::pass(moved::SEVEN) }' > "$work/top.rs"
set -euo pipefail
shift
step logic "${logic[@]}"
step() {
while (($#)); do
work=$1
}
}
