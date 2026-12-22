










    { echo "expected an error with: $1"; cat "$work/errors"; exit 1; }
  cp "$2" "$work/lib.contracts.$1"
  cp "$work/lib.contracts.$1" "$work/newer"
  fails "${@:2}" && grep -q "$1" "$work/errors" ||
  mv "$work/newer" "$work/lib.contracts.$1"
  prove theorem lib --contracts "$work/lib.contracts" "$work/lib.rt"
  prove verdict app --fuel 0 --no-fallback "$work/app.theorem"
  refused "lib.contracts.$1 wasn't made with" "${@:3}"
  refused "out of date, since .*$rival is a second file" verdict
  rm "$work/$rival"
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
  touch "$work/$rival"
  verdict
# A file may leave itself out.
# A module may have only one file.
# A spec's file may have any name.
# Copyright 2026 Anthropic PBC
# Edits what a proof was made from, after its step has ended. The next step has to notice.
# refused TEXT COMMAND...
# SPDX-License-Identifier: Apache-2.0
# The files beside contracts go with them.
# with_older EXTENSION FILE COMMAND...
#!/bin/bash
done
echo '#![cfg(test)]' > "$work/part.rs"
echo '-- none' > "$work/specs.txt"
echo 'fn main() -> u8 { 7 }' > "$work/app.rt"
echo 'macro_rules! declare { () => { mod part; }; } declare!(); fn main() -> u8 { 7 }' > "$work/app.rs"
echo 'mod part; fn main() -> u8 { part::get() }' > "$work/app.rt"
echo 'pub fn get() -> u8 { 7 }' > "$work/part.rt"
echo 'pub fn now_in() {}' > "$work/part.rs"
echo 'pub struct It { pub value: u64 } pub fn get() -> u8 { 7 } pub fn more() {}' > "$work/lib.rt"
echo 'pub struct It { pub value: u8 } pub fn get() -> u8 { 7 }' > "$work/lib.rt"
echo >> "$work/specs.txt"
for extension in records layouts; do cp "$work/lib.contracts.$extension" "$work/older.$extension"; done
for rival in part.rs part/mod.rs; do
library=core
mkdir "$work/part"
prove contracts app --antt "Lib.antt=$work/specs.txt" "$work/app.rt"
prove contracts lib "$work/lib.rt"
prove contracts lib "$work/lib.rt"
prove theorem app "$work/app.rs"
prove theorem app "$work/app.rt"
prove theorem app --contracts "$work/app.contracts" "$work/app.rt"
prove theorem lib --contracts "$work/lib.contracts" "$work/lib.rt"
prove typing lib --contracts "$work/lib.contracts" "$work/lib.theorem"
prove() {
refused 'out of date, since .*part.rs' verdict
refused 'out of date, since .*specs.txt' verdict
refused() {
rm "$work/part.rs"
source "$(dirname "$0")/steps.sh"
step interface lib "$work/lib.rt"
step logic core "${logic[@]}"
verdict
verdict
verdict() {
with_older below "$work/older.layouts" prove theorem lib --contracts "$work/lib.contracts" "$work/lib.rt"
with_older layouts "$work/older.layouts" prove typing lib --contracts "$work/lib.contracts" "$work/lib.theorem"
with_older records "$work/app.contracts.layouts" \
with_older() {
}
}
}
}
