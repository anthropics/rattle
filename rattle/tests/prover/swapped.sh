











  "#[cfg(test)] fn left_out() {} $main" $'#!/bin/sh\n'"$main"; do
  echo "$2" > "$work/saved"
  echo "$text" > "$work/other.rs"
  echo '-- none' > "$work/saved"
  echo '-- none' >&3
  exec 3> "$work/Lib.antt"
  exec 3>&-
  grep -q "$1" "$work/errors" || { echo "expected an error with: $1"; cat "$work/errors"; exit 1; }
  mkfifo "$work/Lib.antt"
  mv "$work/saved" "$work/$1"
  mv "$work/saved" "$work/Lib.antt"
  prove "${@:3}" --antt "Lib.antt=$work/Lib.antt" 2> "$work/errors" &
  prove theorem other "$work/other.rs"
  prove verdict other --fuel 0 --no-fallback "$work/other.theorem"
  rm -f "$work/Lib.antt"
  step "$@" "${logic[@]}" --checked-logic "$work/core.logic"
  wait $!
! during app.rt "$unproved" theorem app "$work/app.rt"
! during part.rt 'pub fn get() -> u8 ensures { result ≡ 3 } { 9 }' theorem app "$work/app.rt"
"$RATTLE" interface --crate-name lib --library-crates core --output "$work/newer.interface" "$work/newer.rt"
# A file's checksum is of its own text, and not of what was parsed.
# A theorem reads its crate twice.
# Contracts record the text that they were made from.
# Copyright 2026 Anthropic PBC
# during FILE TEXT STEP ARGUMENT...: the step waits for its antt file, which it reads after the others.
# Saves a file while a step of proving runs, after the step has read it. The proof mustn't pass for the new text.
# SPDX-License-Identifier: Apache-2.0
# The same holds for an interface.
# With the same text, all is well.
#!/bin/bash
below=(--interface "$work/lib.interface" --contracts "$work/lib.contracts")
done
during app.rt 'fn main() -> u8 { 7 }' theorem app "$work/app.rt"
during lib.rt 'pub fn get() -> u8 ensures { result ≡ 3 } { 9 }' contracts lib "$work/lib.rt"
during() {
echo '-- none' > "$work/saved"
echo '-- none' >&3
echo 'fn main() -> u8 { 7 }' > "$work/app.rt"
echo 'mod part; fn main() -> u8 { part::get() }' > "$work/app.rt"
echo 'pub fn again() -> u8 { lib::get() }' > "$work/above.rt"
echo 'pub fn get() -> u8 { 7 } pub fn more() {}' > "$work/newer.rt"
echo 'pub fn get() -> u8 { 7 }' > "$work/lib.rt"
echo 'pub fn get() -> u8 { 7 }' > "$work/lib.rt"
echo 'pub fn get() -> u8 { 7 }' > "$work/part.rt"
exec 3> "$work/Lib.antt"
exec 3>&-
fails prove theorem above "${below[@]}" --contracts "$work/above.contracts" "$work/above.rt"
fails prove theorem lib --contracts "$work/lib.contracts" "$work/lib.rt"
for text in 'fn main() -> u8 { let r#gen = 1; r#gen }' "$main // "$'\xe2\x80\x8b' \
library=core
main='fn main() -> u8 { 0 }'
mkfifo "$work/Lib.antt"
mv "$work/newer.interface" "$work/lib.interface"
mv "$work/saved" "$work/Lib.antt"
prove contracts above "${below[@]}" "$work/above.rt" --antt "Lib.antt=$work/Lib.antt" &
prove contracts lib "$work/lib.rt"
prove verdict app --fuel 0 --no-fallback "$work/app.theorem"
prove() {
rm "$work/Lib.antt"
says 'app.rt changed while this step ran'
says 'out of date, since .*lib.interface'
says 'out of date, since .*lib.rt'
says 'part.rt changed while this step ran'
says() {
source "$(dirname "$0")/steps.sh"
step interface lib "$work/lib.rt"
step logic core "${logic[@]}"
unproved='fn main() -> u8 ensures { result ≡ 3 } { 9 }'
wait $!
}
}
}
