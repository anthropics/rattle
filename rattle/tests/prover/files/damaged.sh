





















    $(printf -- '--contracts %s ' "$@") --antt "Lib.antt=$work/Lib.antt"
    --antt "Lib.antt=$work/Lib.antt" ${sliced:-}
    below+=(--contracts "$work/$1/$name.contracts")
    cmp -s "$1" "$bad" || refused "$bad with a byte at $at" damaged "${@:2}" "$bad"
    cmp -s "$1" "$bad" || refused "$bad with a byte at $part + 200" damaged "${@:2}" "$bad"
    cmp -s "$work"/{bad,first}/lib.$file || refused "$file mixed at $part" 'damaged|one build' $use "$work/bad/lib.$file"
    cp "$1" "$bad"
    cp "$1" "$bad"
    echo "NOT REFUSED $1"
    echo "OTHER ERROR $1: $(head -c 200 "$work/errors" | head -n 2)"
    failed=1
    failed=1
    head -c $((size - cut)) "$1" > "$bad"
    if [[ $file == contracts ]]; then use=theorem_over; else use=verdict_over; fi
    printf '\377' | dd of="$bad" bs=1 seek="$at" conv=notrunc status=none
    printf '\377' | dd of="$bad" bs=1 seek=$((part + 200)) conv=notrunc status=none
    refused "$bad cut by $cut" 'damaged|in this logic' "${@:2}" "$bad"
    refused "$bad with $more" damaged "${@:2}" "$bad"
    source+=(--interface "$work/$1/$name.interface")
    { cat "$1"; printf "$more"; } > "$bad"
    { head -c "$part" "$work/first/lib.$file"; tail -c +$((part + 1)) "$work/second/lib.$file"; } > "$work/bad/lib.$file"
  "$RATTLE" "$2" --crate-name "$3" --library-crates lib --threads 8 --output "$work/$1/$3.$2" "${@:4}"
  # Each part has a line that names its module.
  # What comes before the first part, and the file's last bytes.
  cat "$1" "$1" > "$bad"
  cp "$work/first/$other" "$work/bad/lib.contracts"
  done
  done
  done
  done
  done
  done
  echo "#[lang = \"prelude\"] pub mod prelude {} pub fn status() -> u8 ensures { result ≡ $1 } { $1 }"
  echo "$3" > "$work/$1/$2.rt"
  elif ! grep -qE -- "$2" "$work/errors"; then
  fi
  for at in $(seq $((part - 700)) 50 $((part - 50))) $((size - 50)) $((size - 20)) $((size - 9)); do
  for cut in 1 7 8 9 16 40 $((size / 2)) $((size - 40)) "$size"; do
  for more in x xxxxxxxx '\0\0\0\0\0\0\0\0'; do
  for name in "${@:4}"; do
  for part in $(grep -abo -e '--@ module' "$1" | cut -d : -f 1); do
  for part in $(grep -abo -e '--@ module' "$work/first/lib.$file" | cut -d : -f 1); do
  if ! fails "${@:3}"; then
  local size bad part
  local source=("$work/$1/$2.rt") below=() name
  part=$(grep -abo -m 1 -e '--@ module' "$1" | head -n 1 | cut -d : -f 1)
  prove first app "fn main() { $body }" lib other
  prove first app 'fn main() -> u8 { over::one() }' lib $order
  proving_step "$1" contracts "$2" "${source[@]}" "${below[@]}"
  proving_step "$1" theorem "$2" "${source[@]}" "${below[@]}" --contracts "$work/$1/$2.contracts" \
  proving_step bad theorem lib "$work/first/lib.rt" --contracts "$work/bad/lib.contracts" --antt "Lib.antt=$work/Lib.antt"
  proving_step first theorem app "$work/first/app.rt" --interface "$work/first/lib.interface" \
  proving_step first verdict app "$@" "$work/first/app.theorem"
  proving_step first verdict app "$work"/first/{lib,empty,over,app}.theorem
  refused "$bad twice" damaged "${@:2}" "$bad"
  refused "$other as contracts" damaged theorem_over "$work/bad/lib.contracts"
  refused "a collision beside: $body" 'have the same hash' proving_step first verdict app "$work"/first/{lib,other,app}.theorem
  size=$(stat -c %s "$1") bad=$work/bad/$(basename "$1")
  step "$1" interface "$2" "${source[@]}"
  step "$@" "${logic[@]}" --checked-logic "$work/first/lib.logic" --untracked
  theorem_over "$work/first/lib.contracts"
# A crate has one contracts file.
# A crate with nothing in it is whole, whether it comes before or after a part of it.
# A crate's own records are read whole.
# A step refuses a file that is cut, damaged or of another kind, and a verdict compares the ids of all
# Copyright 2026 Anthropic PBC
# Files of other kinds.
# prove BUILD CRATE SOURCE DEPENDENCY...
# refused CASE MESSAGE COMMAND...
# SPDX-License-Identifier: Apache-2.0
# spoil FILE COMMAND..., where the command is given the spoiled copy.
# step BUILD STEP CRATE ARGUMENT...
# Takes the contracts files of the library.
# that a sliced crate has, and not only of its slice.
# The first build's file up to a place inside antt's interface, and then the second's.
# The odd name has the id of lib::f. Nothing reaches either, or only one is reached.
#!/bin/bash
: > "$work/bad/lib.contracts.records"
[[ ! -e $work/first/app.verdict ]] || { echo "AN EXECUTABLE STAYED"; failed=1; }
cp "$records" "$work/bad"
cp "$work/first/lib.contracts" "$work/bad"
cp "$work/first/lib.contracts.below" "$work/bad/lib.contracts.below"
cp "$work/first/lib.interface" "$work/bad/lib.contracts"
done
done
done
done
echo 'fn main() -> u8 ensures { result ≡ 7 } { lib::status() }' > "$work/first/app.rt"
echo 'pub from native.List use lengths as default_tactic' > "$work/Lib.antt"
exit $failed
failed=0
for body in 'lib::h(); other::k()' 'lib::g()' ''; do
for file in contracts theorem; do
for order in 'empty over' 'over empty'; do
for other in lib.theorem lib.contracts.below lib.contracts.layouts; do
head -c -1 "$records" > "$work/bad/lib.contracts.records"
head -c -40 "$work/first/lib.theorem" > "$work/bad/lib.theorem"
library() {
mkdir -p "$work"/{first,second,bad}
own_theorem
own_theorem() {
prove first empty '' lib
prove first lib "$(library 7)"
prove first lib '#[lang = "prelude"] pub mod prelude {} fn f() {} pub fn g() { f() } pub fn h() {}'
prove first other 'fn ze9ihx0mt83xv() {} pub fn k() {}'
prove first over 'pub fn one() -> u8 { 1 }' lib empty
prove second lib "$(library 8)"
prove() {
proving_step first typing lib --sliced "$work/first/lib.theorem"
proving_step() {
records=$work/first/lib.contracts.records
refused "a cut theorem, typed as sliced" damaged proving_step bad typing lib --sliced "$work/bad/lib.theorem"
refused "a sliced crate's typing as a theorem" 'damaged|in this logic' verdict_over "$work/first/lib.typing"
refused "an interface as a theorem" 'wrong kind of file' verdict_over "$work/first/lib.interface"
refused "an interface as contracts" 'wrong kind of file' theorem_over "$work/bad/lib.contracts"
refused "another build's theorem" 'one build' verdict_over "$work/second/lib.theorem"
refused "both builds' theorems" '.' verdict_over "$work"/{second,first}/lib.theorem
refused "both builds' theorems, turned" '.' verdict_over "$work"/{first,second}/lib.theorem
refused "contracts as a theorem" damaged verdict_over "$work/first/lib.contracts"
refused "cut records" damaged own_theorem
refused "no records" damaged own_theorem
refused "records with a changed byte" damaged own_theorem
refused "records with another first byte" damaged own_theorem
refused "records with more after them" damaged own_theorem
refused "two builds' contracts" 'two contracts files' theorem_over "$work"/{first,second}/lib.contracts
refused "two builds' contracts, turned" 'two contracts files' theorem_over "$work"/{second,first}/lib.contracts
refused() {
sliced=
sliced=
sliced=--sliced
sliced=--sliced
source "$(dirname "$0")/../steps.sh"
spoil "$work/first/lib.contracts" theorem_over
spoil "$work/first/lib.theorem" verdict_over
spoil() {
step first logic lib "${logic[@]}"
step() {
theorem_over "$work/first/lib.contracts"
theorem_over "$work/first/lib.contracts"
theorem_over "$work/first/lib.contracts"
theorem_over "$work/first/lib.contracts"
theorem_over() {
verdict_over "$work/first/lib.theorem"
verdict_over "$work/first/lib.theorem"
verdict_over() {
{ cat "$records"; echo junk; } > "$work/bad/lib.contracts.records"
{ head -c -20 "$records"; printf '~'; tail -c 19 "$records"; } > "$work/bad/lib.contracts.records"
{ printf x; tail -c +2 "$records"; } > "$work/bad/lib.contracts.records"
}
}
}
}
}
}
}
}
}
