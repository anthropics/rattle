



















        --output out app.rt
        [[ $3 == yes ]] && cmp -s out expected
        grep -q '^error: ' errors && [[ ! -e out ]]
        try "$1" "$2" "$4" flip "$2" "$at"
        try "$1" "$2" no flip "$2" "$at"
    ! cmp -s "$1" whole || printf '\xa5' | dd of="$1" bs=1 seek="$2" conv=notrunc status=none
    "$1"
    "$rattle" bodies --crate-name app "${below[@]}" --interface low.rti --codegen-interface low.rtc \
    "$rattle" bodies --crate-name low "${below[@]}" --output low.rtb low.rt
    "$rattle" build --unproved --crate-name app --output out "core=$core.rti" low=low.rti,core app=app.rt,core,low
    "$rattle" export --crate-name low --output low.rtg low.rtb
    "$rattle" imports --crate-name app --output out "$core.rts" low.rts app.rts
    "$rattle" interface --crate-name low "${below[@]}" --output low.rti --codegen-output low.rtc low.rt
    "$rattle" link --unproved --crate-name app --output out "$core.rts" low.rts app.rts
    "$rattle" object --crate-name app --output out app.rtb "$core.rtg" low.rtg
    "$rattle" object --crate-name low --output low.rts low.rtb "$core.rtg"
    "${@:4}"
    $(places_of low::plain | tail -1); do
    [[ $2 != *.rtg ]] || try "$1" "$2" yes mix "$2"
    [[ $2 != *.rts ]] || try "$1" "$2" no mix "$2"
    cp "$2" whole
    cp whole "$2"
    done
    done
    else
    fi || { echo "$1 should refuse what this leaves: ${*:4}"; cat errors; exit 1; }
    for at in $(seq 8 $((size / 12)) $((size - 1))) $(places_of skipped-text); do
    for at in 0 $((size - 1)) $(places_of reached-text); do
    grep -abo "$1" whole | cut -d : -f 1 || true
    if "$1" 2> errors; then
    local after=$(($(last_length < whole) + 24))
    local from=$(($(head -c -$after whole | last_length) + 12 + after))
    local kept=$(($(last_length < whole) + 24))
    local size=$(stat -c %s whole)
    mv out expected
    printf '\x5a' | dd of="$1" bs=1 seek="$2" conv=notrunc status=none
    rm -f out
    tail -c 12 | od -An -tu4 -N4
    try "$1" "$2" no cp "$3" "$2"
    try "$1" "$2" no truncate -s $((size - 1)) "$2"
    try "$1" "$2" no truncate -s 0 "$2"
    try link app.rts no flip app.rts "$at"
    { head -c -$from whole; tail -c $from "other/$1" | head -c -$after; tail -c $after whole; } > "$1"
    { head -c -$kept whole; tail -c $kept "other/$1"; } > "$1"
# A listing ends with the lengths of the part that is always read, and of that with the pages.
# Checks that each step refuses a file that is cut short, of another kind, mixed from two builds or
# Copyright 2026 Anthropic PBC
# damaged where the step reads it. Damage that a step skips, as unreached, leaves its result the same.
# SPDX-License-Identifier: Apache-2.0
# spoil STEP FILE OTHER MAY_SKIP, where OTHER is a file of another kind
# Takes the listing, with its two lengths, from a build with other texts.
# The length that begins the last 12 bytes of the input.
# The same for an object's own index, which comes before the listing.
# This step reads objects whole.
# try STEP FILE MAY_SKIP DAMAGE...
#!/bin/bash
(cd other && publish)
below=(--interface "$core.rti" --codegen-interface "$core.rtc")
build() {
cat > low.rt <<'END'
cd "$1"
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
cp app.rts whole
cp low.rts whole
done
echo 'fn main() -> u8 { low::reached(&1u8) }' > app.rt
END
end=$(($(stat -c %s whole) - 24))
flip() {
for at in $((end - $(tail -c 24 whole | od -An -tu4 -N4))) $((end - $(tail -c 12 whole | od -An -tu4 -N4))) \
front
front() {
imports
imports() {
last_length() {
link() {
mix() {
mix_index() {
mkdir -p "$1"
mkdir -p other
mv out app.rtb
mv out app.rts
places_of() {
pub fn plain() -> u8 { b"reached-text"[1] }
pub fn reached<T>(_: &T) -> u8 { plain() + b"reached-text"[0] }
pub fn skipped<T>(_: &T) -> u8 { unused() + b"skipped-text"[0] }
pub fn unused() -> u8 { b"skipped-text"[1] }
publish
publish() {
rattle=$(realpath -s "$RATTLE")
sed 's/reached-text/REACHED-TEXT/' low.rt > other/low.rt
set -euo pipefail
specialize
specialize() {
spoil build low.rtc low.rti no
spoil build low.rtg low.rts yes
spoil build low.rti low.rtc no
spoil build low.rts low.rtg yes
spoil front low.rtc low.rti no
spoil front low.rti low.rtc no
spoil link low.rts low.rtg yes
spoil specialize app.rtb app.rts no
spoil specialize low.rtg low.rts yes
spoil() {
try imports low.rts no mix_index low.rts
try() {
}
}
}
}
}
}
}
}
}
}
}
}
}
