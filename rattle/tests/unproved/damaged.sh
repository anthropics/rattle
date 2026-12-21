#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Checks that each step refuses a file that is cut short, of another kind, mixed from two builds or
# damaged where the step reads it. Damage that a step skips, as unreached, leaves its result the same.
set -euo pipefail

rattle=$(realpath -s "$RATTLE")
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
mkdir -p "$1"
cd "$1"

below=(--interface "$core.rti" --codegen-interface "$core.rtc")

front() {
    "$rattle" bodies --crate-name app "${below[@]}" --interface low.rti --codegen-interface low.rtc \
        --output out app.rt
}

specialize() {
    "$rattle" object --crate-name app --output out app.rtb "$core.rtg" low.rtg
}

link() {
    "$rattle" link --unproved --crate-name app --output out "$core.rts" low.rts app.rts
}

build() {
    "$rattle" build --unproved --crate-name app --output out "core=$core.rti" low=low.rti,core app=app.rt,core,low
}

flip() {
    printf '\x5a' | dd of="$1" bs=1 seek="$2" conv=notrunc status=none
    ! cmp -s "$1" whole || printf '\xa5' | dd of="$1" bs=1 seek="$2" conv=notrunc status=none
}

# The length that begins the last 12 bytes of the input.
last_length() {
    tail -c 12 | od -An -tu4 -N4
}

# Takes the listing, with its two lengths, from a build with other texts.
mix() {
    local kept=$(($(last_length < whole) + 24))
    { head -c -$kept whole; tail -c $kept "other/$1"; } > "$1"
}

# The same for an object's own index, which comes before the listing.
mix_index() {
    local after=$(($(last_length < whole) + 24))
    local from=$(($(head -c -$after whole | last_length) + 12 + after))
    { head -c -$from whole; tail -c $from "other/$1" | head -c -$after; tail -c $after whole; } > "$1"
}

# This step reads objects whole.
imports() {
    "$rattle" imports --crate-name app --output out "$core.rts" low.rts app.rts
}

# try STEP FILE MAY_SKIP DAMAGE...
try() {
    "${@:4}"
    rm -f out
    if "$1" 2> errors; then
        [[ $3 == yes ]] && cmp -s out expected
    else
        grep -q '^error: ' errors && [[ ! -e out ]]
    fi || { echo "$1 should refuse what this leaves: ${*:4}"; cat errors; exit 1; }
    cp whole "$2"
