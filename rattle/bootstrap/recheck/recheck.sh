#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# recheck.sh PROGRAM OUTPUT CACHE...: makes an executable that meets claims/PROGRAM.antt, with only antt.
#
# Each CACHE is a folder of checked files, which some compiler left as it proved the program. List them
# after those that they use, and the verdict's last. Neither they nor that compiler are trusted.
#
# That compiler must not have been able to change this tree, or antt.
#
# With MIR and LISTING set, to the whole paths of a file of the program's MIR and of compiler/cli/listing's
# executable, it also checks that the proof is of that MIR. With OUTPUT set to -, it only checks.

set -euo pipefail
shopt -s inherit_errexit

here=$(dirname "$(realpath "$0")") root=$(realpath "$here/../..")
program=$1 output=$(realpath -- "$2") caches=()
for cache in "${@:3}"; do caches+=("$(realpath "$cache")"); done
verdict=${caches[-1]}
[ "$2" = - ] || rm -f "$output"
[ -z "$(find "${caches[@]}" ! -type f ! -type d -print -quit)" ] || { echo "error: a cache has a link or a special file" >&2; exit 1; }
[ -z "${MIR:-}" ] || : "${LISTING:?}" "${RUN_UNDER?names what runs LISTING, and may be empty only for a faithful build}"
export LC_ALL=C ANTT=${ANTT:-$root/build/cargo/release/antt} JOBS=${JOBS:-8}
limits=(--step-limit 400000000000 --memory-limit 256GiB)

if [ -z "${ANTT_CORE:-}" ]; then
  env -C "$root/../antt" CARGO_TARGET_DIR="$root/build/cargo" cargo build --release --locked --package antt-core
  ANTT_CORE=$root/build/cargo/release/antt-core
fi
"$root/bootstrap/mounts/generate.sh"
mkdir -p "${WORK:=$(mktemp -d)}" && cd "$WORK"
rm -rf src claim quoted ./*.cache
mkdir src claim quoted

# Excluded middle and choice are declared in antt's own library. The last step fails if anything uses them.
core() {
  "$ANTT_CORE" --kernel "${KERNEL:-new}" -j "$JOBS" "${limits[@]}" --arena-nodes 4000000000 \
    --allow-native-ext nat,char,string --allow-axioms Prim.Axiom.lem,Prim.Axiom.ac "$@"
}

# check CACHE FILE: starts from an empty cache, which then has all that the file imports.
check() {
  mkdir "$1"
  ANTT_CACHE_DIR=$PWD/$1 "$ANTT" check -j "$JOBS" "${limits[@]}" "$2" > "$1.log" 2>&1 || { cat "$1.log" >&2; exit 1; }
}

# mention NAME LEVEL TYPE TERM: a listing has the definitions that a statement mentions, so this writes one.
mention() {
  echo "\"Listing.$1\" : \"std.Path.◌≡◌\" {$2} ($3) ($4) ($4)"
  echo "\"Listing.$1\" = \"std.Path.refl\" {$2} ($3) ($4)"
}

# project NAME SOURCES FOLDER...: mounts every library that these projects do, and them too.
mounts() {
  local folder
  for folder; do
    printf '"%s": "%s",\n' "$(sed -En 's/^ *"name": "(.*)",/\1/p' "$folder/antt-project.json")" "$folder"
    sed -En 's|^ *"([^"]*)": "(\.\./[^"]*)",?|\1 \2|p' "$folder/antt-project.json" | while read -r name path; do
      printf '"%s": "%s",\n' "$name" "$(realpath "$folder/$path")"
    done
  done | sort -u
}
project() {
  printf '{"name": "%s", "src": "%s", "mounts": {\n%s\n}, "native-extensions": ["nat", "char", "string"]}\n' \
    "$1" "$2" "$(sed '$s/,$//')"
}

echo "the claim, from source" >&2
"$here/claim.sh" "$program" claim
check claim.cache claim/Claim/src/All.antt
mention claim 1 '"RattleLinuxInputs.Inputs.Inputs" → "RattleGuarantees.Guarantee.Claim" {0, 0}' '"Claim.Wanted.claim"' > claim.core.antt
core --show Listing.claim claim.cache claim.core.antt > claim.listing

echo "the MIR, as modules" >&2
# Names from the caches go into commands, so they may have only these characters.
name="[-A-Za-z0-9_.']*"
statement=$(for file in "$verdict"/Program*.oantt; do "$ANTT" print "$file"; done | grep -E "^sealed \"Program$name\.theorem\"")
theorem=$(cut -d'"' -f2 <<< "$statement")
crates=$(grep -oE "Quoted$name" <<< "$statement" | paste -sd' ')
number() { grep -oE "$1"' \(lit nat \[[0-9a-f ]*' <<< "$statement" | sed 's/.*\[//' | tr ' ' '\n' | tac | paste -sd '' | sed 's/^/0x0/'; }
cp "$verdict"/Quoted*.oantt quoted
mounts "$root/bootstrap/proof" "$root/logic/generated" | project Build src > antt-project.json
printf 'pub mod %s\n' Terms Loaded Crates Indices Whole Statics Result All > src/Lib.antt
cp "$here"/{Terms,Result}.antt src
printf 'use Build.Terms\nuse RattleGenerated.Terms as Quoting\nuse RattleGuarantees.Crates\n' > src/Loaded.antt
