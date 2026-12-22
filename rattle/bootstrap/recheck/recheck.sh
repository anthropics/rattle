


















      printf '"%s": "%s",\n' "$name" "$(realpath "$folder/$path")"
    "$1" "$2" "$(sed '$s/,$//')"
    "($same) (\"$theorem\" {0})"
    --allow-native-ext nat,char,string --allow-axioms Prim.Axiom.lem,Prim.Axiom.ac "$@"
    -v terms=RattleGenerated.Terms -f "$here/quote.awk" cut.listing
    [ "$(number '\)\)' | digits)" = "$(od -An -tx8 -j4 -N8 --endian=little cut.mir | digits)" ] ||
    done
    printf '"%s": "%s",\n' "$(sed -En 's/^ *"name": "(.*)",/\1/p' "$folder/antt-project.json")" "$folder"
    sed -En 's|^ *"([^"]*)": "(\.\./[^"]*)",?|\1 \2|p' "$folder/antt-project.json" | while read -r name path; do
    { echo "error: the file's limits or main aren't the proof's" >&2; exit 1; }
  "$ANTT_CORE" --kernel "${KERNEL:-new}" -j "$JOBS" "${limits[@]}" --arena-nodes 4000000000 \
  # It runs in a folder of its own, since this one has the statement.
  [ "$(number max_type_depth | digits)" = "$(od -An -tx4 -N4 --endian=little cut.mir | digits)" ] &&
  ANTT_CACHE_DIR=$PWD/$1 "$ANTT" check -j "$JOBS" "${limits[@]}" "$2" > "$1.log" 2>&1 || { cat "$1.log" >&2; exit 1; }
  ANTT_CORE=$root/build/cargo/release/antt-core
  awk -v crates="$(grep -oE '^"Quoted-[0-9]+.code' cut.listing | tr -d '"' | paste -sd' ')" \
  cp crates "$own"
  digits() { sed -E 's/^ *(0x)?0*//'; }
  done | sort -u
  echo "\"Build.Terms.nil\" $code $(printf ')%.0s' $crates)")" > quoted.core.antt
  echo "\"Final.theorem\" = \"Build.Result.result\" $proved \"Claim.Wanted.claim\"" \
  echo "\"Listing.$1\" : \"std.Path.◌≡◌\" {$2} ($3) ($4) ($4)"
  echo "\"Listing.$1\" = \"std.Path.refl\" {$2} ($3) ($4)"
  echo '"Final.is_proved" : "Prim.Unit" {0}'
  echo '"Final.is_proved" = let it : "Build.Result.Wanted" "Claim.Wanted.claim" = "Final.theorem" in record {}'
  echo '"Final.theorem" : "Build.Result.Wanted" "Claim.Wanted.claim"'
  env -C "$own" $RUN_UNDER "$LISTING" file crates < "$MIR" > cut.mir
  env -C "$own" $RUN_UNDER "$LISTING" terms crates < cut.mir > cut.listing
  env -C "$root/../antt" CARGO_TARGET_DIR="$root/build/cargo" cargo build --release --locked --package antt-core
  for folder; do
  local folder
  mkdir "$1"
  own=$(mktemp -d)
  printf '{"name": "%s", "src": "%s", "mounts": {\n%s\n}, "native-extensions": ["nat", "char", "string"]}\n' \
  rm src/Mir*
  sed -i '/Mir/d' src/Lib.antt
  sed -n '1,/^native extensions enabled/d; p; /^"Listing.claim" :/q' "$1" | awk -v RS= '{ gsub(/\n/, " ¶ "); print }' | sort
  { echo "error: the proof isn't for a type depth of $depth; MAX_TYPE_DEPTH chooses another" >&2; exit 1; }
! grep -qF 'its body is not printed' claim.listing || { echo "error: the claim is too large to compare" >&2; exit 1; }
! grep -qvxE '[0-9]+' statics || { echo "error: a static has no id" >&2; exit 1; }
"$here/claim.sh" "$program" claim
"$root/bootstrap/mounts/generate.sh"
#
#
#
# after those that they use, and the verdict's last. Neither they nor that compiler are trusted.
# check CACHE FILE: starts from an empty cache, which then has all that the file imports.
# Copyright 2026 Anthropic PBC
# Each CACHE is a folder of checked files, which some compiler left as it proved the program. List them
# Excluded middle and choice are declared in antt's own library. The last step fails if anything uses them.
# executable, it also checks that the proof is of that MIR. With OUTPUT set to -, it only checks.
# mention NAME LEVEL TYPE TERM: a listing has the definitions that a statement mentions, so this writes one.
# Names from the caches go into commands, so they may have only these characters.
# project NAME SOURCES FOLDER...: mounts every library that these projects do, and them too.
# recheck.sh PROGRAM OUTPUT CACHE...: makes an executable that meets claims/PROGRAM.antt, with only antt.
# SPDX-License-Identifier: Apache-2.0
# That compiler must not have been able to change this tree, or antt.
# The caches choose this limit, and the claim holds only at it.
# The caches have their own copies of the crates' specs, which the claim now cites.
# The modules can also come from a file of MIR. Then the proof is of the file that this leaves in cut.mir.
# With MIR and LISTING set, to the whole paths of a file of the program's MIR and of compiler/cli/listing's
#!/bin/bash
[ "$(grep -c "^-- it rests on .*; axioms: none$" final.listing)" = 2 ] || { echo "error: the proof uses an axiom" >&2; exit 1; }
[ "$(number max_type_depth | sed -E 's/^0x0*//')" = "$(printf %x "$depth")" ] ||
[ "$2" != - ] || exit 0
[ "$2" = - ] || rm -f "$output"
[ "$sum" = "$(program_sum)" ] || { echo "error: the program has changed" >&2; exit 1; }
[ -z "$(find "${caches[@]}" ! -type f ! -type d -print -quit)" ] || { echo "error: a cache has a link or a special file" >&2; exit 1; }
[ -z "${MIR:-}" ] || : "${LISTING:?}" "${RUN_UNDER?names what runs LISTING, and may be empty only for a faithful build}"
[[ $(items claim.listing) == *'"Listing.claim" :'* ]] || { echo "error: the claim has no listing" >&2; exit 1; }
abbrev pub limits : CompilationConfig
abbrev pub main : ℕ
abbrev pub value : Source
ANTT_CACHE_DIR=$PWD/build.cache "$root/bootstrap/assemble.sh" made
cat > src/Whole.antt << END
check build.cache src/All.antt
check claim.cache claim/Claim/src/All.antt
check terms.cache src/Loaded.antt
check() {
code='"RattleGuarantees.Crates.CrateCode"'
core --show Listing.claim --show Final.is_proved build.cache "${caches[@]}" claim.only.cache {claim,final}.core.antt > final.listing
core --show Listing.claim claim.cache claim.core.antt > claim.listing
core --show Listing.code terms.cache quoted quoted.core.antt | awk -v crates="$crates" -f "$here/quote.awk"
core() {
cp "$here"/{Terms,Result}.antt src
cp "$verdict"/Quoted*.oantt quoted
cp claim.cache/Claim.Wanted.oantt claim.only.cache
crates=$(grep -oE "Quoted$name" <<< "$statement" | paste -sd' ')
depth=${MAX_TYPE_DEPTH:-$(sed -En 's/^pub const DEFAULT_TYPE_DEPTH: u32 = ([0-9]+);/\1/p' "$root/compiler/limits/src/lib.rt")}
diff <(items claim.listing) <(items final.listing) >&2 || { echo "error: the caches' specs differ from the source's" >&2; exit 1; }
echo "$output meets $here/claims/$program.antt"
echo "the backend's proof, and the MIR" >&2
echo "the claim, from source" >&2
echo "the executable" >&2
echo "the MIR, as modules" >&2
echo "the program's proof" >&2
echo 'use Build.Result' > src/All.antt
END
export LC_ALL=C ANTT=${ANTT:-$root/build/cargo/release/antt} JOBS=${JOBS:-8}
fi
fi
for cache in "${@:3}"; do caches+=("$(realpath "$cache")"); done
from Build.Indices use value as indices
from Prim.Native.Nat use ℕ
from RattleLanguage.Limits use CompilationConfig
from RattleMini.Index use source_of
from RattleMini.Source use Source
here=$(dirname "$(realpath "$0")") root=$(realpath "$here/../..")
if [ "${MIR:-}" ]; then
if [ -z "${ANTT_CORE:-}" ]; then
items() {
level=$(sed -En 's/.*main-guarantee" ([0-9]+) ⊔.*/\1/p' <<< "$statement")
limits = record { max_type_depth = $(number max_type_depth) }
limits=(--step-limit 400000000000 --memory-limit 256GiB)
list $(< statics) | imports=$root/bootstrap/imports define Statics 'List ℕ'
main = $(number '\)\)')
mention claim 1 '"RattleLinuxInputs.Inputs.Inputs" → "RattleGuarantees.Guarantee.Claim" {0, 0}' '"Claim.Wanted.claim"' > claim.core.antt
mention code 0 "\"std.List.Defs.List\" {0} $code" "$(printf "\"Build.Terms.cons\" $code \"%s\" (" $crates
mention() {
mkdir -p "${WORK:=$(mktemp -d)}" && cd "$WORK"
mkdir claim.only.cache
mkdir src claim quoted
mounts "$root/bootstrap/proof" "$root/logic/generated" | project Build src > antt-project.json
mounts() {
mv made "$output"
name="[-A-Za-z0-9_.']*"
number() { grep -oE "$1"' \(lit nat \[[0-9a-f ]*' <<< "$statement" | sed 's/.*\[//' | tr ' ' '\n' | tac | paste -sd '' | sed 's/^/0x0/'; }
printf 'pub mod %s\n' Terms Loaded Crates Indices Whole Statics Result All > src/Lib.antt
printf 'use Build.Terms\nuse RattleGenerated.Terms as Quoting\nuse RattleGuarantees.Crates\n' > src/Loaded.antt
program=$1 output=$(realpath -- "$2") caches=()
program_sum() { cat src/{Whole,Statics,Indices,Mir}*.antt build.cache/Build.{Whole,Statics,Indices,Mir}*.oantt | sha256sum; }
project() {
proved="($(grep -oE "\"$name\.main-guarantee\"" <<< "$statement") {${level:-0}} $target)"
rm -rf src claim quoted ./*.cache
same=$(< "$here/claims/$program.same")
same=${same//PROVED/"$proved"}
same=${same//TARGET/"$target"}
set -euo pipefail
shopt -s inherit_errexit
source "$root/bootstrap/modules.sh"
statement=$(for file in "$verdict"/Program*.oantt; do "$ANTT" print "$file"; done | grep -E "^sealed \"Program$name\.theorem\"")
sum=$(program_sum)
target='("RattleSpecs.ThisTarget.targeting" "RattleLanguage.Target.x86_64")'
theorem=$(cut -d'"' -f2 <<< "$statement")
value = source_of limits indices main
verdict=${caches[-1]}
{
}
}
}
}
}
}
} > final.core.antt
