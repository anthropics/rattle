

























          $0 = substr($0, at + 2)
          print substr($0, 1, at) > out
          start()
        held = word
        if (starts) { flush(); printf "%s", substr($0, 1, length($0) - length(word)) }
        print > out
        while (length($0) > 40000 && (at = index($0, "; pub const "))) {
        }
      ! grep -q '^record {failures = \[\]; unread = none' "Part${part}_$name" || break
      BEGIN { start() }
      echo "read_part 600 $crate ($(list $parts))" | step "Part${part}_$name" Part $syntax $parts "${crates[@]}"
      for (code = 32; code < 127; code++) spelled[code] = sprintf("%c", code)
      function start() { close(out); out = stem (++n); printf "" > out; print out, module }
      if (word in spelled && (starts || last == "∷" || last == "=")) {
      last = $0
      parts+=" Part${part}_$name"
      RS = " "
      spelled[10] = "\\n"; spelled[34] = "\\\""; spelled[92] = "\\\\"
      starts = sub(/^\(+/, "", word)
      word = $0
      {
      } else { flush(); printf "%s ", $0 }
      }' "${root%/*}/$file"
    ((size < 30000)) || { batch=$((batch + 1)) size=0; : > "Syntax${batch}_$name.list"; }
    (files_of ($(list $syntax)))"
    [ "$file" = "${root##*/}" ] && module= || module=${file%.rt}
    awk -v stem="pieces/$1.$((count += 1))." -v module="${module//\// }" '
    BEGIN {
    done
    echo "$piece $module" >> "Syntax${batch}_$name.list"
    echo "finish_crate $items Imported_$name" | step "Crate_$name" Named "Imported_$name" "${crates[@]}"
    echo "import_crate $crate ($(list $parts))" | step "Imported_$name" Named $syntax $parts "${crates[@]}"
    echo "name_crate $crate ($(list $parts))" | step "Crate_$name" Named $syntax $parts "${crates[@]}"
    for ((part = 1; ; part++)); do
    for (i = 2; $i != "[]," && i < NF; i += 2) path = path sprintf("%c", $i + 0)
    held != "" && $0 == "∷" { run = run spelled[held]; held = ""; last = $0; next }
    held != "" { flush(); printf "%s ", held; held = "" }
    if [[ $2 =~ ^(Parsed|Part|Named)$ ]]; then with_strings; else cat; fi | define "$1" "$2"
    if [[ $wanted = *" $crate "* ]]; then every="(then_named $every $crate)" below[$name]+=" $crate"; fi
    path = ""
    print "skipped", $1, path ":", (split($0, quoted, "\"") > 1 ? quoted[2] : "out of fuel")
    size=$((size + $(wc -c < "$piece")))
    {
    }
    }'
  "$ANTT" check --step-limit 400000000000 "src/$1.antt" > "$1.log" 2>&1 || { cat "$1.log" >&2; exit 255; }
  # Expanding all of a crate's own macros in one process may take too much memory.
  $1 ~ /^[0-9]+$/ {
  : > "Syntax${batch}_$name.list"
  [ -e "src/$1.antt" ] || sed 's/ {s = [^{}]*}//g' "$1" |
  awk 'function flush() { if (run != "") printf "text \"%s\" ++ ", run; run = "" }
  awk '{ print NR * 7919 % 10007, $NF }' | sort -n | cut -d' ' -f2 > statics
  batch=100 size=0
  crate="$items (record { name = text \"$name\"; dependencies = $(texts $dependencies); files = [] })
  crates+=("Crate_$name")
  define Whole Source BuiltIn Definers $(printf 'Mir%s ' "${cuts[@]:0:${#cuts[@]}-1}")
  done
  done
  done
  echo "${cuts[i - 1]} ${cuts[i]} $name"
  echo "(elim (id < ${cuts[middle]}) [ true ↦ $(search "$1" $middle) | false ↦ $(search $middle "$2") ])"
  echo "error: no contract is proved of the MIR, so the first argument has to be --unproved" >&2
  echo "items_of $every Crate_$name" | define "Seen_$name" Items ${below[$name]}
  echo "names: $name" >&2
  echo "parse_pieces [ $sources ]" | step "$1" Parsed
  echo "translate_batch Seen_$3 $1 $2" | step "Mir$1" Translated "Seen_$3"
  else
  evaluate "$@"
  every="(then_named $every Crate_$name)" items="(items_of $every Crate_$name)"
  every='(λ _. no_item)' below[$name]=
  exit 2
  fi
  fi
  find "${root%/*}" -name '*.rt' -printf '%P\n' | sort | while read -r file; do
  for crate in "${crates[@]}"; do
  if (($(cat "pieces/$name".* | wc -c) < 400000)); then
  if (($1 == middle)); then echo "Mir${cuts[middle]}"; return; fi
  if grep -qs macro_rules! "pieces/$name".*; then
  local middle=$((($1 + $2) / 2))
  local root file count=0
  local sources
  max_macro_depth = ${MAX_MACRO_DEPTH:-DEFAULT_MACRO_DEPTH} })"
  name=${starts[${cuts[i - 1]}]:-$name}
  path != "" { print path }' | sort -u > uncompiled
  pieces "$name" "$root" | while read -r piece module; do
  root=$(cd "$(dirname "$manifest")" && realpath -e --no-symlinks "$2")
  sources=$(while read -r piece module; do echo "($(texts $module), $(bytes < "$piece")),"; done < "$1.list")
  starts[$(head -c 200 "Crate_$name" | sed -En '1s/^[^=]*= \[\]; count = ([0-9]+).*/\1/p')]=$name
  syntax=$(ls Syntax???_"$name".list | sed 's/\.list$//') parts=
  s|\"mounts\": {|& \"RattleReference\": \"$here/..\", \"RattleStage0\": \"$here\",\
  wanted=" ${crates[0]} Crate_$name $(for it in $dependencies; do echo -n "${below[$it]} "; done)"
  { cat proof.log >&2; exit 1; }
  }' | tee skipped >&2
 $(for it in link linux object; do printf '"Rattle.%s": "%s",' $it "$here/../../build/mounts/$it"; done)|" "$here/../antt-project.json" > antt-project.json
 \"RattleMini\": \"$here/../../bootstrap/backend\", \"RattleMiniProof\": \"$here/../../bootstrap/proof\",\
"$ANTT" check --step-limit 400000000000 --memory-limit 256GiB "$here/../../bootstrap/proof/src/Theorem.antt" > proof.log 2>&1 ||
"$here/../../bootstrap/assemble.sh" made
"$here/../../bootstrap/mounts/generate.sh"
"$here/../mounts/generate.sh" --check
#
# A function whose body is refused changes no look-up, and one that is needed is missing or uncompiled.
# A process pays for each module that it imports, so a batch gets only the crates below its own.
# A run goes on from where the last one with the same WORK stopped.
# Copyright 2026 Anthropic PBC
# Each line has a skipped item's id, its path and the reason.
# Each line of the file CRATES has a crate's name, its root file and the earlier crates that it uses.
# evaluates. So each step is a process, which prints a module for later ones.
# MIR, in batches of items.
# Names, a crate at a time.
# pieces NAME ROOT: lists a crate's files, each with its module's path. A huge line is cut between constants.
# search LOW HIGH: a binary search for the batch that has the item `id`.
# SPDX-License-Identifier: Apache-2.0
# stage0.sh --unproved CRATES OUTPUT: compiles crates to an executable, with nothing but antt.
# step NAME TYPE [MODULE...]: evaluates a term once, for later steps to use.
# Syntax, in batches of a crate's files.
# The backend's proof comes first, so that a broken one doesn't wait for the front end.
# The first is core, and the last has main. antt reads no files, and frees no memory while it
# The functions that weren't compiled. One whose MIR faults would leave the theorem with nothing to say.
# The program has every static, even one that only uncompiled code names. The backend wants their ids out of order.
# unlisted LIST FILE: the lines of FILE that LIST lacks, or has less often.
# Writes "104 ∷ 105 ∷" as 'text "hi" ++', which antt checks and loads several times faster.
#!/bin/bash
[ -z "$missing" ] || { echo "$missing" >&2; exit 1; }
bytes() { echo "joined [ $(od -An -v -tu1 -w64 | sed -E 's/ +/, /g; s/^,(.*)/[\1 ],/') ]"; }
cut -d' ' -f3- skipped | awk '/: its header is refused$/ || !/::_*[a-z][A-Za-z0-9_]*: /' > skipped.paths
cuts=(0 $(grep -oE '[0-9]+' Ends))
declare -A below starts
done < "$manifest"
done < "$manifest"
done < "$manifest"
done | each translate
echo "$items" | define Every Items "${crates[@]}"
echo "batch_ends ${SOURCE_BYTES:-6000} Every" | evaluate Ends 'List ℕ' Every
echo "built_in_traits Every" | step BuiltIn 'List (List ℕ × ℕ)' Every
echo "definers Every" | step Definers 'List (ℕ × ℕ)' Every
echo "main_id Every" | evaluate Main ℕ Every
echo "MIR: $((${#cuts[@]} - 1)) batches" >&2
echo "paths_of Every ($(list $(sed -En 's/^function_item \(callee ([0-9]+) .*/\1/p' stubs)))" | evaluate Uncompiled 'List (List ℕ)' Every
echo "program_of $limits BuiltIn Definers $(cat Main) (λ id. $(search 0 $((${#cuts[@]} - 1))))" |
echo "syntax: $(ls Syntax*.list | wc -l) batches" >&2
effort="(record { search_depth = ${SEARCH_DEPTH:-DEFAULT_SEARCH_DEPTH};
every='(λ _. no_item)' items="(no_items $limits $effort)" crates=()
export -f step translate
export -f with_strings step bytes texts parse
export imports=$here/imports
fi
for ((i = 1; i < ${#cuts[@]}; i++)); do
for list in ${SKIPPED:-} ${UNCOMPILED:-}; do [ -f "$list" ] || { echo "error: there is no file $list" >&2; exit 2; }; done
here=$(dirname "$(realpath "$0")") manifest=$(realpath "$1") output=$(realpath "$2")
if [ "${1:-}" != --unproved ]; then
limits="(record { max_type_depth = ${MAX_TYPE_DEPTH:-DEFAULT_TYPE_DEPTH} })"
ls Syntax*.list | sed 's/\.list$//' | each parse
missing=$(unlisted "${SKIPPED:-}" skipped.paths; unlisted "${UNCOMPILED:-}" uncompiled)
mkdir -p "${WORK:=$(mktemp -d)}/src" && cd "$WORK"
mkdir -p pieces
mv made "$output"
parse() {
pieces() {
rm -f "$output"
rm -f Uncompiled
search() {
sed "s|: \"\\([.m]\\)|: \"$here/../\\1|; s|\"RattleReference\"|\"Build\"|
sed 's/^/not compiled: /' uncompiled >&2
set -euo pipefail
shift
shopt -s inherit_errexit
source "$here/../../bootstrap/modules.sh"
step() {
texts() { for word; do printf 'text "%s" ∷ ' "$word"; done; echo '[]'; }
touch src/Lib.antt
tr -d '\n' < Uncompiled | awk -v RS='[]]' '{ path = ""; for (i = 1; i <= NF; i++) if (sub(/^\(*/, "", $i) && $i ~ /^[0-9]+$/) path = path sprintf("%c", $i + 0) }
translate() {
unlisted() { [ -z "$1" ] || comm -13 <(sort "$1") <(sort "$2") | sed "s|^|error: ${1##*/} lacks |"; }
while read -r name root _ || [ "$name" ]; do
while read -r name root dependencies || [ "$name" ]; do
while read -r name root dependencies || [ "$name" ]; do
with_strings() {
{ grep -ho 'skipped = [^[][^;]*' src/Mir*.antt || [ $? = 1 ]; } | sed -E 's/\(([0-9]+),/\n\1/g' | awk '
{ grep -oh 'of_static record {id = [0-9]*' src/Mir*.antt || [ $? = 1 ]; } |
}
}
}
}
}
}
