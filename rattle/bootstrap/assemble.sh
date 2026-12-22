









        cursor += slot(w[3], w[4]); count += 24 * w[5]
        item[n] = substr(line[section, i], length(w[1] w[2] w[3] w[4] w[5]) + 6)
        key[++n] = w[2]; offset[n] = int((cursor + w[4] - 1) / w[4]) * w[4]
        split(line[section, i], w, " ")
      first_key[made] = key[1]
      for (n = 0; n < batch && cursor - start[made] < bytes && i <= lines[section]; i++) {
      pointers, size["constant"], size["code"], size["data"], size["zeros"], size["local"]
      print entries(1, n) > ("Entries" made); close("Entries" made)
      start[++made] = cursor; count = 0
      term[made] = "(batch (record { start = " start[made] "; end = " cursor "; pointers = " count "; entries = λ _. Entries" made " }))"
      }
    bss = data + pages(size["data"]); locals = bss + pages(size["zeros"]) + 4096
    for (i = 1; i <= lines[section] || made < low; ) {
    if (low == high) return term[low]
    if (low > high) return "no_entries"
    low = made + 1
    middle = int((low + high + 1) / 2)
    middle = int((low + high) / 2)
    printf " rodata = %s; text = %s;", lay("constant", rodata), lay("code", text)
    printf " variables = %s; bss = %s; locals = %s }\n", lay("data", data), lay("zeros", bss), lay("local", locals)
    printf "record { sizes = record { pointers = %d; rodata = %d; text = %d; variables = %d; bss = %d; locals = %d };",
    return "(entry " entries(low, middle - 1) " " key[middle] " (at (" item[middle] ") " offset[middle] ") " entries(middle + 1, high) ")"
    return "(split " batches(low, middle - 1) " " first_key[middle] " " start[middle] " " batches(middle, high) ")"
    return batches(low, made)
    rodata = 4096 + pages(pointers); text = rodata + pages(size["constant"]); data = text + pages(size["code"])
    { echo "error: piece $1 has no value" >&2; return 1; }
    }
  'pub value : Whole.declarations.target ≡ x86_64' 'value = refl' > src/Target.antt
  [ "$(grep -c '' "Piece$1")" = 1 ] && grep -qxE 'some (\[\]|\(([0-9]+ ∷ )+\[\]\))' "Piece$1" ||
  [ -s new ] || break
  awk '{ print NR * 7919 % 10007, $1 }' | sort -n | cut -d' ' -f2)
  count=$(wc -l < new)
  echo "$2" | evaluate "$1" 'List String' "${@:3}"
  echo "piece Whole Statics Layout $1" | evaluate "Piece$1" 'Option (List ℕ)' Whole Statics Layout
  echo "survey: $count items" >&2
  END {
  function batches(low, high,   middle) {
  function entries(low, high,   middle) {
  function lay(section, cursor,   low, n, i, w, count) {
  function pages(size) { return (int(size / 4096) + 1) * 4096 }
  function slot(size, align,   room) { room = int((size + align + 14) / 16) * 16; return room < 16 ? 16 : room }
  lines=$(((count + JOBS - 1) / JOBS))
  printf '%s\n' "_${round}_"* | each survey_batch
  sed -n 's/^needs //p' Survey*.lines | sort -u | comm -23 - seen > new
  sort -o seen seen new
  split --lines=$((lines < 40 ? 40 : lines > ${BATCH:=300} ? BATCH : lines)) new "_${round}_"
  tr ';' '\n' < "$1" | grep -oE '(needs|code|stub|missing|constant|data|zeros|local) [^"]*[^" ]' > "$1.lines" || [ $? = 1 ]
  { grep -oE '[0-9]+' "Piece$index" || [ $? = 1 ]; } | xargs -r printf '%016X\n'
  { section = $1 == "stub" ? "code" : $1; line[section, ++lines[section]] = $0; size[section] += slot($3, $4); pointers += 24 * $5 }
  }
  }
  }
  }' items > Layout
"$ANTT" check --step-limit 400000000000 --memory-limit 256GiB src/Compiled.antt > proof.log 2>&1 || { cat proof.log >&2; exit 1; }
"$ANTT" check --step-limit 400000000000 --memory-limit 256GiB src/Target.antt > target.log 2>&1 || { cat target.log >&2; exit 1; }
#
# assemble.sh OUTPUT: compiles the MIR in this folder's module Whole, a `Source`, to an executable.
# Copyright 2026 Anthropic PBC
# Each line has an item's kind, hash, size, alignment and count of pointers, and then the item.
# Hints for the backend, which checks them. Each round surveys the items that the last one found.
# SPDX-License-Identifier: Apache-2.0
# The executable. The backend's theorem is about these pieces, in order, if each has a value.
# The ids go in a search tree, which has to be given them out of order.
# The program has the statics that it reaches, or those whose ids are in the file `statics`, in order.
# The theorem's other premise.
# The theorem, for the modules that the pieces are computed from, in the same cache.
# Writes a module of entries for each batch, and the term for the hints.
#!/bin/bash
: > seen
[ ! -e statics ] || sed 's/^/needs static_item /' statics > SurveyStatics.lines
[ "$(grep -c '' Count)" = 1 ]
[ -e statics ] && listed=$(cat statics) || listed=$(sed -n '/ static_item 2001$/d; s/.* static_item //p' items |
awk -v batch="$BATCH" -v bytes="${BATCH_BYTES:-300000}" '
cat Survey*.lines | grep -v '^needs' | sort -u | sort -s -k2,2n > items
chmod +x executable
cp "$here/Compiled.antt" src
define Layout Hints Entries* < Layout
done
done | sed -E 's/(..)(..)(..)(..)(..)(..)(..)(..)/\8\7\6\5\4\3\2\1/' | basenc --base16 --decode > executable
echo "$(wc -l < stubs) functions aren't compiled, and overflow if they are called; $PWD/stubs lists them" >&2
echo "code: $(cat Count) pieces" >&2
echo "piece_count Layout" | evaluate Count ℕ Layout
echo 'pub mod Compiled' >> src/Lib.antt
export -f piece
export -f survey survey_batch
export imports=$here/imports
for ((index = 0; index < $(cat Count); index++)); do
for ((round = 1000; ; round++)); do
for entries in Entries*; do define "$entries" Entries < "$entries"; done
grep '^stub' items | cut -d' ' -f6- > stubs || :
grep -qx 'pub mod Target' src/Lib.antt || echo 'pub mod Target' >> src/Lib.antt
grep -qxE "[0-9]+" Count
here=$(dirname "$(realpath "$0")") output=$(realpath "$1")
if cut -d' ' -f2 items | uniq -d | sed 's/^/error: two items have the hash /' | grep . >&2; then exit 1; fi
if grep '^missing' items | cut -d' ' -f6- | sed 's/^/error: the program needs, and has no MIR or layout for, /' | grep . >&2; then exit 1; fi
list $listed | define Statics 'List ℕ'
mv executable "$output"
piece() {
printf '%s\n' 'from Build.Whole use value as Whole' 'from RattleLanguage.Target use x86_64' 'from std.Path use refl, ◌≡◌' \
rm -f "$output"
rm -f _* Survey* Entries* Piece* Count src/{StepSurvey,StepPiece,Entries}*
sed -Ei '/Survey|Piece|Entries|Compiled/d' src/Lib.antt
seq 0 $(($(cat Count) - 1)) | each piece
set -euo pipefail
shopt -s inherit_errexit
source "$here/modules.sh"
survey SurveyMain "first_need Whole" Whole
survey SurveyRuntime "survey_runtime"
survey() {
survey_batch() { survey "Survey$1" "survey Whole [ $(paste -sd, "$1") ]" Whole; }
}
}
