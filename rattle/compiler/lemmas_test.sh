









  [ -d "$folder/src" ] && [ -d "$folder/lemmas" ] || continue
  [ -d "${children%.antt}" ] && grep -qvE '^((pub )?mod \w+|mod \w+ \{[^{}]*\} where|--.*|)$' "$file" && echo "$file" || true
  children=${file/specs\/Lemmas/lemmas}
  crate=$(sed -En 's/^    name = "(\w+)",/\1/p' "$build" | sed -n 1p)
  find -L "$folder/lemmas" -name '*.antt' -printf "Rattle.$crate.specs.Lemmas.%P\n"
  find -L compiler tools ! -path '*/examples/*' \( -name '*.rt' -o -path '*/specs/*.antt' \) -print0 | xargs -0 cat
  folder=${build%/*}
  grep -RlE '\baccept\b' compiler/antt/specs || true
  grep -RlE '\bmod ' compiler/antt/accepted/specs || true)
  { echo "Keep \`AnttMayPanic\` true and opaque."; exit 1; }
# A file can name its children by their last word, unless it only lists them.
# A path also names each module on the way, since those decide what it means.
# Copyright 2026 Anthropic PBC
# Fails if a clause or a spec names a module of some crate's lemmas/, which a reader of specs may skip.
# No proof may learn that `AnttMayPanic` holds. Only its own module could tell, or another of that name.
# Only one proof may say that antt accepted a project. A lemma here could pass that on to any other.
# SPDX-License-Identifier: Apache-2.0
# Whoever imports such a list can reach its children by a short path.
#!/bin/bash
[ "$marker" = $'pub AnttMayPanic : Type 0\nAnttMayPanic = Unit {0}\nis_true : AnttMayPanic\nunfolding AnttMayPanic\nis_true = tt' ] && [ -z "$others" ] ||
[ -d compiler/antt/accepted/specs ]
[ -n "$lemmas" ]
[ -z "$found" ] || { echo "Import a child of these by its whole path:"$'\n'"$found"; exit 1; }
[ -z "$found" ] || { echo "Move these to specs/Lemmas/, with what they import:"$'\n'"$found"; exit 1; }
[ -z "$parents" ] || { echo "Move the children of these to specs/Lemmas/:"$'\n'"$parents"; exit 1; }
[ -z "$passing" ] || { echo "These could pass on \`accept\`:"$'\n'"$passing"; exit 1; }
[ -z "$short" ] || { echo "Write each module's whole path:"$'\n'"$short"; exit 1; }
done | sed 's/\.antt$//; s,[./]Lib$,,; s|/|.|g' | sort)
done)
export LC_ALL=C
found=$(printf '%s\n' "$lemmas" "$named" | sort | uniq -d)
found=$(printf '%s\n' "$lists" "$paths" | sort | uniq -d)
lemmas=$(find -L compiler tools -name BUILD.bazel | while read -r build; do
lists=$(awk -F. '{ path = $1; for (i = 2; i < NF; i++) print path = path "." $i }' <<< "$lemmas" | sort -u)
marker=$(grep -vE '^(--.*|)$' compiler/antt/specs/Panics.antt)
named=$(echo "$paths" | awk -F. '{ path = $1; for (i = 2; i <= NF; i++) print path = path "." $i }' | sort -u)
others=$(grep -RlE '\bAnttMayPanic( :| =|[,}].* as )|as AnttMayPanic' compiler tools --include='*.antt' --include='*.rt' | grep -vx compiler/antt/specs/Panics.antt || true)
parents=$(find -L compiler tools -path '*/specs/Lemmas*.antt' | while read -r file; do
passing=$(find -L compiler/antt/lemmas compiler/antt/accepted/lemmas 2>/dev/null || true
paths=$(trusted | grep -oE "$whole" | sort -u)
set -euo pipefail
short=$(trusted | sed -E "s/$whole//g" | { grep -E '\bLemmas(\.[A-Z{]| as )|\b(use|from) \S*\bLemmas([ )]|$)|specs\.\{[^}]*\bLemmas\b' || true; })
trusted() {
whole='Rattle\.\w+\.specs\.Lemmas(\.[A-Z]\w*)+'
}
