#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# stage0.sh --unproved CRATES OUTPUT: compiles crates to an executable, with nothing but antt.
#
# Each line of the file CRATES has a crate's name, its root file and the earlier crates that it uses.
# The first is core, and the last has main. antt reads no files, and frees no memory while it
# evaluates. So each step is a process, which prints a module for later ones.
# A run goes on from where the last one with the same WORK stopped.

set -euo pipefail
shopt -s inherit_errexit

if [ "${1:-}" != --unproved ]; then
  echo "error: no contract is proved of the MIR, so the first argument has to be --unproved" >&2
  exit 2
fi
shift

here=$(dirname "$(realpath "$0")") manifest=$(realpath "$1") output=$(realpath "$2")
rm -f "$output"
for list in ${SKIPPED:-} ${UNCOMPILED:-}; do [ -f "$list" ] || { echo "error: there is no file $list" >&2; exit 2; }; done
"$here/../mounts/generate.sh" --check
"$here/../../bootstrap/mounts/generate.sh"
mkdir -p "${WORK:=$(mktemp -d)}/src" && cd "$WORK"

sed "s|: \"\\([.m]\\)|: \"$here/../\\1|; s|\"RattleReference\"|\"Build\"|
  s|\"mounts\": {|& \"RattleReference\": \"$here/..\", \"RattleStage0\": \"$here\",\
 \"RattleMini\": \"$here/../../bootstrap/backend\", \"RattleMiniProof\": \"$here/../../bootstrap/proof\",\
 $(for it in link linux object; do printf '"Rattle.%s": "%s",' $it "$here/../../build/mounts/$it"; done)|" "$here/../antt-project.json" > antt-project.json
touch src/Lib.antt
export imports=$here/imports
source "$here/../../bootstrap/modules.sh"

# The backend's proof comes first, so that a broken one doesn't wait for the front end.
"$ANTT" check --step-limit 400000000000 --memory-limit 256GiB "$here/../../bootstrap/proof/src/Theorem.antt" > proof.log 2>&1 ||
  { cat proof.log >&2; exit 1; }

# Writes "104 ∷ 105 ∷" as 'text "hi" ++', which antt checks and loads several times faster.
with_strings() {
  awk 'function flush() { if (run != "") printf "text \"%s\" ++ ", run; run = "" }
    BEGIN {
      RS = " "
      for (code = 32; code < 127; code++) spelled[code] = sprintf("%c", code)
      spelled[10] = "\\n"; spelled[34] = "\\\""; spelled[92] = "\\\\"
    }
    held != "" && $0 == "∷" { run = run spelled[held]; held = ""; last = $0; next }
    held != "" { flush(); printf "%s ", held; held = "" }
    {
      word = $0
      starts = sub(/^\(+/, "", word)
      if (word in spelled && (starts || last == "∷" || last == "=")) {
        if (starts) { flush(); printf "%s", substr($0, 1, length($0) - length(word)) }
        held = word
      } else { flush(); printf "%s ", $0 }
      last = $0
    }'
}

# step NAME TYPE [MODULE...]: evaluates a term once, for later steps to use.
step() {
  evaluate "$@"
  [ -e "src/$1.antt" ] || sed 's/ {s = [^{}]*}//g' "$1" |
    if [[ $2 =~ ^(Parsed|Part|Named)$ ]]; then with_strings; else cat; fi | define "$1" "$2"
}

bytes() { echo "joined [ $(od -An -v -tu1 -w64 | sed -E 's/ +/, /g; s/^,(.*)/[\1 ],/') ]"; }

texts() { for word; do printf 'text "%s" ∷ ' "$word"; done; echo '[]'; }

# pieces NAME ROOT: lists a crate's files, each with its module's path. A huge line is cut between constants.
pieces() {
  local root file count=0
  root=$(cd "$(dirname "$manifest")" && realpath -e --no-symlinks "$2")
  find "${root%/*}" -name '*.rt' -printf '%P\n' | sort | while read -r file; do
    [ "$file" = "${root##*/}" ] && module= || module=${file%.rt}
    awk -v stem="pieces/$1.$((count += 1))." -v module="${module//\// }" '
      function start() { close(out); out = stem (++n); printf "" > out; print out, module }
      BEGIN { start() }
      {
        while (length($0) > 40000 && (at = index($0, "; pub const "))) {
          print substr($0, 1, at) > out
          start()
          $0 = substr($0, at + 2)
        }
        print > out
      }' "${root%/*}/$file"
  done
}

# Syntax, in batches of a crate's files.
mkdir -p pieces
while read -r name root _ || [ "$name" ]; do
  batch=100 size=0
  : > "Syntax${batch}_$name.list"
  pieces "$name" "$root" | while read -r piece module; do
    ((size < 30000)) || { batch=$((batch + 1)) size=0; : > "Syntax${batch}_$name.list"; }
    size=$((size + $(wc -c < "$piece")))
    echo "$piece $module" >> "Syntax${batch}_$name.list"
  done
done < "$manifest"

parse() {
  local sources
  sources=$(while read -r piece module; do echo "($(texts $module), $(bytes < "$piece")),"; done < "$1.list")
