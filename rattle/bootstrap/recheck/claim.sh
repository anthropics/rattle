








    "$(for it in $named; do grep "^\"$it\"" <<< "$libraries" || :; done)" "$below" > "$out/$1/antt-project.json"
    printf '"%s": "%s",\n' "$(grep -om1 '"name": *"[^"]*' "$file" | sed 's/.*"//')" "${file%/*}"
  [ ! -d "$root/$folder/lemmas" ] || cp -rLT "$root/$folder/lemmas" "$out/Rattle-$crate-specs/src/Lemmas"
  [ -e "$here/types/$1-$2.antt" ] || return 0
  below+="\"Rattle.$1.${2//-/.}\": \".\""
  below=${below%\".\"}"\"$out/Rattle-$1-$2\","
  cp -rL "$root/$folder/specs" "$out/Rattle-$crate-specs/src"
  crate_library "$@"
  crate_library "$crate" specs
  done)
  install -D -m 644 "$here/types/$1-$2.antt" "$out/Rattle-$1-$2/src/Lib.antt"
  library "Rattle-$1-$2" "$out/Rattle-$1-$2/src"
  local named
  mkdir -p "$out/$1"
  mkdir -p "$out/Rattle-$crate-specs"
  named=$(grep -RhoE '\b(Rattle[A-Za-z0-9]+|X86|X86User|std|native|text|reals|mathlib|seplogic)\.[A-Z]' "$2" | sed 's/..$//' | sort -u || :)
  printf '{"name": "%s", "src": "%s", "mounts": {\n%s%s}, "native-extensions": ["nat", "char", "string"]}\n' "$1" "$2" \
  while read -r file; do
  written "$crate" crate-declarations
  written "$crate" types
# claim.sh PROGRAM FOLDER: lays out the claim, and the crates that it cites under the names that the prover uses.
# Copyright 2026 Anthropic PBC
# crate_library CRATE PART: its sources are in place already.
# library NAME SOURCES: it mounts the crates before it, and the libraries that its files name.
# SPDX-License-Identifier: Apache-2.0
# The compiler makes these from a crate's source. Here they are written out, to be read beside it.
#!/bin/bash
below=
below=${below%,}
cp "$here/claims/$1.antt" "$out/Claim/src/Wanted.antt"
crate_library() {
done < <(tac "$here/claims/$1.crates")
echo 'use Claim.Wanted' > "$out/Claim/src/All.antt"
export LC_ALL=C
here=$(dirname "$(realpath "$0")") root=$(realpath "$here/../..") out=$(realpath "$2")
libraries=$(find -L "$root"/{logic,compiler,antt/lib,antt/port} -name antt-project.json -not -path '*/tests/*' |
library Claim "$out/Claim/src"
library() {
mkdir -p "$out/Claim/src"
printf 'pub mod Wanted\npub mod All\n' > "$out/Claim/src/Lib.antt"
set -euo pipefail
shopt -s inherit_errexit
while read -r crate folder; do
written() {
}
}
}
