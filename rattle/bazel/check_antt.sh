






    echo "$path: a library's folder has to be a relative path of letters, digits, - and _" >&2
    exit 1
  echo "$folder: a project file can't have a backslash, or any \"axioms\" but ${axioms[*]}" >&2
  exit 1
  exit 1
  fi
  find "$PWD/$checked" -name '*.oantt' -exec ln -sft "$work/cache" {} +
  grep -v ' 0 rejected, 0 with holes$' <<<"$said" >&2
  if [[ ! $path =~ ^[[:alnum:]_-]+(/[[:alnum:]_-]+)*$ ]]; then
  layout+=("$1")
  projects=${projects//"\"$name\""/}
  shift
"$(dirname "$0")/lay_out.sh" "$work/tree" "${layout[@]}"
# antt accepts whichever axioms a project file lists. A backslash could spell that key another way.
# Any other path could place a library where the search for axioms doesn't look.
# Copyright 2026 Anthropic PBC
# Each CHECKED is the OUT of a library below it, which antt takes on trust.
# Only the antt that rechecks a release prints such lines.
# SPDX-License-Identifier: Apache-2.0
# Takes ANTT JOBS FOLDER OUT AXIOM,.. FOLDER=PROJECT.. -- CHECKED.., and checks the library that is placed at FOLDER.
#!/bin/bash
antt=$1 jobs=$2 folder=$3 out=$4
antt=$PWD/$antt
done
done
done
done
fi
fi
find "$work/cache" -maxdepth 1 -type f -name '*.oantt' -exec mv -t "$out" {} +
for checked; do
for name in "${axioms[@]}"; do
for path in "$folder" "${layout[@]%%=*}"; do
grep '^KERNELS' <<<"$said" >&2 || true
if ! said=$(cd "$work/tree" && ANTT_CACHE_DIR=$work/cache "$antt" check -j "$jobs" "$folder/src" 2>&1); then
if [[ $projects =~ axioms|\\ ]]; then
IFS=, read -ra axioms <<< "Prim.Axiom.lem,Prim.Axiom.ac,$5"
layout=()
mkdir "$work/cache"
projects=$(find "$work/tree" -name antt-project.json -exec cat {} +)
projects=$(sed -zE 's/"axioms": *\[[,[:space:]]*\]//g' <<< "$projects")
set -euo pipefail
shift
shift 5
trap 'rm -rf "$work"' EXIT
while [ "$1" != -- ]; do
work=$(mktemp -d)
