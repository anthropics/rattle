#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Takes ANTT JOBS FOLDER OUT AXIOM,.. FOLDER=PROJECT.. -- CHECKED.., and checks the library that is placed at FOLDER.
# Each CHECKED is the OUT of a library below it, which antt takes on trust.
set -euo pipefail

antt=$1 jobs=$2 folder=$3 out=$4
IFS=, read -ra axioms <<< "Prim.Axiom.lem,Prim.Axiom.ac,$5"
shift 5
layout=()
while [ "$1" != -- ]; do
  layout+=("$1")
  shift
done
shift

# Any other path could place a library where the search for axioms doesn't look.
for path in "$folder" "${layout[@]%%=*}"; do
  if [[ ! $path =~ ^[[:alnum:]_-]+(/[[:alnum:]_-]+)*$ ]]; then
    echo "$path: a library's folder has to be a relative path of letters, digits, - and _" >&2
    exit 1
  fi
done

work=$(mktemp -d)
