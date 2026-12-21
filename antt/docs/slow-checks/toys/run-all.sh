#!/usr/bin/env bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# usage: bash run-all.sh PATH-TO-ANTT
#
# Prints the figures and the words that docs/slow-checks.md and its entries quote. RESULTS.txt is that output
# for the antt that gave them, so  bash run-all.sh PATH-TO-ANTT | diff RESULTS.txt -  says what has moved since.
# It needs jq, uses no network, and writes only under a temporary directory, which it removes.
set -u

if [[ $# -ne 1 ]]; then
  echo "usage: bash run-all.sh PATH-TO-ANTT" >&2
  exit 2
fi
if ! command -v jq > /dev/null; then
  echo "run-all.sh: jq is needed" >&2
  exit 2
fi
ANTT=$(realpath -- "$1" 2> /dev/null)
if [[ ! -x "$ANTT" ]] || [[ -d "$ANTT" ]]; then
  echo "run-all.sh: $1 is not an executable file" >&2
  exit 2
fi
# antt ignores a relative ANTT_CACHE_DIR in favor of the user's own cache, so the directory is made absolute.
TMP=$(mktemp -d) || exit 1
TMP=$(realpath -- "$TMP")
trap 'rm -rf -- "$TMP"' EXIT
cd -- "$(dirname -- "${BASH_SOURCE[0]}")" || exit 1
export ANTT_CACHE_DIR="$TMP/cache"

# A fifth of the default, so that the toys that are meant to be refused end soon.
AT=(--step-limit 10000000)

# The report of src/FILE.antt under the flags given, or else under AT; each is made once.
report() { # FILE [antt flags]
  local file=$1 kept
  shift
  [[ $# -eq 0 ]] && set -- "${AT[@]}"
  kept="$TMP/$file$(printf '%s' "$*" | tr -c 'a-zA-Z0-9' '_').json"
  [[ -f "$kept" ]] || "$ANTT" report --no-cache "$@" "src/$file.antt" > "$kept"
  cat "$kept"
}

# shellcheck disable=SC2016  # $re, $f and $s are jq's
ROW='.declarations[] | select(.name | test($re)) | .steps as $s
  | [$f, .name, ([.status, .errors[0].kind // empty] | join(" ")), $s.elaboration, $s.kernel, $s.largest_task.kernel,
     ($s.phases | to_entries | sort_by(-.value) | .[0:3]
      | map("\(.key) \(.value * 100 / ([$s.elaboration, 1] | max) | floor)%") | join(" ")),
     .memory.elaboration_peak_charged_bytes, .memory.kernel_peak_charged_bytes]
  | @tsv'
rows() { # FILE REGEX [antt flags]
  local file=$1 regex=$2
  shift 2
  report "$file" "$@" | jq -r --arg f "$file${*:+ $*}" --arg re "$regex" "$ROW"
}

sums() { # FILE REGEX
  report "$1" | jq -r --arg f "$1" --arg re "$2" '.declarations | map(select(.name | test($re)))
    | [$f, "the sum over \($re)", (map(.steps.elaboration) | add), (map(.steps.kernel) | add)] | @tsv'
}

# Entry 0's declarations, summed by the sizes in their names.
by_sizes() { # FILE
  report "$1" | jq -r --arg f "$1" '
    def sizes: .name | sub("^[ws]"; "") | sub("_h[0-9]+$"; "");
    .declarations | map(select(.name != "trans")) | group_by(sizes) | .[]
    | [$f, (.[0] | sizes), (map(.steps.elaboration) | add), (map(.steps.kernel) | add)] | @tsv'
}

# The first error and the notes of one declaration.
words() { # FILE NAME [antt flags]
  local file=$1 name=$2
  shift 2
  report "$file" "$@" | jq -r --arg f "$file${*:+ $*}" --arg n "$name" '.declarations[] | select(.name == $n)
    | (.errors[0:1][] | "\($f) \($n): \(.kind): \(.message)"), (.notes[] | "\($f) \($n): note: \(.message)")'
}

# The first row of one table of steps.spent.
spent() { # FILE NAME TABLE [antt flags]
  local file=$1 name=$2 table=$3
  shift 3
  report "$file" "$@" | jq -rc --arg f "$file" --arg n "$name" --arg t "$table" \
    '.declarations[] | select(.name == $n) | .steps.spent[$t][0] | del(.span) | "\($f) \($n) \($t): \(.)"'
}

# Look 2 of the index: the definitions that were unfolded for NAME.
# shellcheck disable=SC2016  # $0 is awk's
RECORD_OF='/^record/ { p = 0; split($0, a, " — "); k = split(a[2], b, ", "); for (i = 1; i <= k; i++) if (b[i] == n) p = 1 } p'
look2() { # FILE NAME
  "$ANTT" check "${AT[@]}" "src/$1.antt" > /dev/null 2>&1
  printf '%s %s: ' "$1" "$2"
  "$ANTT" print "$ANTT_CACHE_DIR/records/toys.$1.decls.oantt" | awk -v n="$2" "$RECORD_OF" \
    | grep -o '^  body  *[^ ]*' | sed 's/^  body  *toys\.[A-Za-z0-9]*\.//' | paste -s -d ' '
}

# A project under TMP that holds the toys named, and whatever the caller adds to its src.
project() { # NAME TOY…
  local dir="$TMP/$1" toy
  shift
  mkdir -p "$dir/src"
