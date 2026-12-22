














        --spawn_strategy=local --disk_cache= --noremote_accept_cached 2> "$work/errors" ||
        [[ $text == *"${!i}"* ]] || { echo "$file doesn't have: ${!i}" >&2; return 1; }
        select(.targetLabel // "" | startswith($package))
        text=${text/"${!i}"/"${!j}"}
        { cat "$work/errors" >&2; return 1; }
        | '"$1" "$work/log" | sort
        | .name = (.targetLabel | sub(".*:"; "")) + " " + (.mnemonic | ltrimstr("Rattle"))
    # The engine has no disk cache yet, so a process that stays up shows what reruns inside a crate.
    $reruns library "$work/original" $here | sed 's/^/  /'
    (cd "bazel-bin/$here" && find [abc] -maxdepth 1 -type f | sort | xargs sha256sum)
    bazel --quiet build "//$1:$2" >&2 && cp "bazel-bin/$1/$2" "$work" && echo "$work/$2"
    bazel build "${1:-//$here/c}" --//bazel:rattle="//$here:pausing_rattle" --execution_log_json_file="$work/log" \
    build
    build || title+=" (the build failed)"
    checksums > "$work/before"
    cp -r "$work"/original/[abc] $here
    done
    echo "  changed: $(checksums | grep -vxFf "$work/before" | sed 's|.*/||' | paste -sd' ')"
    echo "  reran:   $(actions .name | paste -sd, | sed 's/,/, /g')"
    echo "$title"
    for ((i = 3, j = 4; j <= $#; i += 2, j += 2)); do
    jq --raw-output --arg package "//$here/" '
    local title=$1 file=$here/$2 text
    printf '%s\n' "$text" > "$file"
    text=$(< "$file")
# Applies a filter to each action that the last build ran for these crates.
# Copyright 2026 Anthropic PBC
# edit TITLE FILE [OLD NEW]...
# Run it from the workspace's root. It edits the sources in place, and puts them back.
# Shows, from Bazel's own log of actions, that these crates build separately, in a pipeline, and stop early.
# SPDX-License-Identifier: Apache-2.0
# The pause below would time out while the library builds.
#!/bin/bash
actions '"\(.metrics.startTime[11:23])  \(.metrics.totalTime)  \(.name)"'
actions '"\(.name): \([.inputs[].path | select(test("/separate/[abc]/")) | sub(".*/separate/"; "")] | join(" "))"'
actions() {
build
build
build //library/std
build() {
built() {
checksums() {
cp -r $here "$work/original"
echo
echo
echo "## Pipelined: the theorem of a is held up until those of b and c are done"
echo "## Separate: what each action can read"
echo "## Stops early"
echo "$rattle" > $here/compiler.path
edit() {
here=tests/programs/separate
rattle=${RATTLE:-$(built compiler/cli/rattle rattle)}
reruns=${RERUNS:-$(built compiler/driver/tests/reruns reruns)}
rm -rf bazel-bin/$here/[abc]/[abc].*
set -euo pipefail
source $here/edits.sh
trap 'cp -r "$work"/original/[abc] $here; rm -rf "$work" $here/compiler.path' EXIT
work=$(mktemp -d)
}
}
}
}
}
