#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Shows, from Bazel's own log of actions, that these crates build separately, in a pipeline, and stop early.
# Run it from the workspace's root. It edits the sources in place, and puts them back.
set -euo pipefail

here=tests/programs/separate
work=$(mktemp -d)
cp -r $here "$work/original"
trap 'cp -r "$work"/original/[abc] $here; rm -rf "$work" $here/compiler.path' EXIT

built() {
    bazel --quiet build "//$1:$2" >&2 && cp "bazel-bin/$1/$2" "$work" && echo "$work/$2"
}
rattle=${RATTLE:-$(built compiler/cli/rattle rattle)}
reruns=${RERUNS:-$(built compiler/driver/tests/reruns reruns)}
echo "$rattle" > $here/compiler.path

build() {
    bazel build "${1:-//$here/c}" --//bazel:rattle="//$here:pausing_rattle" --execution_log_json_file="$work/log" \
        --spawn_strategy=local --disk_cache= --noremote_accept_cached 2> "$work/errors" ||
        { cat "$work/errors" >&2; return 1; }
}

# Applies a filter to each action that the last build ran for these crates.
actions() {
    jq --raw-output --arg package "//$here/" '
        select(.targetLabel // "" | startswith($package))
        | .name = (.targetLabel | sub(".*:"; "")) + " " + (.mnemonic | ltrimstr("Rattle"))
        | '"$1" "$work/log" | sort
}

checksums() {
    (cd "bazel-bin/$here" && find [abc] -maxdepth 1 -type f | sort | xargs sha256sum)
}

# edit TITLE FILE [OLD NEW]...
