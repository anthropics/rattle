









        ./app.build && status=0 || status=$?
        [[ $status == "$1" ]] || { echo "$level, ${limits[*]}: $2 exited with $status"; exit 1; }
        step build app --unproved $level "core=$core" "app=$2,core"
    "$rattle" "$1" --library-crates core --crate-name "$2" --output "$2.$1" "${limits[@]}" "${@:3}"
    done
    echo 'trait Step0 {} impl<T> Step0 for T {} fn needs<T: Step60>() {} fn main() -> u8 { needs::<u8>(); 0 }'
    for ((n = 1; n <= 60; n++)); do echo "trait Step$n {} impl<T> Step$n for T where *const T: Step$((n - 1)) {}"; done
    for level in "${@:3}"; do
    local level status
! step mir app chain.rt 2> errors && grep -q 'too large or deep' errors || { echo "the search should give up"; exit 1; }
# Builds programs with other limits than the build's, at each level and with no proofs, and runs them.
# Copyright 2026 Anthropic PBC
# exits STATUS ROOT LEVEL...
# Proving its bound takes a chain of 60 impls, each for a larger type.
# SPDX-License-Identifier: Apache-2.0
# step STEP CRATE ARGUMENT...
# The largest depth is allowed.
#!/bin/bash
cd "$1"
core=$here/../../library/core/src/lib.rt
exits 0 "$here/nested.rt" "${levels[@]}"
exits 0 chain.rt --baseline
exits 0 deeper.rt "${levels[@]}"
exits 133 "$here/nested.rt" "${levels[@]}"
exits 42 "$here/many_generics.rt" "${levels[@]}"
exits() {
here=$(realpath -s "$(dirname "$0")")
levels=(--baseline '' '-O3 --whole-program')
limits=()
limits=(--max-type-depth 20000)
limits=(--max-type-depth 299)
limits=(--max-type-depth 30 --search-depth 50)
limits=(--max-type-depth 30 --search-depth 70)
limits=(--max-type-depth 300)
limits=(--max-type-depth 4294967295)
mkdir -p "$1"
rattle=$(realpath -s "$RATTLE")
sed 's/300/20000/; s/301/20001/' "$here/nested.rt" > deeper.rt
set -euo pipefail
step mir app chain.rt
step() {
{
}
}
} > chain.rt
