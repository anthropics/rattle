





    "$rattle" bodies "${below[@]}" --output "$1/low.rtb" --export-output "$1/low.rtg" "$1/low.rt"
    "$rattle" interface "${below[@]}" --output "$1/low.rti" --codegen-output "$1/low.rtc" "$1/low.rt"
    "$rattle" object --crate-name low --output "$1/low.rts" "$1/low.rtb" "$core.rtg"
    "core=$core.rti" low=old/low.rti app=app.rt,core,low 2> errors &
    echo "pub fn copied<T>(_: &T) -> u8 { $2 } pub fn linked() -> u8 { $2 }" > "$1/low.rt"
    echo "the build took both versions"
    exit 1
    local below=(--crate-name low --interface "$core.rti" --codegen-interface "$core.rtc")
"$rattle" build --unproved --threads 1 --crate-name app --output app \
# Checks that a build refuses an export which is replaced after the build has opened it.
# Copyright 2026 Anthropic PBC
# On one thread, the build opens the source after the crates that are already built.
# publish FOLDER NUMBER
# SPDX-License-Identifier: Apache-2.0
#!/bin/bash
cd "$1"
core=$(realpath -s "$(dirname "$0")/../../library/core/core")
echo 'fn main() -> u8 { low::copied(&0u8) - low::linked() }' >&3
exec 3> app.rt
exec 3>&-
fi
grep -q "old/low.rtg changed while it was read" errors
if wait $!; then
mkdir -p "$1/old" "$1/new"
mkfifo app.rt
mv new/low.rtg old/low.rtg
publish new 2
publish old 1
publish() {
rattle=$(realpath -s "$RATTLE")
rm -f app.rt
set -euo pipefail
}
