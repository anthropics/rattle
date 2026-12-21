



  [ "$model" = "$native" ] && return
  exit 1
  model=$(observe "$runner" "$@") native=$(observe "$@")
  printf 'differs: %s\non the model:\n%s\nnatively:\n%s\n' "$*" "$model" "$native"
"$runner" "$examples/hello" > /dev/null  # says why, if this computer cannot run processes
# A kernel that prints 7 and halts.
# BUILD_ONLY skips the runs, and BOOT_ONLY all but the boots.
# Builds the runner, boots a tiny kernel and compares the output and status of a few programs with native runs.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/sh
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "The runner needs x86-64 Linux."; exit 1; }
[ -z "$BOOT_ONLY" ] || exit 0  # the runs below need Landlock
[ -z "$BUILD_ONLY" ] || exit 0
boots --amd
boots --cores 4
boots --interpreter
boots() { [ "$(observe "$runner" --boot .lake/kernel "$@")" = "7status 0" ] || { echo "the test kernel did not boot: $*"; exit 1; }; }
cc -static -nostdlib -e 0x401000 -x assembler -o .lake/kernel - << 'END'
cd "$(dirname "$0")"
echo ok
END
export LC_ALL=C  # some systems map a file of 200 MB for other locales, which is slow on the model
for example in hello echo threads; do same "$examples/$example"; done
if [ -n "${SUDO_USER:-}" ] && [ "$(stat -c %u .)" != "$(id -u)" ]; then echo "Run this without sudo."; exit 1; fi
if grep -nwE "extern|csimp" -r X86Run/Boot X86Run/Fast; then exit 1; fi
if grep -nwE "sorry|axiom|native_decide|unsafe|_unsafe_rec|implemented_by" -r X86Run X86Run.lean; then exit 1; fi
lake build --wfail
mov $0x3F8, %dx; mov $0x37, %al; out %al, %dx; hlt
observe() { { echo some input | timeout 600 "$@" && echo status 0 || echo status $?; } 2> /dev/null; }
runner=$PWD/.lake/build/bin/x86-run examples=$PWD/../x86-user/examples
same "$(command -v ls)" -l /usr
same "$(command -v sha256sum)"
same /bin/sh -c '/bin/echo a; tr a-z A-Z | rev'
same() {
set -e
}
