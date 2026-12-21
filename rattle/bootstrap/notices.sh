#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# Copies the licenses and notices of everything in build/rattle and build/checked.tar.gz to build/notices,
# which has to go wherever those go. It needs a network, but no build.

set -euo pipefail
shopt -s inherit_errexit
export LC_ALL=C

cd "$(dirname "$0")/.."
rattle=$PWD out=$PWD/build/notices work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
rm -rf "$out"
mkdir -p build "$work"/{notices,fetch}
scratch=$work/fetch/Cargo.toml

# antt's folder chooses the toolchain, and has the lock file.
cd ../antt
musl=x86_64-unknown-linux-musl
toolchain=$(rustc --print sysroot)

fail() {
  echo "notices.sh: $1" >&2
  exit 1
}

# copy FROM TO FILE.. keeps each file's path below FROM.
copy() {
  mkdir -p "$work/notices/$2"
  env -C "$1" cp -r --parents "${@:3}" "$work/notices/$2"
}

# Makes a scratch package whose dependencies are the lines on the standard input.
depend_on() {
  rm -f "$work/fetch/Cargo.lock"
  { printf '[package]\nname = "fetch"\nedition = "2024"\n[lib]\npath = "none.rs"\n[workspace]\n[dependencies]\n' && cat; } > "$scratch"
}

# Prints the name and version of each outside crate that the image depends on.
locked_crates() {
  sed -En '1,/^\[dependencies\]/d; /^\[/q; s|"[^"]*antt/crates|"'"$PWD"'/crates|; p' "$rattle/bootstrap/image/Cargo.toml" | depend_on
  cargo fetch --quiet --locked
  install -m 644 Cargo.lock "$work/fetch"
  cargo tree --quiet --offline --manifest-path "$scratch" --target $musl --edges normal,no-proc-macro --no-dedupe --prefix none |
    sed -En 's/^(\S+) v(\S+)$/\1 \2/p' | grep .
}

