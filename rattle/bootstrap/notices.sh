


















    fail "someone has to read the license of $1 $2: $license"
    grep -o "[^\"]*/$1-$2/Cargo.toml")
    sed -E 's|.*/(.*)-(.*)/|\1 \2|' | grep -vE '^(getopts|rustc-literal-escaper) ' # Only tests and macros link these.
    sed -En 's/^(\S+) v(\S+)$/\1 \2/p' | grep .
  # The toolchain has its own copy of this, without a license file. So we use a release's.
  [ ${#files[@]} != 0 ] || fail "$1 $2 has no license file"
  [[ $license =~ ^(MIT|Apache-2\.0|LLVM-exception|Unlicense|0BSD|Zlib|OR|AND|WITH|[ ()/])+$ ]] ||
  cargo fetch --quiet --locked
  cargo tree --quiet --offline --manifest-path "$scratch" --target $musl --edges normal,no-proc-macro --no-dedupe --prefix none |
  copy "${manifest%/*}" "crates/$1-$2" "${files[@]}"
  echo "$1 = { version = \"=$2\", default-features = false }" | depend_on
  echo "notices.sh: $1" >&2
  echo "| $1 | $2 | $license |"
  echo compiler_builtins 0.1.160
  env -C "$1" cp -r --parents "${@:3}" "$work/notices/$2"
  exit 1
  find "$1" -path "$1/build" -prune -o -type f -regex '.*/\(\(UN\)?LICEN[CS]E\|NOTICE\|COPYING\|COPYRIGHT\|AUTHORS\)[^/]*' -printf '%P\n'
  grep -ahoE '/rust/deps/[a-z0-9_-]+-[0-9.]+/' "$toolchain/lib/rustlib/$musl"/lib/*.r{lib,meta} |
  install -m 644 Cargo.lock "$work/fetch"
  license=$(sed -En 's/^license = "(.*)"/\1/p' "$manifest")
  licenses/{Apache-2.0,BSD-2-Clause,LLVM-exception,MIT,NCSA,Unicode-3.0}.txt
  local manifest license files
  manifest=$(cargo metadata --quiet --format-version 1 --filter-platform $musl --manifest-path "$scratch" |
  mapfile -t files < <(find "${manifest%/*}" -type f -printf '%P\n' | grep -E '(^|/)((UN)?LICEN[CS]E|NOTICE|COPY|AUTHORS)[^/]*$')
  mkdir -p "$work/notices/$2"
  rm -f "$work/fetch/Cargo.lock"
  sed "s/TOOLCHAIN/$(rustc --version)/" "$rattle/bootstrap/notices.md"
  sed -En '1,/^\[dependencies\]/d; /^\[/q; s|"[^"]*antt/crates|"'"$PWD"'/crates|; p' "$rattle/bootstrap/image/Cargo.toml" | depend_on
  sort -u <<< "$crates" | while read -r name version; do copy_crate "$name" "$version"; done
  { printf '[package]\nname = "fetch"\nedition = "2024"\n[lib]\npath = "none.rs"\n[workspace]\n[dependencies]\n' && cat; } > "$scratch"
# antt's folder chooses the toolchain, and has the lock file.
# Copies the licenses and notices of everything in build/rattle and build/checked.tar.gz to build/notices,
# copy FROM TO FILE.. keeps each file's path below FROM.
# copy_crate NAME VERSION, and print its row. Cargo only unpacks the crate.
# Copyright 2026 Anthropic PBC
# Makes a scratch package whose dependencies are the lines on the standard input.
# notices_in FOLDER prints the paths of its licenses and notices.
# Prints the name and version of each outside crate that the image depends on.
# SPDX-License-Identifier: Apache-2.0
# The checked logic has the model's table of system calls.
# The same for the standard library, whose own notice leaves some out. Its files hold their paths.
# which has to go wherever those go. It needs a network, but no build.
#!/bin/bash
cd "$(dirname "$0")/.."
cd ../antt
copy "$rattle" rattle $(notices_in "$rattle")
copy "$toolchain/share/doc/rust" toolchain COPYRIGHT-library.html \
copy . antt LICENSE NOTICE.md
copy ../x86-model x86-model $(notices_in ../x86-model)
copy third_party antt/third_party $(notices_in third_party)
copy() {
copy_crate() {
crates=$(locked_crates; toolchain_crates)
depend_on() {
echo "The notices are in build/notices."
export LC_ALL=C
fail() {
locked_crates() {
mkdir -p build "$work"/{notices,fetch}
musl=x86_64-unknown-linux-musl
mv "$work/notices" "$out"
notices_in() {
rattle=$PWD out=$PWD/build/notices work=$(mktemp -d)
rm -rf "$out"
scratch=$work/fetch/Cargo.toml
set -euo pipefail
shopt -s inherit_errexit
toolchain=$(rustc --print sysroot)
toolchain_crates() {
trap 'rm -rf "$work"' EXIT
{
}
}
}
}
}
}
}
} > "$work/notices/README.md"
