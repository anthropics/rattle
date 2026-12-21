# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# shellcheck shell=sh
# Shared by the examples. Each run.sh changes to its own folder and then reads this file.
set -eu
cd -P .
case $PWD in *[\ :]*) echo "The path of this folder must have no spaces or colons."; exit 1 ;; esac
[ "${NATIVE:-}" = 1 ] || NATIVE=
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "The examples need x86-64 Linux."; exit 1; }
if [ -n "${SUDO_USER:-}" ] && [ "$(stat -c %u .)" != "$(id -u)" ]; then echo "Run this without sudo."; exit 1; fi
here=$PWD top=$(cd ../.. && pwd)
work=$here/work root=$here/work/root expected=$here/expected
runner=$top/x86-run/.lake/build/bin/x86-run
mirror=${MIRROR:-https://archive.ubuntu.com/ubuntu}

# Stops, and names them all, if any of these commands are missing.
need() {
  missing=
  for tool; do command -v "$tool" > /dev/null || missing="$missing $tool"; done
  [ -z "$missing" ] || { echo "Install these first:$missing"; exit 1; }
}
need ar awk cc cmp curl diff flock lake sha256sum tar zstd

# Downloads the files listed in `packages`, checks their hashes and unpacks them in work/root.
unpack() {
  cmp -s packages "$root/unpacked" && return
  (cd "$top/x86-run" && flock . lake --version > /dev/null)  # stops early if Lean cannot be fetched
  echo "Fetching packages."
  rm -rf "$root"
  mkdir -p "$root" ../downloads
  trap 'rm -f ../downloads/*.$$; exit 1' HUP INT TERM
  while read -r sum path; do
    file=../downloads/${path##*/}
    [ -e "$file" ] || {
      echo "${path##*/}"
      curl -fsSL --speed-time 60 -o "$file.$$" "$mirror/$path" && mv "$file.$$" "$file"
    } || {
      rm -f "$file.$$"
      echo "Could not download $mirror/$path. Set MIRROR to an Ubuntu mirror that has it."
      exit 1
    }
    echo "$sum  $file" | sha256sum -c --quiet || {
      rm "$file"
      echo "That file was not the expected one, so it was deleted. Run again, or set MIRROR."
      exit 1
    }
    case $file in
      *.deb) ar p "$file" data.tar.zst | tar -xo --zstd -C "$root" ;;
      *) tar -xof "$file" -C "$root" ;;
    esac
  done < packages
  trap - HUP INT TERM
