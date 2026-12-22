








      *) tar -xof "$file" -C "$root" ;;
      *.deb) ar p "$file" data.tar.zst | tar -xo --zstd -C "$root" ;;
      curl -fsSL --speed-time 60 -o "$file.$$" "$mirror/$path" && mv "$file.$$" "$file"
      echo "${path##*/}"
      echo "Could not download $mirror/$path. Set MIRROR to an Ubuntu mirror that has it."
      echo "That file was not the expected one, so it was deleted. Run again, or set MIRROR."
      exit 1
      exit 1
      rm "$file"
      rm -f "$file.$$"
    [ -e "$file" ] || {
    case $file in
    echo "$sum  $file" | sha256sum -c --quiet || {
    echo "This example needs Linux 6.7 or later, not $(uname -r). The linux and kvm examples do not."
    esac
    exit 1
    file=../downloads/${path##*/}
    }
    }
    } || {
  # Stops with the reason if this computer cannot run processes on the model.
  (cd "$top/x86-run" && flock . lake --version > /dev/null)  # stops early if Lean cannot be fetched
  (cd "$top/x86-run" && flock . lake -q build)
  [ -e "$runner" ] || echo "Building x86-run, which takes a few minutes."
  [ -n "${NATIVE:-}" ] || "$runner" "$top/x86-user/examples/hello" > /dev/null
  [ -n "${NATIVE:-}" ] || set -- "$runner" --count --box "$work/out" ${options:-} "$@"
  [ -z "$missing" ] || { echo "Install these first:$missing"; exit 1; }
  build
  cmp -s packages "$root/unpacked" && return
  compare < "$work/output"
  cp packages "$root/unpacked"
  diff "$expected" - || { echo "The output (>) isn't the expected one (<)."; return 1; }
  done < packages
  echo "Fetching packages."
  echo "The output is as expected${NATIVE:+, in a native run}."
  env -i ${environment:-} "$@"
  exec 9< .
  fi
  flock -n 9 || { echo "This example is already running. Look for run.sh or x86-run in ps."; exit 1; }
  for tool; do command -v "$tool" > /dev/null || missing="$missing $tool"; done
  if [ -z "${NATIVE:-}" ] && ! printf '6.7\n%s\n' "$(uname -r)" | sort -CV; then
  libraries=$root/usr/lib/x86_64-linux-gnu
  missing=
  mkdir "$work/out"
  mkdir -p "$root" ../downloads
  rm -rf "$root"
  rm -rf "$work/out"
  set -- "$libraries/ld-linux-x86-64.so.2" --inhibit-cache --library-path "$libraries" "$@"
  tee "$work/output"
  trap 'rm -f ../downloads/*.$$; exit 1' HUP INT TERM
  trap - HUP INT TERM
  unpack
  while read -r sum path; do
# Compares standard input with $expected.
# Copyright 2026 Anthropic PBC
# Downloads the files listed in `packages`, checks their hashes and unpacks them in work/root.
# Its environment is $environment, a list of NAME=VALUE words. $options go to x86-run.
# Kernel messages that report trouble.
# On the model, programs may write only in work/out, which starts empty.
# Runs a command and prints its exit status, which a pipe would lose.
# Runs a program with the unpacked libraries: on the model, or on this machine if NATIVE is 1.
# Shared by the examples. Each run.sh changes to its own folder and then reads this file.
# shellcheck disable=SC2034
# shellcheck shell=sh
# Shows standard input, then compares it.
# SPDX-License-Identifier: Apache-2.0
# Stops, and names them all, if any of these commands are missing.
[ "$(uname -sm)" = "Linux x86_64" ] || { echo "The examples need x86-64 Linux."; exit 1; }
[ "${NATIVE:-}" = 1 ] || NATIVE=
build() {
case $PWD in *[\ :]*) echo "The path of this folder must have no spaces or colons."; exit 1 ;; esac
cd -P .
compare() {
expect() {
here=$PWD top=$(cd ../.. && pwd)
if [ -n "${SUDO_USER:-}" ] && [ "$(stat -c %u .)" != "$(id -u)" ]; then echo "Run this without sudo."; exit 1; fi
mirror=${MIRROR:-https://archive.ubuntu.com/ubuntu}
need ar awk cc cmp curl diff flock lake sha256sum tar zstd
need() {
prepare() {
run() {
runner=$top/x86-run/.lake/build/bin/x86-run
set -eu
status() { "$@" && echo "exit status 0" || echo "exit status $?"; }
trouble='WARNING:|BUG[: ]|Oops|Call Trace|Kernel panic|unchecked MSR|segfault|traps:|INFO:'
unpack() {
work=$here/work root=$here/work/root expected=$here/expected
}
}
}
}
}
}
}
