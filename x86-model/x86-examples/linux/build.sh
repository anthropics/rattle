#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Builds work/vmlinux, and work/initrd with busybox and ./init.
cd "$(dirname "$0")" || exit
. ../common.sh
need bc bison flex gcc make strip
echo '#include <gelf.h>' | gcc -E - > /dev/null 2>&1 || { echo "Install the headers of libelf first."; exit 1; }
exec 9< .
flock 9  # ../kvm may build at the same time
unpack
export KBUILD_BUILD_USER=user KBUILD_BUILD_HOST=x86 KBUILD_BUILD_VERSION=1
export KBUILD_BUILD_TIMESTAMP='Thu Jan  1 00:00:00 UTC 2026'
kernel() { make -sC "$root/linux-7.0" O="$work/kernel" -j"$(nproc)" "$@"; }
if ! cmp -s kernel.config "$root/built" || [ ! -e "$work/vmlinux" ] || [ ! -e "$work/kernel" ]; then
  echo "Building Linux."
