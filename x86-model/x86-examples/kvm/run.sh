#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# Options go to x86-run: ./run.sh --amd uses SVM in place of VMX.
cd "$(dirname "$0")" || exit
NATIVE=
. ../common.sh
../linux/build.sh
build
linux=$top/x86-examples/linux/work
mkdir -p work
cc -O2 -s -static -nostdlib -nostdinc -I"$linux/root/linux-7.0/tools/include/nolibc" \
  -I"$linux/kernel/usr/include" -include nolibc.h -o work/vmm vmm.c
pack() { "$linux/kernel/usr/gen_init_cpio" -t 0 - > "$1"; }
pack work/guest << END
dir /bin 755 0 0
dir /proc 755 0 0
