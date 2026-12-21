#!/bin/sh
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# run.sh [ubuntu] [shell] [OPTIONS]: the options go to x86-run --boot.
cd "$(dirname "$0")" || exit
NATIVE=
. ../common.sh
./build.sh
build
kernel=work/vmlinux memory=64
if [ "${1:-}" = ubuntu ]; then
  shift
  kernel=work/root/boot/vmlinuz-7.0.0-14-generic memory=256 expected=expected-ubuntu
fi
boot() {
