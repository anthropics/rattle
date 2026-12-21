
  "$runner" --boot $kernel --memory $memory --initrd work/initrd --cores 4 --append retain_initrd "$@"
  boot "$@"
  echo "Booting. The prompt takes minutes. Ctrl-] stops the machine."
  exit
  kernel=work/root/boot/vmlinuz-7.0.0-14-generic memory=256 expected=expected-ubuntu
  shift
  shift
  work/console | compare
# Boot messages that report no trouble are left out, and times and counts are masked, because they
# Copyright 2026 Anthropic PBC
# depend on the compiler that built the kernel.
# run.sh [ubuntu] [shell] [OPTIONS]: the options go to x86-run --boot.
# SPDX-License-Identifier: Apache-2.0
#!/bin/sh
. ../common.sh
./build.sh
boot() {
build
cd "$(dirname "$0")" || exit
echo "Booting."
fi
fi
if [ "${1:-}" = shell ]; then
if [ "${1:-}" = ubuntu ]; then
kernel=work/vmlinux memory=64
NATIVE=
sed -E "1,/^BusyBox/{/$trouble/!d}; s/^\[.{12}\] //; /^ *(4|[A-Z]{3}):/s/ +[1-9][0-9]* / N /g" \
status boot "$@" < session | sed -uE 's/\r|\x1B\[6n//g' | tee work/console
}
