  'loglevel=6 retain_initrd thp_anon=2M:always kvm_intel.nested=0 kvm_amd.nested=0' "$@" < /dev/null |
  -I"$linux/kernel/usr/include" -include nolibc.h -o work/vmm vmm.c
  tee work/console
# Copyright 2026 Anthropic PBC
# Kernel messages are left out, because they have times and name the compiler. Messages that
# Options go to x86-run: ./run.sh --amd uses SVM in place of VMX.
# report trouble stay, so that the run fails. Reboot messages stay too, without their times.
# SPDX-License-Identifier: Apache-2.0
# The options skip work that this run doesn't need, and give the guest's memory large pages.
#!/bin/sh
. ../common.sh
../linux/build.sh
build
cc -O2 -s -static -nostdlib -nostdinc -I"$linux/root/linux-7.0/tools/include/nolibc" \
cd "$(dirname "$0")" || exit
dir /bin 755 0 0
dir /proc 755 0 0
echo "Booting."
END
END
file /bin/busybox $linux/root/usr/bin/busybox 755 0 0
file /init init 755 0 0
file /init work/vmm 755 0 0
file /initrd work/guest 644 0 0
file /vmlinux $linux/vmlinux 644 0 0
linux=$top/x86-examples/linux/work
mkdir -p work
NATIVE=
nod /dev/kvm 600 0 0 c 10 232
pack work/guest << END
pack work/host << END
pack() { "$linux/kernel/usr/gen_init_cpio" -t 0 - > "$1"; }
sed -E "s/\r//; s/\[.{12}\] (reboot:)/\1/; /$trouble/!{/\[ /d}" work/console | compare
status "$runner" --boot "$linux/vmlinux" --initrd work/host --append \
