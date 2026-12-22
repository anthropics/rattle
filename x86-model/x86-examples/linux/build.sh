  cp kernel.config "$root/built"
  echo "Building Linux."
  kernel KCONFIG_ALLCONFIG="$here/kernel.config" allnoconfig
  kernel vmlinux headers LDFLAGS_vmlinux='-z max-page-size=4096'
  strip -o "$work/vmlinux" "$work/kernel/vmlinux"
"$work/kernel/usr/gen_init_cpio" -t 0 - > "$work/initrd.new" << END
# Builds work/vmlinux, and work/initrd with busybox and ./init.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/bin/sh
. ../common.sh
cd "$(dirname "$0")" || exit
dir /bin 755 0 0
dir /dev 755 0 0
dir /proc 755 0 0
echo '#include <gelf.h>' | gcc -E - > /dev/null 2>&1 || { echo "Install the headers of libelf first."; exit 1; }
END
exec 9< .
export KBUILD_BUILD_TIMESTAMP='Thu Jan  1 00:00:00 UTC 2026'
export KBUILD_BUILD_USER=user KBUILD_BUILD_HOST=x86 KBUILD_BUILD_VERSION=1
fi
file /bin/busybox $root/usr/bin/busybox 755 0 0
file /init $here/init 755 0 0
flock 9  # ../kvm may build at the same time
if ! cmp -s kernel.config "$root/built" || [ ! -e "$work/vmlinux" ] || [ ! -e "$work/kernel" ]; then
kernel() { make -sC "$root/linux-7.0" O="$work/kernel" -j"$(nproc)" "$@"; }
mv "$work/initrd.new" "$work/initrd"
need bc bison flex gcc make strip
nod /dev/console 600 0 0 c 5 1
slink /bin/sh busybox 777 0 0
unpack
