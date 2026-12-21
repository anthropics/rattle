// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
// The host's first process. It boots /vmlinux in a KVM virtual machine with one processor and a
// serial port, copies what the guest prints, and halts the host when the guest resets.
#include <asm/bootparam.h>
#include <asm/ioctls.h>
#include <linux/kvm.h>
#include <linux/serial_reg.h>

enum { MB = 1 << 20, MEMORY = 20 * MB, PARAMS = 0x7000, COMMAND = 0x8000, TABLES = 0x9000 };
enum { INITRD = MEMORY - 4 * MB, SERIAL = 0x3F8, SERIAL_IRQ = 4 };

static char memory[MEMORY] __attribute__((aligned(2 * MB)));
static int vm;

static long check(long result, const char *what) {
  if (result < 0) perror(what), exit(1);
  return result;
}
#define KVM(fd, request, argument) check(ioctl(fd, request, argument), #request)

static long load(int fd, long offset, void *to, long size) {
  lseek(fd, offset, SEEK_SET);
  return check(read(fd, to, size), "read");
}

static long load_kernel(void) {
  int fd = check(open("/vmlinux", O_RDONLY), "/vmlinux");
  Elf64_Ehdr file;
  Elf64_Phdr part;
  load(fd, 0, &file, sizeof file);
  for (int i = 0; i < file.e_phnum; i++) {
    load(fd, file.e_phoff + i * sizeof part, &part, sizeof part);
    if (part.p_type == PT_LOAD) load(fd, part.p_offset, memory + part.p_paddr, part.p_filesz);
  }
  return file.e_entry;
}

// What a boot loader tells Linux, and a page table that maps the first gigabyte to itself.
static void describe(void) {
  struct boot_params *p = (void *)(memory + PARAMS);
  p->hdr.version = 0x20F;
  p->hdr.type_of_loader = 0xFF;
  p->hdr.cmd_line_ptr = COMMAND;
  p->hdr.ramdisk_image = INITRD;
  p->hdr.ramdisk_size = load(open("/initrd", O_RDONLY), 0, memory + INITRD, MEMORY - INITRD);
  p->e820_table[0] = (struct boot_e820_entry){0, 0x9F000, 1};
  p->e820_table[1] = (struct boot_e820_entry){MB, MEMORY - MB, 1};
  p->e820_entries = 2;
  strcpy(memory + COMMAND, "console=ttyS0 loglevel=6 nosmp retain_initrd reboot=t panic=-1");
  memcpy(memory, "_MP_\0\0\0\0\1\4\x9B\5", 12);  // MultiProcessor Specification, default 5
  *(long *)(memory + TABLES) = TABLES + 0x1003;
  *(long *)(memory + TABLES + 0x1000) = 0x83;
}

static int processor(int kvm, long entry) {
  int cpu = KVM(vm, KVM_CREATE_VCPU, 0);
  struct { struct kvm_cpuid2 head; struct kvm_cpuid_entry2 rows[99]; } cpuid = {{99}};
  KVM(kvm, KVM_GET_SUPPORTED_CPUID, &cpuid);
  KVM(cpu, KVM_SET_CPUID2, &cpuid);
