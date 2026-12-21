








          : reg == UART_IIR ? UART_IIR_FIFO_ENABLED | (ready ? UART_IIR_THRI : UART_IIR_NO_INT)
          : regs[reg];
    *data = reg == UART_LSR ? UART_LSR_TEMT | UART_LSR_THRE
    else if (!out) memset(data, 0xFF, run->io.size);
    else if (run->exit_reason != KVM_EXIT_IO) break;
    else if (run->io.port / 8 == SERIAL / 8) serial(run->io.port % 8, data, out);
    if (*data == '\n' || used == sizeof line) write(1, line, used), used = 7;
    if (irq.level != ready) KVM(vm, KVM_IRQ_LINE, &irq);
    if (part.p_type == PT_LOAD) load(fd, part.p_offset, memory + part.p_paddr, part.p_filesz);
    if (run->exit_reason == KVM_EXIT_MMIO) memset(run->mmio.data, 0xFF, 8);
    int out = run->io.direction == KVM_EXIT_IO_OUT;
    line[used++] = *data;
    load(fd, file.e_phoff + i * sizeof part, &part, sizeof part);
    regs[reg] = *data;
    struct kvm_irq_level irq = {{SERIAL_IRQ}, regs[UART_IER] & UART_IER_THRI};
    unsigned char *data = (void *)run + run->io.data_offset;
  *(long *)(memory + TABLES + 0x1000) = 0x83;
  *(long *)(memory + TABLES) = TABLES + 0x1003;
  // Other devices are absent and read as ones.
  describe();
  Elf64_Ehdr file;
  Elf64_Phdr part;
  else printf("host| KVM stopped with exit reason %d\n", run->exit_reason);
  for (int i = 0; i < file.e_phnum; i++) {
  if (!out) {
  if (getpid() == 1) reboot(LINUX_REBOOT_CMD_HALT);
  if (reg < 2 && regs[UART_LCR] & UART_LCR_DLAB) return;
  if (result < 0) perror(what), exit(1);
  if (run->exit_reason == KVM_EXIT_SHUTDOWN) puts("host| the guest has reset");
  int cpu = KVM(vm, KVM_CREATE_VCPU, 0);
  int cpu = processor(kvm, entry), size = KVM(kvm, KVM_GET_VCPU_MMAP_SIZE, 0);
  int fd = check(open("/vmlinux", O_RDONLY), "/vmlinux");
  int kvm = check(open("/dev/kvm", O_RDWR), "/dev/kvm");
  int ready = regs[UART_IER] & UART_IER_THRI;
  ioctl(1, TCSBRK, 1);  // wait for the output
  KVM(cpu, KVM_GET_SREGS, &s);
  KVM(cpu, KVM_SET_CPUID2, &cpuid);
  KVM(cpu, KVM_SET_REGS, &((struct kvm_regs){.rip = entry, .rsi = PARAMS, .rflags = 2}));
  KVM(cpu, KVM_SET_SREGS, &s);
  KVM(kvm, KVM_GET_SUPPORTED_CPUID, &cpuid);
  KVM(vm, KVM_CREATE_IRQCHIP, 0);
  KVM(vm, KVM_SET_USER_MEMORY_REGION, &ram);
  load(fd, 0, &file, sizeof file);
  long entry = load_kernel();
  lseek(fd, offset, SEEK_SET);
  memcpy(memory, "_MP_\0\0\0\0\1\4\x9B\5", 12);  // MultiProcessor Specification, default 5
  p->e820_entries = 2;
  p->e820_table[0] = (struct boot_e820_entry){0, 0x9F000, 1};
  p->e820_table[1] = (struct boot_e820_entry){MB, MEMORY - MB, 1};
  p->hdr.cmd_line_ptr = COMMAND;
  p->hdr.ramdisk_image = INITRD;
  p->hdr.ramdisk_size = load(open("/initrd", O_RDONLY), 0, memory + INITRD, MEMORY - INITRD);
  p->hdr.type_of_loader = 0xFF;
  p->hdr.version = 0x20F;
  printf("host| %s %s starts a virtual machine\n", host.sysname, host.release);
  return check(read(fd, to, size), "read");
  return cpu;
  return file.e_entry;
  return result;
  s.apic_base |= 0x400;  // x2APIC mode
  s.cr0 = 0x80000011, s.cr3 = TABLES, s.cr4 = 0x20, s.efer = 0x500;  // 64-bit mode
  s.cs = (struct kvm_segment){.selector = 16, .type = 11, .present = 1, .s = 1, .l = 1};
  s.ss = s.ds = s.es = (struct kvm_segment){.selector = 24, .type = 3, .present = 1, .s = 1};
  static char line[256] = "guest| ";
  static int used = 7;
  static unsigned char regs[8];
  strcpy(memory + COMMAND, "console=ttyS0 loglevel=6 nosmp retain_initrd reboot=t panic=-1");
  struct boot_params *p = (void *)(memory + PARAMS);
  struct kvm_run *run = mmap(0, size, PROT_READ | PROT_WRITE, MAP_SHARED, cpu, 0);
  struct kvm_sregs s;
  struct kvm_userspace_memory_region ram = {.memory_size = MEMORY, .userspace_addr = (long)memory};
  struct utsname host;
  struct { struct kvm_cpuid2 head; struct kvm_cpuid_entry2 rows[99]; } cpuid = {{99}};
  uname(&host);
  vm = KVM(kvm, KVM_CREATE_VM, 0);
  while (KVM(cpu, KVM_RUN, 0), run->exit_reason != KVM_EXIT_SHUTDOWN) {
  }
  }
  }
  } else if (*data != '\r') {
  } else if (reg != UART_TX) {
#define KVM(fd, request, argument) check(ioctl(fd, request, argument), #request)
#include <asm/bootparam.h>
#include <asm/ioctls.h>
#include <linux/kvm.h>
#include <linux/serial_reg.h>
// A 16550 that sends at once, so it interrupts whenever the guest lets it.
// Copyright 2026 Anthropic PBC
// serial port, copies what the guest prints, and halts the host when the guest resets.
// SPDX-License-Identifier: Apache-2.0
// The host's first process. It boots /vmlinux in a KVM virtual machine with one processor and a
// What a boot loader tells Linux, and a page table that maps the first gigabyte to itself.
enum { INITRD = MEMORY - 4 * MB, SERIAL = 0x3F8, SERIAL_IRQ = 4 };
enum { MB = 1 << 20, MEMORY = 20 * MB, PARAMS = 0x7000, COMMAND = 0x8000, TABLES = 0x9000 };
int main(void) {
static char memory[MEMORY] __attribute__((aligned(2 * MB)));
static int processor(int kvm, long entry) {
static int vm;
static long check(long result, const char *what) {
static long load(int fd, long offset, void *to, long size) {
static long load_kernel(void) {
static void describe(void) {
static void serial(int reg, unsigned char *data, int out) {
}
}
}
}
}
}
}
