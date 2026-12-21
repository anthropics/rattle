# Booting a kernel

`x86-run --boot KERNEL` runs the whole machine of `../../x86`, from reset. The kernel is a 64-bit Linux `vmlinux` or `bzImage`. `../../x86-examples/linux` builds Linux 7.0, the version tested. Linux 6.12 and 7.2 also boot with its configuration. 5.10 does not, since it reads the APIC through memory. 6.6 stops when it disables caches; `nopat` avoids that. `--append earlycon=uart8250,io,0x3f8` shows early failures.

The console is standard input and output. `--steps` or, on a terminal, Ctrl-] ends the run with status 0; after a kill, `stty sane` restores the terminal. `--steps` counts instructions, so it does not end a run that waits in HLT for a timer interrupt which CR8 holds back. From a file or pipe, a line is typed whenever the machine waits for an interrupt from the serial port and has been quiet for a second of its time, and such a run repeats exactly. The run also ends:

- with status 0 when all processors halt and no device or unmasked timer is left to wake one, as after `poweroff`;
- with status 1 at a triple fault on any processor, as after `reboot` or a panic (not in a VMX guest while others run);
- with status 125 when a processor is stuck, or the arguments or files are wrong.

## The board

| Part | File | What it is |
|---|---|---|
| Processors | `X86Run/Boot/Board`, `X86Run/Boot/Vmcs` | A subset of Sapphire Rapids with VMX or of Zen 4 with SVM: the features and the few platform MSRs listed there. Among those left out are memory-type ranges, machine checks, counters, power and speculation controls, threads, five-level paging, AMX, fast strings, MWAIT, INVLPGB and AVIC |
| Firmware and loader | `X86Run/Boot/Image` | 23 instructions at the reset address; the kernel, its parameters, page tables, descriptors and a table of processors are in memory at reset |
| Devices | `X86Run/Boot/Devices` | An 8259 interrupt controller, an 8254 timer and a 16550 serial port |
| Schedule | `X86Run/Boot/Turn` | Processors take turns of up to 200 instructions, and stores leave their buffer by the end of a turn |

The model has no device memory, so the board has no I/O APIC, and the firmware turns on x2APIC mode, whose registers are MSRs. It leaves RSP at 0. The kernel gets the options `console=ttyS0 noapic reboot=t panic=-1`, and with `--amd` one that skips a read of the chipset, which would be stuck.
