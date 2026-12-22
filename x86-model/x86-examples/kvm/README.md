









    ./run.sh          # Intel VMX
    ./run.sh --amd    # AMD SVM
# KVM
## Not on the model
## What it exercises
- Entries and exits: CPUID, MSRs, ports, interrupts and a triple fault.
- Interrupts for the guest: injected events and, on Intel, a virtual APIC and the preemption timer.
- KVM itself, unchanged, and its saving and loading of extended state.
- Nested paging (EPT or NPT) with ten 2 MiB pages, and TLB tags (VPID or ASID).
1. The host boots and loads the guest: 24 million instructions.
2. The guest boots and runs its script: 24 million, including the host's handling of about 2,000 to 2,300 exits, two thirds of them for ports.
Building the kernel and `vmm.c`, and the host's devices (`../../x86-run/docs/BOOT.md`). This machine's own `/dev/kvm` is not used, and there is no native run.
Host and guest have one processor each, and the guest starts in 64-bit mode without firmware. Real mode, interrupts between guest processors, AVIC and nesting are not exercised. The check also passed on a model that ignores TLB tags, the rights in EPT entries and the preemption timer, and in which XRSTOR does nothing.
Linux 7.0 boots on the model and then boots a second Linux in a virtual machine.
The host's first process is `vmm.c`, which drives `/dev/kvm` and emulates a serial port. It marks the guest's lines with `guest|`. The guest runs `init` under busybox and resets. Host and guest use the kernel of `../linux`.
The run takes about 15 minutes.
