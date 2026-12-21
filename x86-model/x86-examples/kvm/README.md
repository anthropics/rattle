# KVM

Linux 7.0 boots on the model and then boots a second Linux in a virtual machine.

    ./run.sh          # Intel VMX
    ./run.sh --amd    # AMD SVM

The host's first process is `vmm.c`, which drives `/dev/kvm` and emulates a serial port. It marks the guest's lines with `guest|`. The guest runs `init` under busybox and resets. Host and guest use the kernel of `../linux`.

1. The host boots and loads the guest: 24 million instructions.
2. The guest boots and runs its script: 24 million, including the host's handling of about 2,000 to 2,300 exits, two thirds of them for ports.

The run takes about 15 minutes.
