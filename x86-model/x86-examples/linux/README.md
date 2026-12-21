# Linux boots

    ./run.sh          # boots, types the commands in ./session and checks the output
    ./run.sh shell    # boots to an interactive shell; poweroff -f or Ctrl-] ends it
    ./run.sh ubuntu   # the same session on Ubuntu's own kernel

Linux 7.0 boots on four processors of the model, from the reset address through real mode, paging, starting the other processors, timers and interrupts to a BusyBox shell. The session prints the processors and interrupt counts and runs four pipelines side by side. The check also passed on a model that let the kernel write to read-only pages.

