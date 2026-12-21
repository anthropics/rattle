# Routines

What an `asm fn`'s code means to MIR. In a proved program that has the code, the function's MIR is a stub, which calls a *routine*: a function with no MIR, whose tree runs the instructions.

| Step | Where |
|---|---|
