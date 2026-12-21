# Stack depth

This checks that a program's stack is bounded, whatever its input. It reads the program's MIR and its baseline objects, and runs nothing. So its sizes hold only for a proved program with `baseline = True`. A dev build's frames, and O3's, may be larger, and an unproved baseline build has the library's code at O3. It refuses those programs, unless `as_baseline = True` says that a baseline build's sizes will do.

```python
load("//tools/stack-depth:defs.bzl", "stack_test")

rattle_binary(name = "app", baseline = True)

stack_test(name = "stack_test", program = ":app", recursion = "recursion.txt", stack_size = 8 << 20)
