# Recursion to a loop

A function's last calls of itself become jumps to the top of one loop around its body.
If it adds, multiplies or takes `^` of an earlier value with the call's result, a variable gathers those values instead.

## Big ideas

- **It is a pass on MIR,** so it holds on every target and for shared generic code.
- **The loop's silent step stands for the call's.** So an endless recursion becomes an endless loop, which MIR allows, since running out of stack is never forced.
- **It adds nothing.** It has no new variable and names no new table, and can follow any other pass.

## What to read

`theory/src/Recurred.antt` states the theorem about programs, and `executable/specs/Recurred.antt` takes it to `IsBuiltFrom`.
