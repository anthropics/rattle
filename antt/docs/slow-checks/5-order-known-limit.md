# A known limit: cost depends on the order of declarations

*For an author: entry [5](5-order.md).
[Index](../slow-checks.md).*

**The limit.**
Where conversion meets two different definitions that both unfold, neither built on the other, it has to open one first, and one choice can cost a thousand times the other (entry 5's toys).
The choice goes by the import graph and, in one module, by the order of the text.
It does not go by the run: a file alone and its directory, either order of two `use` lines, a check over the cache and one with `--no-cache` take the same steps. (At the edge of the stack, or at a chain of 4,095 imports, one road can stop where another passes.)

**What can still move a cost, or a verdict at a limit:**
