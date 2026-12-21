









# Format
## Big ideas
## Known limits
## What it leaves, and how it breaks lines
- A comment keeps its carriage return, so a file with those gets mixed line endings.
- An enum's variants break one by one, and a long attribute breaks.
- It adds no blank line between members or constants that end in `;`, and packs an array of numbers or characters of any width.
- It doesn't lay out AnTT text, a macro's arguments or an item inside a body with the space after it.
- It doesn't sort or merge imports, or trim a comment's end, since the spec forbids that.
- It refuses a file that starts with a byte order mark or a `#!` line.
- Only the parser knows where AnTT text is, so the spec splits that into tokens as if it were Rattle. A `//` or a lone `"` in an AnTT comment can then get a file refused, and many lone quotes take quadratic time. After a lone quote, the spec may not protect the spaces and commas in a later comment.
1. **It uses the compiler's parser.** That tree has no comments, parentheses or bodies, but every node has a span. `src/tree.rt` gets the rest back by lexing between the spans.
2. **The output is checked, and the check is proved.** Any text that `format` returns has the input's tokens and comments in order, apart from commas, and the same abstract syntax. That includes every byte of AnTT text, and of a macro's rules and arguments. `specs/Formatting.antt` says so.
3. **The layout rules have no spec,** so changing one needs no new proof but its safety.
```
```sh
A derive macro also sees commas and spaces that the abstract syntax lacks. So an item that has one is left as it is written, and **that is tested but not proved.** So is an item with `#[rattlefmt::skip]`.
bazel run //tools/format/cli:rattle_format -- FILE..
It is also only tested that `format` ends without a refusal, and that formatting twice changes nothing. It aborts only if it runs out of memory, and its stack doesn't grow with the input.
This crate lays out Rattle source. To format files in place, give their full paths:
