# Format

This crate lays out Rattle source. To format files in place, give their full paths:

```sh
bazel run //tools/format/cli:rattle_format -- FILE..
```

## Big ideas

1. **It uses the compiler's parser.** That tree has no comments, parentheses or bodies, but every node has a span. `src/tree.rt` gets the rest back by lexing between the spans.
2. **The output is checked, and the check is proved.** Any text that `format` returns has the input's tokens and comments in order, apart from commas, and the same abstract syntax. That includes every byte of AnTT text, and of a macro's rules and arguments. `specs/Formatting.antt` says so.
3. **The layout rules have no spec,** so changing one needs no new proof but its safety.

A derive macro also sees commas and spaces that the abstract syntax lacks. So an item that has one is left as it is written, and **that is tested but not proved.** So is an item with `#[rattlefmt::skip]`.
