# AnTT for tree-sitter

A grammar for `.antt` files: tokens, brackets and declarations, with queries for colors and for the names that a file declares.
It also reads one term alone, as in a clause of Rattle, a language built on AnTT.
It does not read the kernel's own format (`.core.antt`).
Text inside imported syntax, such as `⟦ ⟧`, is read as AnTT.
Its reserved words come from `tools/words/words.json`.
It differs from AnTT in a few corners: an indented file reads as one declaration, blocks nest 64 deep at most, `instances s = …` reads as a clause, and the `{!` of `open r use f.{!}` is colored as a hole.

The generated parser is not kept in the tree.
Make it in this folder, with Node, a C compiler and the `tree-sitter` command, version 0.25 or later.
Nix's package `tree-sitter` has the command.

```sh
