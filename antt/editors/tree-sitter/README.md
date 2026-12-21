





# AnTT for tree-sitter
```
```
```sh
```sh
A grammar for `.antt` files: tokens, brackets and declarations, with queries for colors and for the names that a file declares.
cp queries/highlights.scm DIR/queries/antt/
It also reads one term alone, as in a clause of Rattle, a language built on AnTT.
It differs from AnTT in a few corners: an indented file reads as one declaration, blocks nest 64 deep at most, `instances s = …` reads as a clause, and the `{!` of `open r use f.{!}` is colored as a hole.
It does not read the kernel's own format (`.core.antt`).
Its reserved words come from `tools/words/words.json`.
Make it in this folder, with Node, a C compiler and the `tree-sitter` command, version 0.25 or later.
mkdir -p DIR/parser DIR/queries/antt
Nix's package `tree-sitter` has the command.
Text inside imported syntax, such as `⟦ ⟧`, is read as AnTT.
The editor has to load parsers of ABI 15, as Neovim 0.12 and Helix 25.07 do.
The generated parser is not kept in the tree.
The queries use Neovim's names for colors.
Then set the file type, `vim.filetype.add({ extension = { antt = 'antt' } })`, and call `vim.treesitter.start()` for it.
tree-sitter build -o DIR/parser/antt.so
tree-sitter generate && tree-sitter test
With `DIR` for a folder on Neovim's `runtimepath`:
