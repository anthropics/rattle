# Syntax

This crate parses Rattle source, and is proved to agree with the grammar in `specs/Grammar.antt`.

## Big ideas

1. **The grammar is a function from its input to abstract syntax.** It never backtracks, so an input has at most one tree. It describes only valid input, so error recovery can change without touching it.
2. **Bodies parse separately.** `parse_file` reads the items and skips each function's body. A pass that needs a body calls `parse_body` on its text. An item in a body is skipped in turn. A file is valid only if all its bodies parse, and all their items.
3. **The tree is one packed array, behind typed views.** Each view's contract says which abstract syntax it stands for.
4. **AnTT text ends where AnTT would end it.** Braces in its comments and strings don't count. But a body is first skipped by Rattle's rules, so an AnTT comment there can't have an unmatched brace, double quote or `/*`. In an item in a body, that goes for any bracket.
5. **Nothing recurses.** A rule that nests leaves tasks on a stack in the heap, and one loop runs them. So code can nest to any depth.
6. **Macros work on tokens.** A macro's rules and arguments are skipped, and `compiler/syntax/expand` reads them as tokens. It hands back a `TokenBuf`: its tokens, between stretches of the source. The grammar takes each token by its kind, scans only the source, and never sees a mark. A `.rs` file is read as one too if it has an invisible character, or an `ensures`, a `ghost` or a `requires`, which become tokens of the kind `Identifier`.

## Reading order

