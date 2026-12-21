






  (#not-match? @function "^[A-Zℕℤℚℝ]"))
  name: (name) @function
 (#any-of? @type.builtin "𝕀" "𝔽"))
 (#eq? @keyword "instance"))
 (#eq? @keyword.let "let")
 (#match? @type "^\\.?[A-Zℕℤℚℝ]"))
 (#not-match? @operator "\\w|[[:lower:][:upper:]«'ℕℤℚℝℓ]"))
 (#not-match? @property "^\\.[A-Zℕℤℚℝ]"))
((keyword) @keyword.let . (name) @keyword . (name)
((name) @operator
((projection) @property
((sort) @type.builtin
([(name) (projection)] @type
(data_declaration name: (name) @type)
(keyword) @keyword
(mod_declaration name: (name) @module)
(module_declaration name: (name) @module)
(record_declaration name: (name) @type)
(ruleset_declaration name: (name) @function)
(sign) @operator
(signature
(sort) @operator
(text) @string
; After `let`, `instance` is a mark.
; Copyright 2026 Anthropic PBC
; Of two patterns for one node the later wins.
; SPDX-License-Identifier: Apache-2.0
; What a name is depends on its scope, so these go by its spelling.
["(" ")" "{" "}" "[" "]" "⦃" "⦄"] @punctuation.bracket
["." "," ";"] @punctuation.delimiter
[(comment) (block_comment)] @comment
[(hole) "{!" "!}"] @punctuation.special
[(numeral) (byte)] @number
