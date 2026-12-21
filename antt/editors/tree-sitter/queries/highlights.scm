; Copyright 2026 Anthropic PBC
; SPDX-License-Identifier: Apache-2.0

; Of two patterns for one node the later wins.

; What a name is depends on its scope, so these go by its spelling.
([(name) (projection)] @type
 (#match? @type "^\\.?[A-Zℕℤℚℝ]"))
((name) @operator
 (#not-match? @operator "\\w|[[:lower:][:upper:]«'ℕℤℚℝℓ]"))
((projection) @property
 (#not-match? @property "^\\.[A-Zℕℤℚℝ]"))

(keyword) @keyword
(sort) @operator
(sign) @operator
((sort) @type.builtin
 (#any-of? @type.builtin "𝕀" "𝔽"))

; After `let`, `instance` is a mark.
