// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// antt's grammar for tree-sitter: tokens, brackets and declarations. A term is a flat run of items, since
// operators are grouped only by what is in scope. It reads a file, or one term that another language holds.

/// <reference types="tree-sitter-cli/dsl" />
// @ts-check

const words = require("../../tools/words/words.json");

const inClass = (chars) => chars.replace(/[\\\[\]^-]/g, "\\$&");
const NAME_CHAR = `[^\\s${inClass(words.delimiters)}]`;
const NAME_START = `[^\\s?${inClass(words.delimiters)}]`;
const ESCAPE = `«${NAME_CHAR}+»`;
// Only `◌` continues a name after an escape.
const SEGMENT = `(${NAME_CHAR}|${ESCAPE}◌)*(${NAME_CHAR}|${ESCAPE}◌?)`;
const digits = (d) => `[${d}]+(_[${d}]+)*`;

const MARKS = words.marks.filter((it) => words.keywords.includes(it));
const FIXITIES = ["infix", "infixl", "infixr"];
// The words that begin a declaration and no term.
const HEADS = [
  "data",
  "module",
  "mutual",
  "use",
  "mod",
  "open",
  "unfolding",
  "ruleset",
  ...FIXITIES,
  ...MARKS,
];
const IN_TERMS = words.keywords.filter(
  (it) => it !== "where" && !HEADS.includes(it),
);

module.exports = grammar({
  name: "antt",

  extras: ($) => [/\s/, $.comment, $.block_comment],

  // The order is that of `enum Token` in src/scanner.c.
  externals: ($) => [
    $._block_open,
    $._separator,
    $._block_close,
    $._instance,
    $._pattern,
    $._from,
    $.block_comment,
    $._error_sentinel,
  ],

  word: ($) => $.name,

  reserved: {
    // (`..` is made of delimiters, so no name is spelled like it)
    global: (_) => [
      ...words.keywords,
      ...words.sorts,
      ...words.signs.filter((it) => it !== ".."),
    ],
  },

  conflicts: ($) => [
    [$.signature, $._item],
    [$.record_declaration, $._item],
  ],

  rules: {
    source_file: ($) => optional($._declarations),

    _declarations: ($) =>
      seq($._declaration, repeat(seq($._separator, $._declaration))),

    block: ($) => seq($._block_open, $._declarations, $._block_close),

    _where: ($) => seq(keyword($, "where"), optional(field("body", $.block))),

    _declaration: ($) =>
      choice(
        $.use_declaration,
        $.mod_declaration,
        $.open_declaration,
        $.data_declaration,
        $.record_declaration,
        $.module_declaration,
        $.mutual_declaration,
        $.fixity_declaration,
        $.unfolding_declaration,
        $.ruleset_declaration,
        $.signature,
        $.clause,
      ),

    _marks: ($) =>
      repeat1(
        choice(
          keyword($, ...MARKS),
          alias($._instance, $.keyword),
          alias($._pattern, $.keyword),
        ),
      ),

    use_declaration: ($) =>
      seq(
        optional($._marks),
        choice(keyword($, "use"), alias($._from, $.keyword)),
        $._rest,
      ),

    mod_declaration: ($) =>
      seq(
        optional($._marks),
        keyword($, "mod"),
        choice(field("name", $.name), alias("_", $.sign)),
        optional(seq(optional($._rest), $._where)),
      ),

    open_declaration: ($) =>
      seq(optional($._marks), keyword($, "open"), $._rest),

    data_declaration: ($) => headed($, "data"),

    record_declaration: ($) => prec.dynamic(1, headed($, "record")),

    module_declaration: ($) =>
      seq(
        optional($._marks),
        keyword($, "module"),
        choice(
          seq(
            choice(field("name", $.name), alias("_", $.sign)),
            optional($._rest),
            $._where,
          ),
          seq(
            choice($.braces, $.parentheses, $.instance_braces, $.brackets),
            optional($._rest),
          ),
        ),
      ),

    mutual_declaration: ($) =>
