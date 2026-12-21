












































                $.name,
                choice(...words.keywords.filter((it) => it !== "package")),
              $.name,
              ),
              alias(
              keyword($, "package"),
            "head",
            $._where,
            ),
            choice(
            choice($.braces, $.parentheses, $.instance_braces, $.brackets),
            choice(field("name", $.name), alias("_", $.sign)),
            optional($._rest),
            optional($._rest),
          $.sign,
          ),
          ),
          ),
          alias(":", $.sign),
          alias($._instance, $.keyword),
          alias($._pattern, $.keyword),
          choice(...words.signs.filter((it) => !"[]".includes(it))),
          field(
          field("type", alias($._rest, $.term)),
          keyword($, ...MARKS),
          optional($._marks),
          optional(field("levels", $.braces)),
          optional(seq(keyword($, "as"), field("alias", $.name))),
          repeat1(alias($._next_segment, $.projection)),
          repeat1(field("name", choice($.name, $.numeral))),
          seq(
          seq(
        ",",
        ".",
        ";",
        $._rest,
        $._rest,
        $.braces,
        $.brackets,
        $.byte,
        $.clause,
        $.data_declaration,
        $.fixity_declaration,
        $.group,
        $.hole,
        $.hole_braces,
        $.instance_braces,
        $.mod_declaration,
        $.module_declaration,
        $.mutual_declaration,
        $.name,
        $.numeral,
        $.open_declaration,
        $.parentheses,
        $.projection,
        $.qualified_name,
        $.record_declaration,
        $.ruleset_declaration,
        $.signature,
        $.text,
        $.unfolding_declaration,
        $.use_declaration,
        ),
        ),
        ),
        ),
        ),
        1,
        1,
        1,
        `0x${digits("0-9a-fA-F")}|0o${digits("0-7")}|0b${digits("01")}|${digits("0-9")}`,
        alias(
        alias(choice(...words.sorts), $.sort),
        choice(
        choice(
        choice(field("name", $.name), alias("_", $.sign)),
        choice(keyword($, "use"), alias($._from, $.keyword)),
        field("name", $.name),
        keyword($, "mod"),
        keyword($, "module"),
        keyword($, "mutual"),
        keyword($, "ruleset"),
        keyword($, ...IN_TERMS),
        optional($._marks),
        optional($._marks),
        optional($._marks),
        optional($._marks),
        optional($._marks),
        optional(field("body", $.block)),
        optional(seq(optional($._rest), $._where)),
        seq(
        seq(
        seq(".", token.immediate(prec(1, "{")), repeat($._any_item), "}"),
      ),
      ),
      ),
      ),
      ),
      ),
      ),
      ),
      ),
      ),
      ),
      ),
      ...words.keywords,
      ...words.signs.filter((it) => it !== ".."),
      ...words.sorts,
      choice(
      choice(
      new RegExp(
      new RegExp(`(${NAME_START}|${ESCAPE}◌)(${SEGMENT})?|${ESCAPE}`),
      prec(
      prec.dynamic(
      prec.right(
      repeat1(
      seq(
      seq(
      seq(
      seq(
      seq(
      seq($._declaration, repeat(seq($._separator, $._declaration))),
      seq(optional($._marks), keyword($, "open"), $._rest),
      seq(optional($._marks), keyword($, "unfolding"), $._rest),
    $._block_close,
    $._block_open,
    $._error_sentinel,
    $._from,
    $._instance,
    $._pattern,
    $._separator,
    $._where,
    $.block_comment,
    $.keyword,
    // (`..` is made of delimiters, so no name is spelled like it)
    // A definition's, a constructor's or a field's.
    // An equation of a definition, or a term by itself.
    // In `{!a!}` the `!` is read with the name.
    // The braces of `a.b.{c, d}`. In `a.{!}` they hold the name `!`.
    [$.record_declaration, $._item],
    [$.signature, $._item],
    ],
    _any_item: ($) => choice($._item, keyword($, ...HEADS)),
    _declaration: ($) =>
    _declarations: ($) =>
    _item: ($) =>
    _marks: ($) =>
    _next_segment: (_) => token.immediate(prec(1, new RegExp(`\\.${SEGMENT}`))),
    _rest: ($) => repeat1($._any_item),
    _where: ($) => seq(keyword($, "where"), optional(field("body", $.block))),
    block: ($) => seq($._block_open, $._declarations, $._block_close),
    braces: ($) => seq("{", repeat($._any_item), "}"),
    brackets: ($) => seq("[", repeat($._any_item), "]"),
    byte: (_) => /b'(\\x[0-9a-fA-F]{2}|\\[\\"'nrt0]|[ -&(-\[\]-~])'/,
    clause: ($) => seq($._item, optional($._rest), optional($._where)),
    comment: (_) => token(prec(1, /--.*/)),
    data_declaration: ($) => headed($, "data"),
    field("name", $.name),
    fixity_declaration: ($) => seq(keyword($, ...FIXITIES), $._rest),
    global: (_) => [
    group: ($) =>
    hole: (_) => new RegExp(`\\?${NAME_CHAR}*`),
    hole_braces: ($) => seq("{!", repeat($._any_item), choice("!}", "}")),
    instance_braces: ($) => seq("⦃", repeat($._any_item), "⦄"),
    keyword($, head),
    mod_declaration: ($) =>
    module_declaration: ($) =>
    mutual_declaration: ($) =>
    name: (_) =>
    numeral: (_) =>
    open_declaration: ($) =>
    optional($._marks),
    optional($._rest),
    parentheses: ($) => seq("(", repeat($._any_item), ")"),
    projection: (_) => new RegExp(`\\.${SEGMENT}`),
    qualified_name: ($) =>
    record_declaration: ($) => prec.dynamic(1, headed($, "record")),
    ruleset_declaration: ($) =>
    signature: ($) =>
    source_file: ($) => optional($._declarations),
    spellings.length > 1 ? choice(...spellings) : spellings[0],
    text: (_) => /"([^"\\\n]|\\.)*"/,
    unfolding_declaration: ($) =>
    use_declaration: ($) =>
  "data",
  "mod",
  "module",
  "mutual",
  "open",
  "ruleset",
  "unfolding",
  "use",
  (it) => it !== "where" && !HEADS.includes(it),
  );
  );
  ...FIXITIES,
  ...MARKS,
  // The order is that of `enum Token` in src/scanner.c.
  ],
  ],
  conflicts: ($) => [
  externals: ($) => [
  extras: ($) => [/\s/, $.comment, $.block_comment],
  name: "antt",
  reserved: {
  return alias(
  return seq(
  rules: {
  word: ($) => $.name,
  },
  },
 * @param {...string} spellings
 * @param {GrammarSymbols<string>} $
 * @param {GrammarSymbols<string>} $
 * @param {string} head
 */
 */
);
/**
/**
// @ts-check
// antt's grammar for tree-sitter: tokens, brackets and declarations. A term is a flat run of items, since
// Copyright 2026 Anthropic PBC
// Only `◌` continues a name after an escape.
// operators are grouped only by what is in scope. It reads a file, or one term that another language holds.
// SPDX-License-Identifier: Apache-2.0
// The words that begin a declaration and no term.
/// <reference types="tree-sitter-cli/dsl" />
];
const digits = (d) => `[${d}]+(_[${d}]+)*`;
const ESCAPE = `«${NAME_CHAR}+»`;
const FIXITIES = ["infix", "infixl", "infixr"];
const HEADS = [
const IN_TERMS = words.keywords.filter(
const inClass = (chars) => chars.replace(/[\\\[\]^-]/g, "\\$&");
const MARKS = words.marks.filter((it) => words.keywords.includes(it));
const NAME_CHAR = `[^\\s${inClass(words.delimiters)}]`;
const NAME_START = `[^\\s?${inClass(words.delimiters)}]`;
const SEGMENT = `(${NAME_CHAR}|${ESCAPE}◌)*(${NAME_CHAR}|${ESCAPE}◌?)`;
const words = require("../../tools/words/words.json");
function headed($, head) {
function keyword($, ...spellings) {
module.exports = grammar({
}
}
});
