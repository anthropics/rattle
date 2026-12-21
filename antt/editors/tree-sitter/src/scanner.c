// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

// The offside rule for blocks of declarations (crates/antt-elab/src/layout.rs), comments that nest, and the
// words that are not reserved. A 'do' block is left flat: its lines continue the declaration around it.

#include "tree_sitter/alloc.h"
#include "tree_sitter/parser.h"

#include <string.h>

// The order is that of 'externals' in grammar.js.
enum Token { BLOCK_OPEN, SEPARATOR, BLOCK_CLOSE, INSTANCE, PATTERN, FROM, BLOCK_COMMENT, ERROR_SENTINEL };

enum { MAX_BLOCKS = 64, WORD_SIZE = 16 };

typedef struct {
    // A line ended before or in the block comment just read, so the token after it heads a line.
    bool after_a_lines_end;
    // The columns of the open blocks, innermost last. The file's own block is taken to be at column 0.
    uint16_t count;
    uint16_t columns[MAX_BLOCKS];
} Scanner;

static void advance(TSLexer *lexer) { lexer->advance(lexer, false); }

static bool is_blank(int32_t c) { return c == ' ' || c == '\n' || c == '\t' || c == '\r'; }

static bool is_delimiter(int32_t c) {
    return (c > 0 && c < 128 && strchr("\"(),.;@{}", c)) || c == 0x2983 || c == 0x2984; // ⦃ ⦄
}

static bool eat(TSLexer *lexer, int32_t c) {
    if (lexer->lookahead != c || lexer->eof(lexer)) return false;
    advance(lexer);
    return true;
}

// From after '{-' to after its '-}'. Returns whether it crossed a line's end.
static bool eat_block_comment(TSLexer *lexer) {
    unsigned depth = 1;
    bool crossed = false;
    while (depth > 0 && !lexer->eof(lexer)) {
        if (eat(lexer, '{')) {
            if (eat(lexer, '-')) depth++;
        } else if (eat(lexer, '-')) {
            if (eat(lexer, '}')) depth--;
        } else {
            crossed |= lexer->lookahead == '\n';
            advance(lexer);
        }
    }
    return crossed;
}

// Returns a zero-width layout token, or the block comment that stands here.
static bool scan_layout(Scanner *scanner, TSLexer *lexer, const bool *valid) {
    bool heads_a_line = scanner->after_a_lines_end;
    uint32_t column = 0;
    int32_t c = 0;
    lexer->mark_end(lexer);
    while (!lexer->eof(lexer)) {
        c = lexer->lookahead;
        if (is_blank(c)) {
            heads_a_line |= c == '\n';
            lexer->advance(lexer, true);
            continue;
        }
        if (heads_a_line || (valid[BLOCK_OPEN] && scanner->count < MAX_BLOCKS)) column = lexer->get_column(lexer);
        if (c != '-' && c != '{') break;
        advance(lexer);
        if (!eat(lexer, '-')) break;
        // The lexer reads a line comment, and the line's end behind it sets heads_a_line on the next call.
        if (c == '-') return false;
        scanner->after_a_lines_end = heads_a_line | eat_block_comment(lexer);
        lexer->mark_end(lexer);
        lexer->result_symbol = BLOCK_COMMENT;
        return true;
    }
    bool is_the_end = lexer->eof(lexer);
    uint32_t innermost = scanner->count > 0 ? scanner->columns[scanner->count - 1] : 0;
    if (valid[BLOCK_OPEN] && !is_the_end && (!heads_a_line || column > innermost) && scanner->count < MAX_BLOCKS) {
        scanner->columns[scanner->count++] = (uint16_t)column;
        scanner->after_a_lines_end = false;
        lexer->result_symbol = BLOCK_OPEN;
        return true;
    }
    // Only a closer may stand this far left inside a bracket. Any other line ends the declaration even where the
    // grammar expects more, so that an error in half-written text stops there.
    bool closes = c == ')' || c == '}' || c == ']' || c == 0x2984 || c == '!'; // ⦄
    if ((valid[BLOCK_CLOSE] || !closes) && scanner->count > 0 &&
        (is_the_end || (heads_a_line && column < innermost))) {
        scanner->count--;
        lexer->result_symbol = BLOCK_CLOSE;
        return true;
    }
    scanner->after_a_lines_end = false;
    lexer->result_symbol = SEPARATOR;
    return (valid[SEPARATOR] || !closes) && !is_the_end && heads_a_line && column == innermost;
}
