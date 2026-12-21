




















            advance(lexer);
            continue;
            crossed |= lexer->lookahead == '\n';
            heads_a_line |= c == '\n';
            if (eat(lexer, '-')) depth++;
            if (eat(lexer, '}')) depth--;
            if (open-- == 0) return false;
            lexer->advance(lexer, true);
           is(second, "unfoldable") || is(second, "pattern");
        (is_the_end || (heads_a_line && column < innermost))) {
        // The lexer reads a line comment, and the line's end behind it sets heads_a_line on the next call.
        advance(lexer);
        advance(lexer);
        c = lexer->lookahead;
        eat_block_comment(lexer);
        eat_word(lexer, word, false);
        if (!eat(lexer, '-')) break;
        if (c != '-' && c != '{') break;
        if (c == ')' || c == '}' || c == 0x2984) { // ⦄
        if (c == '-') return false;
        if (eat(lexer, '{')) {
        if (heads_a_line || (valid[BLOCK_OPEN] && scanner->count < MAX_BLOCKS)) column = lexer->get_column(lexer);
        if (is(word, ":") || is(word, "=") || is(word, "where") || is(word, "mutual") || is(word, "open")) return false;
        if (is(word, "use")) return true;
        if (is_blank(c)) {
        if (is_delimiter(c)) advance(lexer);
        if (len + 1 < WORD_SIZE) word[len++] = lexer->lookahead < 128 ? (char)lexer->lookahead : '?';
        if (open > 0 || c == '.') continue;
        int32_t c = lexer->lookahead;
        lexer->mark_end(lexer);
        lexer->mark_end(lexer);
        lexer->result_symbol = BLOCK_CLOSE;
        lexer->result_symbol = BLOCK_COMMENT;
        lexer->result_symbol = BLOCK_COMMENT;
        lexer->result_symbol = BLOCK_OPEN;
        lexer->result_symbol = PATTERN;
        open += c == '(' || c == '{' || c == 0x2983; // ⦃
        return is(second, "abbrev") || (is(second, "unfoldable") && is(third, "abbrev"));
        return scan_mark(lexer);
        return true;
        return true;
        return true;
        return true;
        scanner->after_a_lines_end = false;
        scanner->after_a_lines_end = heads_a_line | eat_block_comment(lexer);
        scanner->columns[scanner->count++] = (uint16_t)column;
        scanner->count--;
        while (!lexer->eof(lexer) && !eat(lexer, '}')) advance(lexer);
        while (is_blank(lexer->lookahead)) advance(lexer);
        }
        }
        }
        } else if (eat(lexer, '-')) {
        } else {
    // A line ended before or in the block comment just read, so the token after it heads a line.
    // grammar expects more, so that an error in half-written text stops there.
    // Only a closer may stand this far left inside a bracket. Any other line ends the declaration even where the
    // The columns of the open blocks, innermost last. The file's own block is taken to be at column 0.
    // the levels of a signature
    // Where a mark may stand, a declaration is beginning, so the layout has been read.
    advance(lexer);
    bool after_a_lines_end;
    bool closes = c == ')' || c == '}' || c == ']' || c == 0x2984 || c == '!'; // ⦄
    bool crossed = false;
    bool heads_a_line = scanner->after_a_lines_end;
    bool in_recovery = valid[ERROR_SENTINEL];
    bool is_the_end = lexer->eof(lexer);
    buffer[0] = (char)scanner->after_a_lines_end;
    char first[WORD_SIZE], second[WORD_SIZE], third[WORD_SIZE];
    char word[WORD_SIZE];
    eat_word(lexer, first, true);
    eat_word(lexer, second, false);
    eat_word(lexer, third, false);
    eat_word(lexer, word, true);
    if (!in_recovery && !valid[INSTANCE]) return scan_layout(scanner, lexer, valid);
    if (!in_recovery && valid[FROM] && lexer->lookahead == 'f') return scan_from(scanner, lexer);
    if (!in_recovery && valid[INSTANCE] && (lexer->lookahead == 'i' || lexer->lookahead == 'p')) {
    if (!is(first, "instance") || !*second || is(second, ":") || is(second, "=")) return false;
    if (!is(word, "from")) return false;
    if ((valid[BLOCK_CLOSE] || !closes) && scanner->count > 0 &&
    if (eat(lexer, '{') && eat(lexer, '-')) {
    if (eat(lexer, '{')) {
    if (ends_the_token) lexer->mark_end(lexer);
    if (is(first, "pattern")) {
    if (length == 0) return;
    if (lexer->lookahead != c || lexer->eof(lexer)) return false;
    if (valid[BLOCK_OPEN] && !is_the_end && (!heads_a_line || column > innermost) && scanner->count < MAX_BLOCKS) {
    int32_t c = 0;
    lexer->mark_end(lexer);
    lexer->result_symbol = FROM;
    lexer->result_symbol = INSTANCE;
    lexer->result_symbol = SEPARATOR;
    memcpy(buffer + 1, scanner->columns, length);
    memcpy(scanner->columns, buffer + 1, length - 1);
    memset(scanner, 0, sizeof(Scanner));
    return (c > 0 && c < 128 && strchr("\"(),.;@{}", c)) || c == 0x2983 || c == 0x2984; // ⦃ ⦄
    return (valid[SEPARATOR] || !closes) && !is_the_end && heads_a_line && column == innermost;
    return crossed;
    return false;
    return false;
    return is(third, ":") || is(second, "pub") || is(second, "abbrev") || is(second, "axiom") ||
    return length + 1;
    return true;
    Scanner *scanner = payload;
    Scanner *scanner = payload;
    Scanner *scanner = payload;
    scanner->after_a_lines_end = buffer[0];
    scanner->after_a_lines_end = false;
    scanner->count = (uint16_t)((length - 1) / sizeof(uint16_t));
    uint16_t columns[MAX_BLOCKS];
    uint16_t count;
    uint32_t column = 0;
    uint32_t innermost = scanner->count > 0 ? scanner->columns[scanner->count - 1] : 0;
    uint32_t innermost = scanner->count > 0 ? scanner->columns[scanner->count - 1] : 0;
    unsigned depth = 1;
    unsigned len = 0;
    unsigned length = scanner->count * sizeof(uint16_t);
    unsigned open = 0;
    while (!lexer->eof(lexer) && !is_blank(lexer->lookahead) && !is_delimiter(lexer->lookahead)) {
    while (!lexer->eof(lexer) && (open > 0 || lexer->get_column(lexer) > innermost)) {
    while (!lexer->eof(lexer)) {
    while (depth > 0 && !lexer->eof(lexer)) {
    while (is_blank(lexer->lookahead)) advance(lexer);
    while (is_blank(lexer->lookahead)) lexer->advance(lexer, true);
    word[len] = 0;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#include "tree_sitter/alloc.h"
#include "tree_sitter/parser.h"
#include <string.h>
// 'from' where a 'use' follows, on its line or the indented lines below, outside brackets and before any ':', '=',
// 'pattern' before 'abbrev', and 'instance' before another mark or a signature.
// 'where', 'mutual' or 'open'.
// Copyright 2026 Anthropic PBC
// From after '{-' to after its '-}'. Returns whether it crossed a line's end.
// Reads a run of name characters into 'word', cut to its size, and the blanks after it.
// Returns a zero-width layout token, or the block comment that stands here.
// SPDX-License-Identifier: Apache-2.0
// The offside rule for blocks of declarations (crates/antt-elab/src/layout.rs), comments that nest, and the
// The order is that of 'externals' in grammar.js.
// words that are not reserved. A 'do' block is left flat: its lines continue the declaration around it.
bool tree_sitter_antt_external_scanner_scan(void *payload, TSLexer *lexer, const bool *valid) {
enum Token { BLOCK_OPEN, SEPARATOR, BLOCK_CLOSE, INSTANCE, PATTERN, FROM, BLOCK_COMMENT, ERROR_SENTINEL };
enum { MAX_BLOCKS = 64, WORD_SIZE = 16 };
static bool eat(TSLexer *lexer, int32_t c) {
static bool eat_block_comment(TSLexer *lexer) {
static bool is(const char *word, const char *other) { return strcmp(word, other) == 0; }
static bool is_blank(int32_t c) { return c == ' ' || c == '\n' || c == '\t' || c == '\r'; }
static bool is_delimiter(int32_t c) {
static bool scan_from(Scanner *scanner, TSLexer *lexer) {
static bool scan_layout(Scanner *scanner, TSLexer *lexer, const bool *valid) {
static bool scan_mark(TSLexer *lexer) {
static void advance(TSLexer *lexer) { lexer->advance(lexer, false); }
static void eat_word(TSLexer *lexer, char *word, bool ends_the_token) {
typedef struct {
unsigned tree_sitter_antt_external_scanner_serialize(void *payload, char *buffer) {
void *tree_sitter_antt_external_scanner_create(void) { return ts_calloc(1, sizeof(Scanner)); }
void tree_sitter_antt_external_scanner_deserialize(void *payload, const char *buffer, unsigned length) {
void tree_sitter_antt_external_scanner_destroy(void *payload) { ts_free(payload); }
}
}
}
}
}
}
}
}
}
}
} Scanner;
