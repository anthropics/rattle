// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The S-expression stream the Agda side (agda/Agda2Antt.agda) prints: atoms, strings in
//! Agda's primShowString escaping, bracketed names ["Q.name" m i], and lists.

use std::fmt;

#[derive(Clone, Debug, PartialEq)]
pub enum Sexp {
    Atom(String),
    Str(String),
    /// A qualified Agda name with its internal identity (index, module hash): distinct
    /// definitions can share a printed name (every pattern lambda of a module prints as
    /// M..extendedlambda0), the pair never does.
    Name(String, u64, u64),
    List(Vec<Sexp>),
}

#[derive(Debug)]
pub struct ParseError {
    pub offset: usize,
    pub message: String,
}

impl fmt::Display for ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(
            f,
            "s-expression parse error at byte {}: {}",
            self.offset, self.message
        )
    }
}

impl std::error::Error for ParseError {}

struct Parser<'a> {
    src: &'a str,
    pos: usize,
}

impl Parser<'_> {
    fn err(&self, message: impl Into<String>) -> ParseError {
        ParseError {
            offset: self.pos,
            message: message.into(),
        }
    }

    fn peek(&self) -> Option<char> {
        self.src[self.pos..].chars().next()
    }

    fn skip_ws(&mut self) {
        while let Some(c) = self.peek() {
            if c.is_whitespace() {
                self.pos += c.len_utf8();
            } else {
                break;
            }
        }
    }

    fn string(&mut self) -> Result<String, ParseError> {
        // pos is at the opening quote; Agda's show escapes like Haskell's: \" \\ \n \t, decimal
        // \NNN (possibly followed by \& to terminate), and \& as an empty separator.
        self.pos += 1;
        let mut out = String::new();
        loop {
            let c = self.peek().ok_or_else(|| self.err("unterminated string"))?;
            self.pos += c.len_utf8();
            match c {
                '"' => return Ok(out),
                '\\' => {
                    let e = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
                    if e.is_ascii_digit() {
                        let start = self.pos;
                        while self.peek().is_some_and(|d| d.is_ascii_digit()) {
                            self.pos += 1;
                        }
                        let n: u32 = self.src[start..self.pos]
                            .parse()
                            .map_err(|_| self.err("bad numeric escape"))?;
                        out.push(char::from_u32(n).ok_or_else(|| self.err("bad code point"))?);
                    } else {
                        self.pos += e.len_utf8();
                        match e {
                            'n' => out.push('\n'),
                            't' => out.push('\t'),
                            'r' => out.push('\r'),
                            '\\' => out.push('\\'),
                            '"' => out.push('"'),
                            '\'' => out.push('\''),
                            '&' => {}
                            // Haskell's mnemonic escapes (\DEL, \NUL, ...) do not occur in names
                            // or in the library's string literals; refuse rather than guess.
                            other => return Err(self.err(format!("unsupported escape \\{other}"))),
                        }
                    }
                }
                c => out.push(c),
            }
        }
    }

    fn atom(&mut self) -> String {
        let start = self.pos;
        while let Some(c) = self.peek() {
