




















                            '"' => out.push('"'),
                            '&' => {}
                            '\'' => out.push('\''),
                            '\\' => out.push('\\'),
                            'n' => out.push('\n'),
                            'r' => out.push('\r'),
                            't' => out.push('\t'),
                            .map_err(|_| self.err("bad numeric escape"))?;
                            .parse()
                            // Haskell's mnemonic escapes (\DEL, \NUL, ...) do not occur in names
                            // or in the library's string literals; refuse rather than guess.
                            other => return Err(self.err(format!("unsupported escape \\{other}"))),
                            return Ok(Sexp::List(items));
                            self.pos += 1;
                            self.pos += 1;
                        _ => items.push(self.sexp()?),
                        let n: u32 = self.src[start..self.pos]
                        let start = self.pos;
                        match e {
                        None => return Err(self.err("unterminated list")),
                        out.push(char::from_u32(n).ok_or_else(|| self.err("bad code point"))?);
                        self.pos += e.len_utf8();
                        Some(')') => {
                        while self.peek().is_some_and(|d| d.is_ascii_digit()) {
                        }
                        }
                        }
                    if e.is_ascii_digit() {
                    let e = self.peek().ok_or_else(|| self.err("unterminated escape"))?;
                    match self.peek() {
                    return Err(self.err("expected ] closing a name"));
                    return Err(self.err("expected a quoted name after ["));
                    self.skip_ws();
                    }
                    }
                    } else {
                '"' => return Ok(out),
                '\\' => {
                break;
                break;
                c => out.push(c),
                if self.peek() != Some('"') {
                if self.peek() != Some(']') {
                let i = self.number()?;
                let m = self.number()?;
                let mut items = Vec::new();
                let name = self.string()?;
                loop {
                Ok(Sexp::Name(name, i, m))
                self.pos += 1;
                self.pos += 1;
                self.pos += 1;
                self.pos += c.len_utf8();
                self.skip_ws();
                self.skip_ws();
                self.skip_ws();
                self.skip_ws();
                }
                }
                }
                }
            "s-expression parse error at byte {}: {}",
            .map_err(|_| self.err(format!("expected a number, found {a:?}")))
            _ => None,
            _ => None,
            f,
            if c.is_whitespace() {
            if c.is_whitespace() || matches!(c, '(' | ')' | '[' | ']' | '"') {
            let c = self.peek().ok_or_else(|| self.err("unterminated string"))?;
            match c {
            message: message.into(),
            None => Err(self.err("unexpected end of input")),
            offset: self.pos,
            parse(r#"(def ["M..extendedlambda0" 12 345] (arg hrw (var 0)) "a\"b\955")"#).unwrap();
            self.offset, self.message
            self.pos += c.len_utf8();
            self.pos += c.len_utf8();
            Sexp::Atom(a) => Some(a),
            Sexp::List(items) => Some(items),
            Some('"') => Ok(Sexp::Str(self.string()?)),
            Some('(') => {
            Some(')') | Some(']') => Err(self.err("unexpected closing bracket")),
            Some('[') => {
            Some(_) => Ok(Sexp::Atom(self.atom())),
            }
            }
            }
            }
            }
            } else {
        )
        // \NNN (possibly followed by \& to terminate), and \& as an empty separator.
        // pos is at the opening quote; Agda's show escapes like Haskell's: \" \\ \n \t, decimal
        a.parse()
        assert!(parse("(a) b").is_err());
        assert_eq!(items[1], Sexp::Name("M..extendedlambda0".into(), 12, 345));
        assert_eq!(items[3], Sexp::Str("a\"bλ".into()));
        assert_eq!(s.tag(), Some("def"));
        let a = self.atom();
        let items = s.as_list().unwrap();
        let mut out = String::new();
        let s =
        let start = self.pos;
        loop {
        match self {
        match self {
        match self.peek() {
        ParseError {
        return Err(p.err("trailing input after the expression"));
        self.as_list()?.first()?.as_atom()
        self.pos += 1;
        self.skip_ws();
        self.src[self.pos..].chars().next()
        self.src[start..self.pos].to_string()
        while let Some(c) = self.peek() {
        while let Some(c) = self.peek() {
        write!(
        }
        }
        }
        }
        }
        }
        }
    #[test]
    #[test]
    /// A qualified Agda name with its internal identity (index, module hash): distinct
    /// definitions can share a printed name (every pattern lambda of a module prints as
    /// M..extendedlambda0), the pair never does.
    /// The head atom of a list, '(tag ...)'.
    Atom(String),
    fn atom(&mut self) -> String {
    fn err(&self, message: impl Into<String>) -> ParseError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn number(&mut self) -> Result<u64, ParseError> {
    fn parses_names_strings_and_lists() {
    fn peek(&self) -> Option<char> {
    fn rejects_trailing_input() {
    fn sexp(&mut self) -> Result<Sexp, ParseError> {
    fn skip_ws(&mut self) {
    fn string(&mut self) -> Result<String, ParseError> {
    if p.pos != src.len() {
    let mut p = Parser { src, pos: 0 };
    let s = p.sexp()?;
    List(Vec<Sexp>),
    Name(String, u64, u64),
    Ok(s)
    p.skip_ws();
    pos: usize,
    pub fn as_atom(&self) -> Option<&str> {
    pub fn as_list(&self) -> Option<&[Sexp]> {
    pub fn tag(&self) -> Option<&str> {
    pub message: String,
    pub offset: usize,
    src: &'a str,
    Str(String),
    use super::*;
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
    }
    }
    }
    }
#[cfg(test)]
#[derive(Clone, Debug, PartialEq)]
#[derive(Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Agda's primShowString escaping, bracketed names ["Q.name" m i], and lists.
//! The S-expression stream the Agda side (agda/Agda2Antt.agda) prints: atoms, strings in
/// Parse one S-expression occupying the whole of 'src' (trailing whitespace allowed).
impl fmt::Display for ParseError {
impl Parser<'_> {
impl Sexp {
impl std::error::Error for ParseError {}
mod tests {
pub enum Sexp {
pub fn parse(src: &str) -> Result<Sexp, ParseError> {
pub struct ParseError {
struct Parser<'a> {
use std::fmt;
}
}
}
}
}
}
}
}
