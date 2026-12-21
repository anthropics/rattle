// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! A generator of random surface programs for the formatter's property tests: the constructs of
//! the grammar except a plug-in's syntax, laid out with random (but layout-correct) line breaks,
//! indentation, optional separators, comments and blank lines. Deterministic per seed; no dependencies.

pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
    }

    pub fn next(&mut self) -> u64 {
        // xorshift64*
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
    }

    pub fn below(&mut self, n: usize) -> usize {
        (self.next() % n as u64) as usize
    }

    pub fn chance(&mut self, percent: u64) -> bool {
        self.next() % 100 < percent
    }

    pub fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
        xs[self.below(xs.len())]
    }
}

const NAMES: &[&str] = &[
    "x",
    "y",
    "f",
    "g",
    "A",
    "B",
    "ℕ",
    "zero",
    "suc",
    "◌+◌",
    "+-comm",
    "[]",
    "[[_]]",
    "x=y",
    "∣◌∣",
    "α₁",
    "is-equiv",
    "p",
    "xs",
    "◌∷◌",
    "∷◌",
    "even?",
    "!",
    "⊥",
    "«in»",
    "«--x»",
];
const QNAMES: &[&str] = &["M.f", "Data.Nat.◌+◌", "A.B.c", "M.«do».f", "package.l.M.f"];
const PATHS: &[&str] = &["M", "Data.Nat", "A.B.c"];
const OPS: &[&str] = &["◌+◌", "◌∷◌", "if_then_else_", "[[_]]", "◌!"];
const DIMS: &[&str] = &["i", "j", "k"];
const LEVELS: &[&str] = &["ℓ", "ℓ'", "α"];

/// Writes tokens with random spacing and layout-correct random line breaks.
pub struct Gen {
    pub rng: Rng,
    out: String,
    /// column of the next character on the current line
    col: usize,
    line_has_token: bool,
    /// member column of each open layout block
    blocks: Vec<usize>,
    /// how many brackets are open (no layout inside, but lines must stay right of the block)
    brackets: usize,
    /// for each open `record { … }`, how many brackets are open where its fields stand
    fields_at: Vec<usize>,
    /// a break is pending before the next token (after a line comment)
    must_break: bool,
    /// the next token starts a block member: it goes exactly where the cursor is
    member_start: bool,
    depth_budget: usize,
    /// out of a hundred places for a comment, how many are passed over
    quiet: u64,
    /// comments are this many times as frequent; above 1, several may stand in one gap
    crowd: u64,
    /// uses of imported syntax, which may stand for an item. A program with some has no header of its own
    uses: &'static [&'static str],
}

impl Gen {
    pub fn new(seed: u64) -> Gen {
        Gen {
            rng: Rng::new(seed),
            out: String::new(),
            col: 0,
            line_has_token: false,
            blocks: vec![0],
            brackets: 0,
            fields_at: Vec::new(),
            must_break: false,
            member_start: false,
            depth_budget: 0,
            quiet: 0,
            crowd: 1,
            uses: &[],
        }
    }

    pub fn with_uses(seed: u64, uses: &'static [&'static str]) -> Gen {
        Gen {
            uses,
            crowd: 1 + seed % 2 * 3,
            ..Gen::new(seed)
        }
    }

    pub fn crowded_with_comments(seed: u64) -> Gen {
        Gen {
            crowd: 4,
            ..Gen::new(seed)
        }
    }

    // ---- low level

    fn raw(&mut self, s: &str) {
        self.out.push_str(s);
        match s.rfind('\n') {
            Some(k) => self.col = s[k + 1..].chars().count(),
            None => self.col += s.chars().count(),
        }
    }

    fn newline_to(&mut self, col: usize) {
        self.raw("\n");
        for _ in 0..col {
            self.raw(" ");
        }
        self.line_has_token = false;
        self.must_break = false;
    }

    /// A continuation break: some column strictly right of the innermost block's.
    fn continuation_col(&mut self) -> usize {
        let b = *self.blocks.last().unwrap();
        b + 1 + self.rng.below(6)
    }

    fn maybe_comment(&mut self) {
        if self.must_break {
            return; // a line comment is open: nothing more may go on this line
        }
        if self.quiet > 0 && self.rng.chance(self.quiet) {
            return;
        }
        if self.rng.chance(4 * self.crowd) {
            let c = self
                .rng
                .pick(&["-- note", "--tight", "-- a `[` here", "--"]);
            self.raw(if self.line_has_token { "  " } else { "" });
            self.raw(c);
            self.must_break = true;
        } else if self.rng.chance(3 * self.crowd) {
            if self.line_has_token {
                self.raw(" ");
            }
            let c = self.rng.pick(&[
                "{- block -}",
                "{- {- nested -} -}",
                "{--}",
                "{- multi  \nline -}",
            ]);
            self.raw(c);
            if self.crowd > 1 && self.rng.chance(30) {
                let more = [
                    " {- one more -}",
                    " {- one more, of forty columns or a few over -}",
                ];
                let more = self.rng.pick(&more);
                self.raw(more);
            }
            if c.contains('\n') {
                // the comment ended a physical line: continue at a legal column
                let col = self.continuation_col();
                self.newline_to(col);
            } else {
                self.raw(" ");
            }
        }
    }

    /// Emit one token, possibly after a random continuation break, with random spacing.
    pub fn tok(&mut self, s: &str) {
        if std::mem::take(&mut self.member_start) {
            self.raw(s);
            self.line_has_token = true;
            return;
        }
        self.maybe_comment();
        if self.must_break || (self.line_has_token && self.rng.chance(7)) {
            let c = self.continuation_col();
            self.newline_to(c);
            if self.crowd > 1 && self.rng.chance(20) {
                self.raw("{- leads -} ");
            }
        } else if self.line_has_token {
            // never glue `{` to `!…`/`-…` or `…!` to `}`: that would spell `{!`, `{-`, `!}`
            let tight_ok = self.out.ends_with(['(', '⦃'])
                || (self.out.ends_with('{')
                    && !self.out.ends_with("{!")
                    && !s.starts_with(['!', '-']))
                || matches!(s, ")" | "⦄" | "," | ";")
                || (s == "}" && !self.out.ends_with('!'));
            if !(tight_ok && self.rng.chance(50)) {
                let sp = if self.rng.chance(10) { "  " } else { " " };
                self.raw(sp);
            }
        }
        self.raw(s);
        self.line_has_token = true;
    }

    /// A token that must directly follow the previous one (the binder dot).
    fn glued(&mut self, s: &str) {
        if self.must_break {
            // a line comment intervened; the dot may start the next line
            let c = self.continuation_col();
            self.newline_to(c);
        }
        self.raw(s);
        self.line_has_token = true;
    }

    fn open(&mut self, s: &str) {
        self.tok(s);
        self.brackets += 1;
    }

    fn close(&mut self, s: &str) {
        self.brackets -= 1;
        // a closer may also return exactly to the block column when it is the innermost group's
        if self.rng.chance(15) && !self.must_break {
            let b = *self.blocks.last().unwrap();
            self.maybe_comment();
            self.newline_to(b);
            self.raw(s);
            self.line_has_token = true;
        } else {
            self.tok(s);
        }
    }

    /// Opens the brackets of an implicit binder or argument, and gives their closer.
    fn open_implicit(&mut self) -> &'static str {
        let (open, close) = match self.rng.chance(30) {
            true => ("⦃", "⦄"),
            false => ("{", "}"),
        };
        self.open(open);
        close
    }

    // ---- layout blocks

    /// Start a block member: a new line at exactly the block's column (the first member may
    /// instead stay on the keyword's line).
    fn member(&mut self, first: bool) {
        if first && !self.must_break && self.rng.chance(15) {
            // one-line block: the member starts on the keyword's line; its column is the block's
            self.raw(" ");
            let col = self.col;
            *self.blocks.last_mut().unwrap() = col;
            self.member_start = true;
            return;
        }
        if !first && self.blocks.len() == 1 && self.rng.chance(50) {
            self.raw("\n"); // a blank line between top-level declarations
            if self.rng.chance(20) {
                self.raw("\n\n");
            }
        }
        if self.rng.chance(6) {
            let b = *self.blocks.last().unwrap();
            let c = b + self.rng.below(3);
            self.newline_to(c);
            self.raw("-- standalone comment");
        }
        let b = *self.blocks.last().unwrap();
        self.newline_to(b);
        self.member_start = true;
    }

    /// After a layout keyword: open a block whose members sit right of the enclosing one.
    fn push_block(&mut self) {
        let enclosing = *self.blocks.last().unwrap();
        self.blocks.push(enclosing + 1 + self.rng.below(4));
    }

    fn pop_block(&mut self) {
        self.blocks.pop();
    }

    // ---- the grammar

    fn name(&mut self) -> &'static str {
        self.rng.pick(NAMES)
    }

    fn deeper(&mut self) -> bool {
        if self.depth_budget == 0 {
            return false;
        }
        self.depth_budget -= 1;
        true
    }

    pub fn program(&mut self) -> String {
        let n = 1 + self.rng.below(6);
        if self.rng.chance(20) {
            self.raw("-- a file header\n");
            if self.rng.chance(50) {
                self.raw("\n");
            }
        }
        // the header: `use` and `mod` lines, above every declaration
        for _ in 0..self.rng.below(4) * usize::from(self.uses.is_empty()) {
            self.member(false);
            self.header_line();
        }
        for k in 0..n {
            // the file block has no keyword line to share, so no member is "first" in that sense
            let _ = k;
            self.member(false);
            self.decl(2);
        }
        if self.rng.chance(20) {
            self.raw("\n  -- trailing words\n");
        }
        self.raw("\n");
        std::mem::take(&mut self.out)
    }

    /// A term that begins at `column` of a line which is indented by `indent`.
    pub fn term(&mut self, column: usize, indent: usize) -> String {
        (self.col, self.blocks, self.member_start) = (column, vec![indent], true);
        self.depth_budget = 4 + self.rng.below(20);
        self.ended();
        std::mem::take(&mut self.out)
    }

    /// A definition whose body is a deep nest: applications and tuples, each the last or the first piece of the one around it.
    pub fn nest(&mut self) -> String {
        self.quiet = [100, 99, 90][self.rng.below(3)];
        self.member(false);
        self.tok("x");
        self.tok("=");
        let (depth, kinds) = (20 + self.rng.below(100), 1 + self.rng.below(4));
        let mut levels = Vec::new();
        for _ in 0..depth {
            let kind = self.rng.below(kinds);
            self.depth_budget = self.rng.below(4);
            if kind < 2 {
                self.tok("cons");
                self.atom();
            }
            self.open("(");
            if kind % 2 == 1 {
                self.ended();
                self.tok(",");
            }
            levels.push(kind);
        }
        self.tok("c.first.second");
        for kind in levels.into_iter().rev() {
            if kind == 2 && self.rng.chance(50) {
                self.atom();
            }
            self.close(")");
            if self.rng.chance(20) {
                let projection = self.rng.pick(&[".0", ".the-state-before.the-state-before"]);
                self.raw(projection);
            }
        }
        self.raw("\n");
        std::mem::take(&mut self.out)
    }

    /// `[unfoldable] [pub] use tree`, such a line with no brackets, or `[pub] mod Name`.
    fn header_line(&mut self) {
        if self.rng.chance(30) {
            if self.rng.chance(50) {
                self.tok("pub");
            }
            self.tok("mod");
            let m = self.rng.pick(&["M", "N", "Sub"]);
            self.tok(m);
            return;
        }
        if self.rng.chance(15) {
            self.tok("unfoldable");
        }
        if self.rng.chance(40) {
            self.tok("pub");
        }
        let from = self.rng.chance(40);
        self.tok(if from { "from" } else { "use" });
        if !from && self.rng.chance(80) {
            return self.use_tree(2, false);
        }
        let path = self.rng.pick(&["M", "A.B.c", "package.M", "from"]);
        self.tok(path);
        let given = self.rng.below(3);
        for _ in 0..given {
            let (x, applied) = (self.name(), self.rng.chance(30));
            if applied {
                self.open("(");
                self.tok("from");
            }
            self.tok(x);
            if applied {
                self.close(")");
            }
        }
        if from {
            self.tok("use");
            match self.rng.below(5) {
                0 if given == 0 => self.tok("*"),
                n => (0..n).for_each(|k| {
                    self.use_tree(0, true);
                    if k + 1 < n || self.rng.chance(30) {
                        self.tok(",");
                    }
                }),
            }
        }
    }

    /// `a.b.c [as d]` or `a.b.{tree, …}`. (No `syntax ⟦◌⟧`: a file that brings syntax is formatted with its plug-in
    /// alone.)
    fn use_tree(&mut self, nest: usize, in_group: bool) {
        if nest > 0 && self.rng.chance(if in_group { 20 } else { 50 }) {
            // (a group follows its path with no space round the dot, so the three are written as one)
            let path = self.rng.pick(PATHS);
            self.open(&format!("{path}.{{"));
            let n = self.rng.below(3);
            for k in 0..n {
                self.use_tree(nest - 1, true);
                if k + 1 < n || self.rng.chance(30) {
                    self.tok(",");
                }
            }
            self.close("}");
            return;
        }
        let path = match in_group && self.rng.chance(60) {
            true => self.name(),
            false => self.rng.pick(PATHS),
        };
        self.tok(path);
        if self.rng.chance(40) {
            self.tok("as");
            let y = self.name();
            self.tok(y);
        }
    }

    /// The marks of a definition or of a `mutual` block, in their one order; `pub` is for a definition alone.
    fn marks(&mut self, of_a_block: bool) {
        if self.rng.chance(15) {
            self.tok("unfoldable");
        }
        if self.rng.chance(15) {
            if !of_a_block && self.out.ends_with([' ', '\n']) && self.member_start {
                self.tok("pattern");
            }
            self.tok("abbrev");
        }
        if !of_a_block && self.rng.chance(40) {
            self.tok("pub");
        }
    }

    fn decl(&mut self, nest: usize) {
        match self.rng.below(if nest == 0 { 9 } else { 12 }) {
            0 => {
                let kw = self.rng.pick(&["infix", "infixl", "infixr"]);
                self.tok(kw);
                let n = self.rng.below(40).to_string();
                self.tok(&n);
                for _ in 0..1 + self.rng.below(2) {
                    let op = self.rng.pick(OPS);
                    self.tok(op);
                }
            }
            1..=3 => {
                self.marks(false);
                self.sig_and_defs(nest)
            }
            4 => self.data_or_record(true),
            5 => self.data_or_record(false),
            6 => {
                self.tok("axiom");
                if self.rng.chance(40) {
                    self.tok("pub");
                }
                let f = self.name();
                self.tok(f);
                self.tok(":");
                self.depth_budget = 4;
                self.expr();
            }
            7 => {
                self.tok("ruleset");
                let s = self.name();
                self.tok(s);
                self.tok("=");
                self.depth_budget = 2;
                self.atom();
            }
            8 => self.open_line(),
            9 => {
                self.marks(true);
                self.tok("mutual");
                self.push_block();
                let n = 1 + self.rng.below(2);
                for k in 0..n {
                    self.member(k == 0);
                    self.decl(nest - 1);
                }
                self.pop_block();
            }
            _ => {
                self.tok("mod");
                self.tok("_");
                if self.rng.chance(40) {
                    self.level_params();
                }
                let n = self.rng.below(3);
                self.telescope(n);
                self.tok("where");
                self.push_block();
                let n = 1 + self.rng.below(2);
                for k in 0..n {
                    self.member(k == 0);
                    self.decl(nest - 1);
                }
                self.pop_block();
            }
        }
    }

    /// `open e use x, y as z, k.{a}`, or with outer braces.
    fn open_line(&mut self) {
        self.tok("open");
        let e = self.name();
        self.tok(e);
        self.tok("use");
        let braced = self.rng.chance(50);
        if braced {
            self.open("{");
        }
        for k in 0..1 + self.rng.below(3) {
            if k > 0 {
                self.tok(",");
            }
            let x = self.name();
            match self.rng.below(3) {
                0 => {
                    self.open(&format!("{x}.{{"));
                    self.tok("a");
                    self.close("}");
                }
                1 => {
                    self.tok(x);
                    self.tok("as");
                    self.tok("z");
                }
                _ => self.tok(x),
            }
        }
        if braced {
            self.close("}");
        } else if self.rng.chance(30) {
            self.tok(",");
        }
    }

    fn level_params(&mut self) {
        self.open("{");
        for _ in 0..1 + self.rng.below(2) {
            let l = self.rng.pick(LEVELS);
            self.tok(l);
        }
        self.close("}");
    }

    fn sig_and_defs(&mut self, nest: usize) {
        let f = self.name();
        self.tok(f);
        if self.rng.chance(40) {
            self.level_params();
        }
        self.tok(":");
        if self.rng.chance(30) {
            self.binder();
            self.tok("→");
        }
        self.depth_budget = 6;
        self.expr();
        // (at the file's own level alone: a `where` block refuses this line, and `blocks` does not say what kind a block is)
        if self.blocks.len() == 1 && self.rng.chance(15) {
            self.member(false);
            self.tok("unfolding");
            let g = self.rng.pick(&["g", "M.f", "«in»"]);
            self.tok(g);
        }
        for _ in 0..1 + self.rng.below(2) {
            self.member(false);
            // a left-hand side: the name then patterns (any items)
            self.depth_budget = 3;
            if self.rng.chance(20) {
                self.open("(");
                let x = self.name();
                self.tok(x);
                self.tok("∷");
                let y = self.name();
                self.tok(y);
                self.close(")");
            } else {
                self.tok(f);
            }
            for _ in 0..self.rng.below(3) {
                self.pattern();
            }
            self.tok("=");
            self.depth_budget = 6;
            let block = if self.rng.chance(12) {
                Some(self.do_())
            } else {
                self.expr();
                None
            };
            if nest > 0 && self.rng.chance(25) {
                match block {
                    Some(col) => self.after_do(col, "where"),
                    None => self.tok("where"),
                }
                self.push_block();
                let n = 1 + self.rng.below(2);
                for k in 0..n {
                    self.member(k == 0);
                    if self.rng.chance(20) {
                        self.tok("infixl");
                        self.tok("6");
                        self.tok("◌+◌");
                    } else {
                        self.sig_and_defs(nest - 1);
                    }
                }
                self.pop_block();
            }
        }
    }

    fn pattern(&mut self) {
        match self.rng.below(6) {
            0 => self.tok("_"),
            1 => {
                self.open("(");
                let x = self.name();
                self.tok(x);
                self.tok("→");
                let h = self.name();
                self.tok(h);
                self.close(")");
            }
            2 => {
                self.open("{");
                let x = self.name();
