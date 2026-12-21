





























































                            let x = self.name();
                            let x = self.name();
                            self.atom();
                            self.close(")");
                            self.expr();
                            self.open("(");
                            self.tok(":");
                            self.tok(x);
                            self.tok(x);
                        0 => self.tok("_"),
                        1 => self.tuple(),
                        2 => {
                        _ => {
                        for _ in 0..1 + self.rng.below(2) {
                        g.pattern();
                        let x = self.name();
                        let y = self.name();
                        self.sig_and_defs(nest - 1);
                        self.tok(",");
                        self.tok(",");
                        self.tok("6");
                        self.tok(";");
                        self.tok("=");
                        self.tok("as");
                        self.tok("infixl");
                        self.tok("◌+◌");
                        self.tok(x);
                        self.tok(y);
                        }
                        }
                        }
                    " {- one more -}",
                    " {- one more, of forty columns or a few over -}",
                    "rw" | "rw⁻¹" | "simp" => 2,
                    "V" => 4,
                    "vin" | "vproj" => 3,
                    "}" => self.binder_names(),
                    && !s.starts_with(['!', '-']))
                    && !self.out.ends_with("{!")
                    .pick(&["0", "1", "42", "0x1f", "\"a -- b\"", "\"{-\\\"\""]);
                    .pick(&["V", "vin", "vproj", "in_s", "out_s", "rw", "rw⁻¹", "simp"]);
                    .rng
                    .rng
                    0 => self.lam(),
                    1 => self.let_(),
                    _ => 1,
                    _ => {
                    _ => {}
                    break;
                    for _ in 0..g.rng.below(3) {
                    g.cof();
                    g.cof();
                    g.ended();
                    g.ended();
                    g.ended();
                    g.glued(".");
                    g.glued(".");
                    g.tok("_");
                    g.tok("↦");
                    g.tok("↦");
                    g.tok("↦");
                    g.tok(c);
                    g.tok(d);
                    if k + 1 < n || self.rng.chance(30) {
                    if k + 1 < n || self.rng.chance(30) {
                    if k + 1 < n || self.rng.chance(40) {
                    if self.rng.chance(20) {
                    if self.rng.chance(30) {
                    if self.rng.chance(40) {
                    let c = g.name();
                    let close = self.open_implicit();
                    let col = self.continuation_col();
                    let d = g.rng.pick(DIMS);
                    let f = self.name();
                    let op = self.rng.pick(OPS);
                    let x = self.name();
                    let x = self.name();
                    let x = self.name();
                    let y = self.name();
                    match self.rng.below(4) {
                    None => self.tok("where"),
                    self.atom();
                    self.atom();
                    self.binder_names();
                    self.close(")");
                    self.close("}");
                    self.close(close);
                    self.cof();
                    self.decl(nest - 1);
                    self.decl(nest - 1);
                    self.ended();
                    self.expr();
                    self.expr();
                    self.expr();
                    self.expr();
                    self.expr();
                    self.expr();
                    self.level();
                    self.level_params();
                    self.member(k == 0);
                    self.member(k == 0);
                    self.member(k == 0);
                    self.must_break = true;
                    self.must_break = true;
                    self.newline_to(col);
                    self.open("(");
                    self.open(&format!("{x}.{{"));
                    self.raw(" -- after the bar");
                    self.raw("-- before the bar");
                    self.tok(",");
                    self.tok(":");
                    self.tok("=");
                    self.tok("=");
                    self.tok("=");
                    self.tok("=");
                    self.tok("a");
                    self.tok("as");
                    self.tok("let");
                    self.tok("pub");
                    self.tok("z");
                    self.tok("←");
                    self.tok("∨");
                    self.tok("𝕀");
                    self.tok(f);
                    self.tok(op);
                    self.tok(x);
                    self.tok(x);
                    self.tok(x);
                    self.tok(x);
                    self.tok(y);
                    self.use_tree(0, true);
                    Some(col) => self.after_do(col, "where"),
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    }
                    } else {
                "{- block -}",
                "{- multi  \nline -}",
                "{- {- nested -} -}",
                "{--}",
                .pick(&["-- note", "--tight", "-- a `[` here", "--"]);
                .rng
                // a `[φ]` may not be the first binder (it would be an arrow domain — also fine,
                // a cofibration recognizable by its punctuation
                // a λ or a `let` may end a sequence without parentheses
                // but then it parses as Arrow; keep the generator's structure honest)
                // the comment ended a physical line: continue at a legal column
                // Π
                0 => self.tok("_"),
                0 => {
                0 if given == 0 => self.tok("*"),
                0 if k + 1 < n => {
                1 => {
                1 => {
                1 if k + 1 < n => {
                2 => {
                3 => self.tuple(),
                ];
                _ => self.expr(),
                _ => self.tok(x),
                _ => {
                col = self.do_();
                continue;
                for _ in 0..1 + self.rng.below(2) {
                for _ in 0..n {
                for k in 0..n {
                for k in 0..n {
                for k in 0..n {
                for k in 0..n {
                for k in 0..n {
                g.cof();
                g.expr();
                g.tok("↦");
                if close == "}" || self.rng.chance(70) {
                if k + 1 < n || self.rng.chance(30) {
                if self.rng.chance(10) {
                if self.rng.chance(10) {
                if self.rng.chance(30) {
                if self.rng.chance(40) {
                if self.rng.chance(40) {
                if self.rng.chance(40) {
                if self.rng.chance(50) {
                if self.rng.chance(50) {
                if self.rng.chance(50) {
                if self.rng.chance(70) {
                let (x, p) = (self.name(), self.rng.pick(&[".f", ".0", ".snd", ".12.f"]));
                let c = self.name();
                let c2 = self.name();
                let close = self.open_implicit();
                let close = self.open_implicit();
                let col = self.continuation_col();
                let col = self.do_();
                let d = self.rng.pick(DIMS);
                let f = self.name();
                let f = self.name();
                let h = self.name();
                let h = self.rng.pick(&["?", "?goal", "?h₁"]);
                let kw = self
                let kw = self.rng.pick(&["coe", "fcoe", "tcoe"]);
                let kw = self.rng.pick(&["infix", "infixl", "infixr"]);
                let l = self.rng.pick(LEVELS);
                let more = [
                let more = self.rng.pick(&more);
                let n = 1 + self.rng.below(2);
                let n = 1 + self.rng.below(2);
                let n = 1 + self.rng.below(2);
                let n = 1 + self.rng.below(2);
                let n = 1 + self.rng.below(2);
                let n = 1 + self.rng.below(3);
                let n = 1 + self.rng.below(3);
                let n = 1 + self.rng.below(4);
                let n = match kw {
                let n = self
                let n = self.rng.below(3).to_string();
                let n = self.rng.below(3).to_string();
                let n = self.rng.below(3);
                let n = self.rng.below(40).to_string();
                let n = self.rng.pick(&["0", "1"]);
                let projection = self.rng.pick(&[".0", ".the-state-before.the-state-before"]);
                let q = self.rng.pick(QNAMES);
                let s = self.name();
                let sp = if self.rng.chance(10) { "  " } else { " " };
                let v = self.rng.pick(&["φ", "ψ"]);
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let x = self.name();
                let y = self.name();
                match block {
                match close {
                match self.rng.below(10) {
                n => (0..n).for_each(|k| {
                None
                self.after_do(col - 1, x);
                self.after_do(col, "=");
                self.atom();
                self.atom();
                self.atom();
                self.atom();
                self.atom();
                self.atom();
                self.bar_group(|g| {
                self.bar_group(|g| {
                self.bar_group(|g| {
                self.binder_names();
                self.binder_names();
                self.binder_names();
                self.close("!}");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close(")");
                self.close("]");
                self.close("]");
                self.close("}");
                self.close("}");
                self.close("}");
                self.close(close);
                self.close(close);
                self.cof();
                self.cof();
                self.cof();
                self.cof();
                self.cof();
                self.cof();
                self.cof_atom();
                self.cof_atom();
                self.depth_budget = 2;
                self.depth_budget = 4;
                self.dim();
                self.dim();
                self.dim();
                self.dim();
                self.dim();
                self.dim();
                self.dim();
                self.dim();
                self.dim();
                self.dim();
                self.ended();
                self.ended();
                self.expr();
                self.expr();
                self.expr();
                self.expr();
                self.expr();
                self.expr();
                self.expr();
                self.expr();
                self.expr();
                self.fields_at.pop();
                self.fields_at.push(self.brackets);
                self.glued(".");
                self.item(false);
                self.item(false);
                self.item(k == 0);
                self.level();
                self.level();
                self.level_atom();
                self.level_atom();
                self.level_atom();
                self.line();
                self.line();
                self.marks(false);
                self.marks(true);
                self.member(k == 0);
                self.newline_to(col);
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("(");
                self.open("[");
                self.open("[");
                self.open("{!");
                self.open("{");
                self.open("{");
                self.open("{");
                self.pattern();
                self.pop_block();
                self.pop_block();
                self.pop_block();
                self.push_block();
                self.push_block();
                self.push_block();
                self.raw(" ");
                self.raw(" ");
                self.raw("\n");
                self.raw("\n\n");
                self.raw("{- leads -} ");
                self.raw(more);
                self.raw(p);
                self.raw(projection);
                self.raw(sp);
                self.seq(n);
                self.seq(n);
                self.seq(self.blocks.len() % 2);
                self.sig_and_defs(nest)
                self.telescope(n - 1);
                self.telescope(n);
                self.tok("+");
                self.tok(",");
                self.tok(",");
                self.tok(",");
                self.tok("5");
                self.tok(":");
                self.tok(":");
                self.tok(":");
                self.tok(":");
                self.tok(":");
                self.tok(";");
                self.tok("=");
                self.tok("=");
                self.tok("=");
                self.tok("_");
                self.tok("_");
                self.tok("axiom");
                self.tok("com");
                self.tok("cons");
                self.tok("elim");
                self.tok("from");
                self.tok("hcom");
                self.tok("infixr");
                self.tok("mod");
                self.tok("mutual");
                self.tok("pattern");
                self.tok("pub");
                self.tok("pub");
                self.tok("record");
                self.tok("ruleset");
                self.tok("Type");
                self.tok("where");
                self.tok("|");
                self.tok("×");
                self.tok("×");
                self.tok("→");
                self.tok("→");
                self.tok("→");
                self.tok("∀");
                self.tok("∧");
                self.tok("∨");
                self.tok("∷");
                self.tok("⊔");
                self.tok("◌∷◌");
                self.tok(&n);
                self.tok(&n);
                self.tok(&n);
                self.tok(c);
                self.tok(c2);
                self.tok(d);
                self.tok(f);
                self.tok(f);
                self.tok(f);
                self.tok(h);
                self.tok(h);
                self.tok(kw);
                self.tok(kw);
                self.tok(kw);
                self.tok(l);
                self.tok(n);
                self.tok(n);
                self.tok(q);
                self.tok(s);
                self.tok(v);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(x);
                self.tok(y);
                self.use_tree(nest - 1, true);
                Some(self.do_())
                typed_by_a_block = true;
                || (s == "}" && !self.out.ends_with('!'));
                || (self.out.ends_with('{')
                || matches!(s, ")" | "⦄" | "," | ";")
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
                }
                } else {
                }),
                });
                });
                });
                };
            "_"
            *self.blocks.last_mut().unwrap() = col;
            ..Gen::new(seed)
            ..Gen::new(seed)
            // (a group follows its path with no space round the dot, so the three are written as one)
            // (a name goes on behind the block, left of its statements)
            // (a record's fields are marked one by one)
            // a left-hand side: the name then patterns (any items)
            // a line comment intervened; the dot may start the next line
            // a record needs one real field; elsewhere a fixity line may stand in
            // never glue `{` to `!…`/`-…` or `…!` to `}`: that would spell `{!`, `{-`, `!}`
            // one-line block: the member starts on the keyword's line; its column is the block's
            // the file block has no keyword line to share, so no member is "first" in that sense
            0 => self.lam(),
            0 => self.tok("_"),
            0 => {
            0 => {
            0 => {
            0 => {
            0 => {
            0 => {
            0 => {
            0 => {
            1 => self.let_(),
            1 => {
            1 => {
            1 => {
            1 => {
            1 => {
            1 => {
            1 => {
            1 | 2 => {
            1..=3 => {
            11 => {
            12 => {
            13 | 14 => {
            15 => {
            16 => self.tok("𝕀"),
            17 => self.tok("𝔽"),
            18 => {
            19 => {
            2 => self.tok("_"),
            2 => {
            2 => {
            2 => {
            20 => {
            21 => {
            22..=24 => {
            25 => {
            3 => {
            3 => {
            3 => {
            4 => self.data_or_record(true),
            4 => {
            5 => self.data_or_record(false),
            5 => {
            6 => self.tuple(),
            6 => {
            7 => {
            7 => {
            8 => self.open_line(),
            8 => {
            9 => {
            9 | 10 => self.bar_group(|g| {
            ]);
            _ => self.cof_atom(),
            _ => self.level_atom(),
            _ => {
            _ => {
            _ => {
            _ => {
            _ => {
            _ => {
            _ => {
            _ => {
            blocks: vec![0],
            brackets: 0,
            col: 0,
            crowd: 1 + seed % 2 * 3,
            crowd: 1,
            crowd: 4,
            depth_budget: 0,
            false => ("{", "}"),
            false => self.rng.pick(PATHS),
            fields_at: Vec::new(),
            for _ in 0..self.rng.below(3) {
            for k in 0..n {
            if !(tight_ok && self.rng.chance(50)) {
            if !data && self.rng.chance(40) {
            if !of_a_block && self.out.ends_with([' ', '\n']) && self.member_start {
            if (data || k > 0) && self.rng.chance(15) {
            if applied {
            if applied {
            if begun {
            if c.contains('\n') {
            if data && self.rng.chance(30) {
            if k + 1 < n || self.rng.chance(30) {
            if k > 0 && self.rng.chance(15) {
            if k > 0 && semicolons && self.rng.chance(40) {
            if k > 0 {
            if k > 0 {
            if kind % 2 == 1 {
            if kind < 2 {
            if kind == 2 && self.rng.chance(50) {
            if nest > 0 && self.rng.chance(25) {
            if self.crowd > 1 && self.rng.chance(20) {
            if self.crowd > 1 && self.rng.chance(30) {
            if self.deeper() && self.rng.chance(10) {
            if self.line_has_token {
            if self.rng.chance(15) {
            if self.rng.chance(20) {
            if self.rng.chance(20) {
            if self.rng.chance(20) {
            if self.rng.chance(50) {
            if self.rng.chance(50) {
            let (x, applied) = (self.name(), self.rng.chance(30));
            let _ = k;
            let b = *self.blocks.last().unwrap();
            let b = *self.blocks.last().unwrap();
            let begun = self.rng.chance(50);
            let block = if self.rng.chance(12) {
            let c = b + self.rng.below(3);
            let c = self
            let c = self.continuation_col();
            let c = self.continuation_col();
            let c = self.name();
            let c = self.rng.pick(&[
            let col = self.col;
            let col = self.do_();
            let d = self.rng.pick(DIMS);
            let e = self.rng.pick(&["0", "1"]);
            let g = self.rng.pick(&["g", "M.f", "«in»"]);
            let it = self.rng.pick(self.uses);
            let kind = self.rng.below(kinds);
            let l = self.rng.pick(LEVELS);
            let m = self.rng.pick(&["M", "N", "Sub"]);
            let mut col = self.do_();
            let n = self.rng.below(3);
            let path = self.rng.pick(PATHS);
            let tight_ok = self.out.ends_with(['(', '⦃'])
            let x = self.name();
            let x = self.name();
            let x = self.name();
            let y = self.name();
            levels.push(kind);
            line_has_token: false,
            match self.rng.below(3) {
            match self.rng.below(4) {
            match self.rng.below(5) {
            match self.rng.below(6) {
            member_start: false,
            must_break: false,
            None => self.col += s.chars().count(),
            one(self);
            out: String::new(),
            quiet: 0,
            return false;
            return self.tok(it);
            return self.use_tree(2, false);
            return;
            return;
            return;
            return;
            return;
            return;
            return;
            return; // a line comment is open: nothing more may go on this line
            rng: Rng::new(seed),
            self.after_do(col, "in");
            self.binder();
            self.binder();
            self.close(")");
            self.close("}");
            self.close("}");
            self.decl(2);
            self.depth_budget = 3;
            self.depth_budget = 4;
            self.depth_budget = 6;
            self.depth_budget = self.rng.below(4);
            self.ended();
            self.expr();
            self.expr();
            self.expr();
            self.header_line();
            self.level_params();
            self.level_params();
            self.line_has_token = true;
            self.line_has_token = true;
            self.maybe_comment();
            self.member(false);
            self.member(false);
            self.member(false);
            self.member(false);
            self.member(k == 0);
            self.member_start = true;
            self.must_break = true;
            self.newline_to(b);
            self.newline_to(c);
            self.newline_to(c);
            self.newline_to(c);
            self.open("(");
            self.open("{");
            self.open(&format!("{path}.{{"));
            self.raw(" ");
            self.raw(" ");
            self.raw("-- a file header\n");
            self.raw("-- standalone comment");
            self.raw("\n  -- trailing words\n");
            self.raw("\n"); // a blank line between top-level declarations
            self.raw(c);
            self.raw(c);
            self.raw(if self.line_has_token { "  " } else { "" });
            self.raw(s);
            self.raw(s);
            self.rng.pick(DIMS)
            self.seq(1);
            self.tok(",");
            self.tok(":");
            self.tok(":");
            self.tok("=");
            self.tok("=");
            self.tok("abbrev");
            self.tok("as");
            self.tok("in");
            self.tok("mod");
            self.tok("pub");
            self.tok("pub");
            self.tok("pub");
            self.tok("unfoldable");
            self.tok("unfoldable");
            self.tok("unfolding");
            self.tok("use");
            self.tok("|");
            self.tok("→");
            self.tok(c);
            self.tok(d);
            self.tok(e);
            self.tok(g);
            self.tok(l);
            self.tok(m);
            self.tok(s);
            self.tok(x);
            self.tok(x);
            self.tok(x);
            self.tok(y);
            self.tuple();
            Some(k) => self.col = s[k + 1..].chars().count(),
            true => ("⦃", "⦄"),
            true => self.name(),
            uses,
            uses: &[],
            while begun && col > *self.blocks.last().unwrap() + 1 && self.rng.chance(40) {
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
            } else if k > 0 && self.rng.chance(10) {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            } else {
            }),
            };
        (self.col, self.blocks, self.member_start) = (column, vec![indent], true);
        (self.next() % n as u64) as usize
        // (at the file's own level alone: a `where` block refuses this line, and `blocks` does not say what kind a block is)
        // (directly among a record's fields a `;` would end the block)
        // a closer may also return exactly to the block column when it is the innermost group's
        // the header: `use` and `mod` lines, above every declaration
        // xorshift64*
        b + 1 + self.rng.below(6)
        close
        for _ in 0..1 + self.rng.below(2) {
        for _ in 0..1 + self.rng.below(2) {
        for _ in 0..1 + self.rng.below(2) {
        for _ in 0..1 + self.rng.below(3) {
        for _ in 0..col {
        for _ in 0..depth {
        for _ in 0..given {
        for _ in 0..n {
        for _ in 0..self.rng.below(4) * usize::from(self.uses.is_empty()) {
        for k in 0..1 + self.rng.below(3) {
        for k in 0..n {
        for k in 0..n {
        for k in 0..n {
        for k in 0..n {
        for k in 0..n {
        for k in 0..n {
        for kind in levels.into_iter().rev() {
        Gen {
        Gen {
        Gen {
        if !first && self.blocks.len() == 1 && self.rng.chance(50) {
        if !from && self.rng.chance(80) {
        if !of_a_block && self.rng.chance(40) {
        if !self.deeper() {
        if !self.deeper() {
        if !self.uses.is_empty() && self.rng.chance(10) {
        if !typed_by_a_block {
        if braced {
        if braced {
        if first && !self.must_break && self.rng.chance(15) {
        if from {
        if n > 0 && self.rng.chance(40) {
        if nest > 0 && self.rng.chance(if in_group { 20 } else { 50 }) {
        if self.blocks.len() == 1 && self.rng.chance(15) {
        if self.deeper() && self.rng.chance(10) {
        if self.deeper() && self.rng.chance(15) {
        if self.depth_budget == 0 {
        if self.must_break {
        if self.must_break {
        if self.must_break || (self.line_has_token && self.rng.chance(7)) {
        if self.quiet > 0 && self.rng.chance(self.quiet) {
        if self.rng.chance(15) && !self.must_break {
        if self.rng.chance(15) {
        if self.rng.chance(15) {
        if self.rng.chance(15) {
        if self.rng.chance(20) {
        if self.rng.chance(20) {
        if self.rng.chance(25) {
        if self.rng.chance(30) {
        if self.rng.chance(30) {
        if self.rng.chance(4 * self.crowd) {
        if self.rng.chance(40) {
        if self.rng.chance(40) {
        if self.rng.chance(40) {
        if self.rng.chance(40) {
        if self.rng.chance(40) {
        if self.rng.chance(40) {
        if self.rng.chance(40) {
        if self.rng.chance(6) {
        if std::mem::take(&mut self.member_start) {
        let (depth, kinds) = (20 + self.rng.below(100), 1 + self.rng.below(4));
        let (open, close) = match self.rng.chance(30) {
        let b = *self.blocks.last().unwrap();
        let b = *self.blocks.last().unwrap();
        let b = *self.blocks.last().unwrap();
        let braced = self.rng.chance(50);
        let c = b + 1 + self.rng.below(col - b);
        let d = if self.rng.chance(20) {
        let e = self.name();
        let enclosing = *self.blocks.last().unwrap();
        let f = self.name();
        let from = self.rng.chance(40);
        let given = self.rng.below(3);
        let k = if first && (k == 11 || k == 12) { 27 } else { k };
        let k = self.rng.below(28);
        let mut levels = Vec::new();
        let mut typed_by_a_block = false;
        let n = 1 + self.rng.below(3);
        let n = 1 + self.rng.below(6);
        let n = 2 + self.rng.below(2);
        let n = self.rng.below(2);
        let n = self.rng.below(4) + usize::from(!data);
        let n = self.rng.below(4);
        let path = match in_group && self.rng.chance(60) {
        let path = self.rng.pick(&["M", "A.B.c", "package.M", "from"]);
        let save = self.depth_budget;
        let semicolons = self.fields_at.last() != Some(&self.brackets);
        let x = self.name();
        match k {
        match s.rfind('\n') {
        match self.rng.below(10) {
        match self.rng.below(4) {
        match self.rng.below(5) {
        match self.rng.below(5) {
        match self.rng.below(5) {
        match self.rng.below(5) {
        match self.rng.below(6) {
        match self.rng.below(7) {
        match self.rng.below(if nest == 0 { 9 } else { 12 }) {
        Rng(seed.wrapping_mul(0x9E37_79B9_7F4A_7C15) | 1)
        self.0 ^= self.0 << 25;
        self.0 ^= self.0 >> 12;
        self.0 ^= self.0 >> 27;
        self.0.wrapping_mul(0x2545_F491_4F6C_DD1D)
        self.blocks.pop().expect("pushed above")
        self.blocks.pop();
        self.blocks.push(enclosing + 1 + self.rng.below(4));
        self.brackets += 1;
        self.brackets -= 1;
        self.close(")");
        self.close(")");
        self.close("]");
        self.close("}");
        self.depth_budget -= 1;
        self.depth_budget = 3;
        self.depth_budget = 4 + self.rng.below(20);
        self.depth_budget = 6;
        self.depth_budget = save.saturating_sub(1);
        self.depth_budget = self.depth_budget.min(2);
        self.ended();
        self.expr();
        self.expr();
        self.expr();
        self.expr();
        self.expr();
        self.glued(".");
        self.glued(".");
        self.line_has_token = false;
        self.line_has_token = true;
        self.line_has_token = true;
        self.line_has_token = true;
        self.maybe_comment();
        self.member(false);
        self.member_start = true;
        self.must_break = false;
        self.newline_to(b);
        self.newline_to(c);
        self.next() % 100 < percent
        self.open("(");
        self.open("(");
        self.open("[");
        self.open("{");
        self.open(open);
        self.out.push_str(s);
        self.pop_block();
        self.push_block();
        self.push_block();
        self.quiet = [100, 99, 90][self.rng.below(3)];
        self.raw("\n");
        self.raw("\n");
        self.raw("\n");
        self.raw(s);
        self.raw(s);
        self.raw(word);
        self.rng.pick(NAMES)
        self.telescope(n);
        self.tok(":");
        self.tok(":");
        self.tok("=");
        self.tok("c.first.second");
        self.tok("do");
        self.tok("let");
        self.tok("open");
        self.tok("use");
        self.tok("where");
        self.tok("x");
        self.tok("λ");
        self.tok(d);
        self.tok(e);
        self.tok(f);
        self.tok(if data { "data" } else { "record" });
        self.tok(if from { "from" } else { "use" });
        self.tok(path);
        self.tok(path);
        self.tok(s);
        self.tok(x);
        std::mem::take(&mut self.out)
        std::mem::take(&mut self.out)
        std::mem::take(&mut self.out)
        true
        xs[self.below(xs.len())]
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
        }
        } else if self.line_has_token {
        } else if self.rng.chance(3 * self.crowd) {
        } else if self.rng.chance(30) {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        };
        };
        };
    "!",
    "+-comm",
    "[[_]]",
    "[]",
    "A",
    "B",
    "even?",
    "f",
    "g",
    "is-equiv",
    "p",
    "suc",
    "x",
    "x=y",
    "xs",
    "y",
    "zero",
    "«--x»",
    "«in»",
    "α₁",
    "ℕ",
    "∣◌∣",
    "∷◌",
    "⊥",
    "◌+◌",
    "◌∷◌",
    // ---- layout blocks
    // ---- low level
    // ---- the grammar
    /// `[unfoldable] [pub] use tree`, such a line with no brackets, or `[pub] mod Name`.
    /// `a.b.c [as d]` or `a.b.{tree, …}`. (No `syntax ⟦◌⟧`: a file that brings syntax is formatted with its plug-in
    /// `do` block, which that token ends wherever it stands.
    /// `open e use x, y as z, k.{a}`, or with outer braces.
    /// `word`, which is `where`, `in` or `=`, after a `do` block whose statements stood at `col`: it
    /// A `do` block, and the column of its statements. What follows it is the caller's care.
    /// a break is pending before the next token (after a line comment)
    /// A continuation break: some column strictly right of the innermost block's.
    /// A definition whose body is a deep nest: applications and tuples, each the last or the first piece of the one around it.
    /// A term that begins at `column` of a line which is indented by `indent`.
    /// A token that must directly follow the previous one (the binder dot).
    /// After a layout keyword: open a block whose members sit right of the enclosing one.
    /// alone.)
    /// An expression that a closer or a separator of the bracket around it follows: it may end in a
    /// begins a line, right of the block around and not right of the statements.
    /// column of the next character on the current line
    /// comments are this many times as frequent; above 1, several may stand in one gap
    /// Emit one token, possibly after a random continuation break, with random spacing.
    /// for each open `record { … }`, how many brackets are open where its fields stand
    /// how many brackets are open (no layout inside, but lines must stay right of the block)
    /// instead stay on the keyword's line).
    /// member column of each open layout block
    /// One item; a brace group (`{x = e}`, `{ℓ, …}`) only after a head, as arguments are.
    /// Opens the brackets of an implicit binder or argument, and gives their closer.
    /// out of a hundred places for a comment, how many are passed over
    /// Start a block member: a new line at exactly the block's column (the first member may
    /// The marks of a definition or of a `mutual` block, in their one order; `pub` is for a definition alone.
    /// the next token starts a block member: it goes exactly where the cursor is
    /// uses of imported syntax, which may stand for an item. A program with some has no header of its own
    blocks: Vec<usize>,
    brackets: usize,
    col: usize,
    crowd: u64,
    depth_budget: usize,
    fields_at: Vec<usize>,
    fn after_do(&mut self, col: usize, word: &str) {
    fn atom(&mut self) {
    fn bar_group(&mut self, mut one: impl FnMut(&mut Self)) {
    fn binder(&mut self) {
    fn binder_names(&mut self) {
    fn close(&mut self, s: &str) {
    fn cof(&mut self) {
    fn cof_atom(&mut self) {
    fn continuation_col(&mut self) -> usize {
    fn data_or_record(&mut self, data: bool) {
    fn decl(&mut self, nest: usize) {
    fn deeper(&mut self) -> bool {
    fn dim(&mut self) {
    fn do_(&mut self) -> usize {
    fn ended(&mut self) {
    fn glued(&mut self, s: &str) {
    fn header_line(&mut self) {
    fn item(&mut self, first: bool) {
    fn lam(&mut self) {
    fn let_(&mut self) {
    fn level(&mut self) {
    fn level_atom(&mut self) {
    fn level_params(&mut self) {
    fn line(&mut self) {
    fn marks(&mut self, of_a_block: bool) {
    fn maybe_comment(&mut self) {
    fn member(&mut self, first: bool) {
    fn name(&mut self) -> &'static str {
    fn newline_to(&mut self, col: usize) {
    fn open(&mut self, s: &str) {
    fn open_implicit(&mut self) -> &'static str {
    fn open_line(&mut self) {
    fn pattern(&mut self) {
    fn pop_block(&mut self) {
    fn push_block(&mut self) {
    fn raw(&mut self, s: &str) {
    fn seq(&mut self, n: usize) {
    fn sig_and_defs(&mut self, nest: usize) {
    fn telescope(&mut self, n: usize) {
    fn tuple(&mut self) {
    fn use_tree(&mut self, nest: usize, in_group: bool) {
    Gen::new(seed).program()
    line_has_token: bool,
    member_start: bool,
    must_break: bool,
    out: String,
    pub fn below(&mut self, n: usize) -> usize {
    pub fn chance(&mut self, percent: u64) -> bool {
    pub fn crowded_with_comments(seed: u64) -> Gen {
    pub fn expr(&mut self) {
    pub fn nest(&mut self) -> String {
    pub fn new(seed: u64) -> Gen {
    pub fn new(seed: u64) -> Rng {
    pub fn next(&mut self) -> u64 {
    pub fn pick<'a>(&mut self, xs: &[&'a str]) -> &'a str {
    pub fn program(&mut self) -> String {
    pub fn term(&mut self, column: usize, indent: usize) -> String {
    pub fn tok(&mut self, s: &str) {
    pub fn with_uses(seed: u64, uses: &'static [&'static str]) -> Gen {
    pub rng: Rng,
    quiet: u64,
    uses: &'static [&'static str],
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
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A generator of random surface programs for the formatter's property tests: the constructs of
//! indentation, optional separators, comments and blank lines. Deterministic per seed; no dependencies.
//! the grammar except a plug-in's syntax, laid out with random (but layout-correct) line breaks,
/// Writes tokens with random spacing and layout-correct random line breaks.
];
const DIMS: &[&str] = &["i", "j", "k"];
const LEVELS: &[&str] = &["ℓ", "ℓ'", "α"];
const NAMES: &[&str] = &[
const OPS: &[&str] = &["◌+◌", "◌∷◌", "if_then_else_", "[[_]]", "◌!"];
const PATHS: &[&str] = &["M", "Data.Nat", "A.B.c"];
const QNAMES: &[&str] = &["M.f", "Data.Nat.◌+◌", "A.B.c", "M.«do».f", "package.l.M.f"];
impl Gen {
impl Rng {
pub fn program(seed: u64) -> String {
pub struct Gen {
pub struct Rng(u64);
}
}
}
}
