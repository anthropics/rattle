












































































































































































                            if Numeral::read(&src[start..seg_start - 1]).is_some() =>
                            return Err(self.finds(seg_start - 1, || Finding::NumeralWithAFraction));
                            return Err(self.too_large_for_a_projection(seg_start - 1, seg));
                            return Err(self.too_large_for_a_projection(start, word));
                        .find('\n')
                        .map_err(|why| self.numeral_ill_formed(start + 1, why))?
                        .map_or(self.src.len(), |k| start + k);
                        .small()
                        // (in a record's braces a `;` is the record's)
                        _ => {}
                        continue;
                        end,
                        escaped = true;
                        kind => !kind.closes_bracket(),
                        marks.push((end, ")"));
                        marks[at].1 = "(";
                        None => {
                        place.map_or(TokKind::ProjName, TokKind::ProjNum),
                        return Err(self.dashes_begin_no_comment(start));
                        return Err(self.finds(seg_start, || Finding::DashesWantASpace));
                        Some(n) => TokKind::ProjNum(n),
                        start,
                        TokKind::BigNumeral => {
                        TokKind::Numeral(_) | TokKind::BigNumeral
                        TokKind::RBrace | TokKind::Semi => marks[at..].iter().any(|m| m.1 == ";"),
                        TokKind::VClose | TokKind::Comma | TokKind::Rw(Rw::Bar) => false,
                        {
                        }
                        }
                        }
                    "in a numeral each `_` must stand alone between two digits: write `{lower}{mended}`"
                    "to put a brace before a name that begins with `-`, leave a space: `{ -`",
                    (false, false) => self.finds(start, || Finding::NameWithAMark),
                    (true, true) => self.finds(start, || Finding::NameWithTheMarkZero),
                    );
                    .is_some_and(|t| t.kind == TokKind::Dot && t.span.end as usize == start) =>
                    // (`n@0`, `1@1`: nothing that antt's surface print writes)
                    // (a closer of another kind: most often the `until` itself, after a bracket that the author forgot to close)
                    // (a comment left open is read to the end of the text, and its characters are
                    // (right after `{!`, after the closer of imported syntax, or where a stretch begins)
                    // a segment is a name, or the number of a positional field, `p.0`: not where all that stands before
                    // looked at first: a hidden one in its `-}` may be why it is open)
                    // the dot is a numeral, which has no fraction, and not a comment opener
                    _ => self.bad_char(start, '@'),
                    character: crate::parse::quoted(&self.src[end..end + c.len_utf8()]),
                    closed?;
                    crate::parse::noting(&mut e.message, Note::WrittenSoElsewhere { written });
                    earlier: imported(other),
                    earlier_at: None,
                    end = seg_end;
                    if !dashes_begin_a_comment(self.src, start) {
                    if brackets {
                    if seg.starts_with("--") {
                    if with_an_escape {
                    let (seg_end, with_an_escape) = self.scan_segment(seg_start)?;
                    let brackets = match all[k + 1].kind {
                    let closed = self.block_comment();
                    let code = |it: &&str| !it.starts_with("--") && !it.starts_with("{-");
                    let line = self.src[self.no_use_before..].lines().next();
                    let place = atoms::as_a_place(&atoms::canonical(&self.src[start + 1..end]));
                    let seg = &src[seg_start..end];
                    let seg_start = end + 1;
                    let start = self.pos;
                    let start = self.pos;
                    let words = line.into_iter().flat_map(|it| it.split(' '));
                    let written = crate::parse::quoted("...");
                    marks.push((t.span.start, ""));
                    match word_kind(seg).map_err(|why| self.numeral_ill_formed(seg_start, why))? {
                    None => return Err(a_closer_amiss(src, until, t, None)),
                    None => TokKind::ProjName,
                    open += usize::from(kind.opens_bracket());
                    open -= usize::from(kind.closes_bracket());
                    open.push(marks.len());
                    qualified = true;
                    return Err(self.finds(end, || Finding::EscapeSetTightAfterAPart));
                    return Err(self.finds(end, || Finding::PartSetTightAfterAnEscape));
                    return Err(self.finds(start + 1, || Finding::DashesWantASpace));
                    return Ok(());
                    return self.a_segment(at, end, escaped);
                    return Some((off, atom, what));
                    return TokKind::Rw(Rw::From);
                    return words.take_while(code).any(|it| it == "use");
                    second: imported(s),
                    self.check_comment_text(start)?;
                    self.check_comment_text(start)?;
                    self.comment(start);
                    self.comment(start);
                    self.emit_name(
                    self.line += 1;
                    self.line_start = self.pos;
                    self.listing = Some(line);
                    self.newlines += 1;
                    self.out.toks.last().map(|t| t.kind),
                    self.pos += 1;
                    self.pos = self.src[start..]
                    Some((kind, _)) if kind.closer() == Some(t.kind) => {}
                    Some(opener) => return Err(a_closer_amiss(src, until, t, Some(opener))),
                    Some(read) => match read
                    Some(TokKind::Numeral(_) | TokKind::BigNumeral | TokKind::Rw(Rw::Underscore))
                    text: crate::parse::quoted(own),
                    {
                    }
                    }
                    }
                    }
                    }
                    },
                    };
                "a grown piece does not start where the tokens end"
                "a grown piece's generated names do not start where the table's end"
                && !(self.out.toks.last())
                && let Some((end, comment)) = comment_at(self.src, start)
                && self.peek_at(start + 1).is_some_and(|c| c.is_ascii_digit()) =>
                ' ' => self.pos += 1,
                '-' if self.src[self.pos..].starts_with("--") => {
                '\n' => {
                '{' if self.src[self.pos..].starts_with("{-") => {
                (*limb, carry) = (scaled % LIMB, scaled / LIMB);
                (p.generated_before, &p.generated)
                (refusal.message).advise_perhaps(
                (self.out.syntax.iter()).position(|s| s.word.as_deref() == Some(&src[start..end]))
                )
                );
                );
                ..Tokens::default()
                .find_map(|p| p.generated.get(n.checked_sub(p.generated_before)? as usize))
                .is_some_and(|c| is_name_char(c) || c == ESCAPE_CLOSE)
                .is_some_and(|next| next.kind == TokKind::Rw(Rw::Package))
                .is_some_and(|rest| rest.trim_start_matches(' ') == &*self.open),
                // (a binder's dot follows, or a group's, `a.b.{c, d}`: it is the next token)
                // (a numeral or `_`: antt's surface print marks those with 0 alone, and nothing else with 0)
                // (what cannot be read is then refused as part of the line)
                _ => return Ok(()),
                _ => return self.a_segment(at, end, escaped),
                _ => {}
                atom.len()
                break;
                break; // inside a hole `!}` closes it and is its own token
                carry /= LIMB;
                character: crate::parse::quoted(&self.src[at..at + c.len_utf8()]),
                end += c.len_utf8();
                end = self.scan_run(end)?;
                end = t.span.end;
                Err(_) => {
                Err(e)
                false => self.digits.into(),
                false => to = mid,
                Finding::OpenerOfTwoSyntaxes {
                format!(
                format!("a numeral's prefix is written in lower case: write `{lower}{digits}`")
                format!("{read_as}, and `{c}` is not a digit there: mend it, {or_a_name}")
                format!("{read_as}, and it has no digits: add some, as in `{lower}0`, {or_a_name}")
                from,
                if !self.src[at..end].ends_with(HOLE) {
                if crate::habits::way("...").is_some() && self.src[start..].starts_with("...") {
                if escaped {
                if heads_it && !self.in_a_bracket() && self.a_use_follows(line, end) {
                if let Some(what) = not_a_name(atom) {
                if self.peek_at(end) != Some(ESCAPE_OPEN) {
                if word.starts_with("--") {
                kind => {
                kind if kind.closes_bracket() && open == 0 => return false,
                kind if open == 0 && ends_the_look_for_a_use(kind) => return false,
                last.trailing.0 = self.out.trivia.len() as u32 - 1;
                let (end, escaped) = self.scan_segment(start + 1)?;
                let (line, heads_it) = self.begun(Rw::From, start);
                let after = &self.src[start + 1..];
                let digits = after.bytes().take_while(u8::is_ascii_digit).count();
                let kind = match Numeral::read(word) {
                let mut e = self.finds(start, || Finding::DotByItselfHasNoUse);
                let p = self.piece_of(t)?;
                let reads_otherwise = matches!(
                let scaled = *limb * scale + carry;
                let word = &self.src[start + 1..end];
                limbs.push(carry % LIMB);
                match open.pop() {
                None | Some(' ' | '\n' | '{') => break,
                Ok(())
                Ok(())
                Ok(())
                Ok(())
                Ok(false) => return false,
                Ok(true) => {}
                open.last().map(|o| o.1),
                open.push((t.kind, t.span));
                opener: crate::parse::quoted(innermost.text(src)),
                piece.base as usize,
                piece.generated_before as usize,
                return Err(at);
                return Err(match (&after[..digits] == "0", reads_otherwise) {
                return Err(self.bad_char(end, c));
                return Err(self.finds(at, || Finding::EmptyEscape));
                return Err(self.finds(at, || Finding::EscapeNotClosed));
                return Err(self.finds(at, || Finding::OwnSegmentEscaped {
                return Err(self.finds(at, || Finding::QuestionMarkEscaped));
                return Err(self.finds(at, || Finding::UnderscoreEscaped));
                return Err(self.finds(end, || Finding::NotInAnEscapedName {
                return Err(self.finds(start, || Finding::EscapeCloserWithNoOpener));
                return false;
                return None;
                return Ok(Some(at));
                return Ok(t.span.start as usize);
                return Some((Span::new(start, end), Passed::Comment(comment)));
                return Some((Span::new(start, end), Passed::Text));
                return Some(at);
                return Some(r);
                return TokKind::Rw(Rw::From);
                self.at = end;
                self.at = end;
                self.emit(kind, start, end);
                self.emit(TokKind::Dot, start, start + 1);
                self.emit(TokKind::Dot, start, start + 1);
                self.emit(TokKind::HoleOpen, start, start + 2)
                self.emit(TokKind::LBrace, start, start + 1)
                self.emit(TokKind::Numeral(n.into()), start, end)
                self.emit(TokKind::RBrace, start, start + 1)
                self.emit(TokKind::Rw(Rw::Rest), start, start + 2);
                self.generated.len(),
                self.holes += 1;
                self.listed += 1;
                self.listed = self.listed.saturating_sub(1);
                self.listing = Some(self.begun(Rw::From, start).0);
                self.toks.len(),
                self.word_of_a_listing(kind, start, end)
                Some(_) => return Err(self.no_segment_follows(end)),
                Some(c) if !ends && (is_name_char(c) || c == ESCAPE_OPEN) => {
                Some(c) if is_forbidden(c) => return Err(self.bad_char(end + 1, c)),
                Some(c) if is_name_char(c) || c == ESCAPE_OPEN => {
                Some(HOLE) => {}
                src,
                syntax: syntax.to_vec(),
                t.kind,
                text: crate::parse::quoted(numeral),
                TokKind::Rw(Rw::Do) => {
                TokKind::Rw(Rw::Use) => return open == 0,
                TokKind::SyntaxOpen | TokKind::SyntaxBody | TokKind::SyntaxClose
                TokKind::VClose if let Some(at) = open.pop() => {
                TokKind::VSep if end > span.start => marks.push((end, ";")),
                true => from = mid + 1,
                true => self.digits.replace('_', "").into(),
                until,
                until: ending(until),
                word: crate::parse::quoted(written),
                | TokKind::HoleClose
                | TokKind::HoleOpen
                | TokKind::LBrace
                | TokKind::LInstance
                | TokKind::RBrace
                | TokKind::RInstance
                | TokKind::Rw(Rw::LBrack)
                | TokKind::Rw(Rw::RBrack)
                || self.out.toks.last().map(|t| t.kind) == Some(TokKind::Rw(Rw::Use)) =>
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
                }));
                }));
                });
                };
            "" => {
            "_" => {
            "`{name}` is one name; to write `{part}` itself beside a `_`, put a space between them"
            "`{}` is {}; if it was meant as a name, rename it{}",
            "numbers below the mark"
            && !atoms::alternates(&atoms::canonical(written))
            && !escaped
            && !first_escaped
            && !self.out.syntax.is_empty()
            && (last.kind.is_virtual() || last.kind == TokKind::Eof)
            && (segments(src, Span::new(start, end)).next())
            && behind_use
            && let Some((end, comment)) = comment_at(src, at)
            && let Some(k) =
            && let Some(k) = self.opener_at(start)
            && let Some(next @ ('-' | '!')) = self.peek_at(body)
            && word_kind(&src[start..first_end]) == Ok(TokKind::Rw(Rw::Package));
            && written.contains(HOLE)
            '"' => self.text(start)?,
            '(' => self.emit(TokKind::LParen, start, start + 1),
            ')' => self.emit(TokKind::RParen, start, start + 1),
            ',' => self.emit(TokKind::Comma, start, start + 1),
            '.' => self.dot(start)?,
            ';' => self.emit(TokKind::Semi, start, start + 1),
            '@' if (self.src[..start].chars().next_back())
            'b' if let Some((end, n)) = byte_at(self.src, start) => {
            '{' => self.emit(TokKind::LBrace, start, start + 1),
            '{' if self.in_a_list_of_fields()
            '{' if self.peek_at(start + 1) == Some('!')
            '}' => {
            '⦃' => self.emit(TokKind::LInstance, start, start + c.len_utf8()),
            '⦄' => self.emit(TokKind::RInstance, start, start + c.len_utf8()),
            (_, Some((_, name, _))) => name,
            (bad || glued_punctuation(name).is_some()).then_some((Place::of(t), name))
            (self.grown.iter())
            (self.out.spelled_otherwise).push((start as u32, spelled.into(), true));
            (Some((_, g)), _) => &g.text,
            (t.leading, t.trailing) = ((0, 0), (0, 0));
            (TokKind::Name, "*", Some(_)) => self.a_glob_behind_use(),
            (TokKind::Name, "from" | "*") | (TokKind::Rw(Rw::Open | Rw::Use), _) => {
            (TokKind::Name, "from", None) if self.a_hosts_line && self.out.toks.is_empty() => {
            (TokKind::Name, "from", None) if self.of_a_file && start >= self.no_use_before => {
            (TokKind::Rw(Rw::Open), ..) => self.listing = Some(self.begun(Rw::Open, start).0),
            (TokKind::Rw(Rw::Use), _, Some(line)) => line.used = true,
            ));
            );
            );
            );
            *open += i32::from(t.kind.opens_bracket()) - i32::from(t.kind.closes_bracket());
            *self = live.clone();
            .char_indices()
            .filter(|(_, s)| s.word.is_none() && rest.starts_with(&*s.open))
            .filter_map(|it| (!it.1.ends_with(' ')).then_some(it.0))
            .find(|&(_, c)| is_forbidden(c))
            .find(|(_, r)| *r == self)
            .flat_map(|it| &**it)
            .get()
            .into_iter()
            .is_none_or(|t| t.line < line || matches!(t.kind, TokKind::Rw(Rw::Where | Rw::Mutual)));
            .is_some_and(|(_, escaped)| escaped)
            .iter()
            .last()
            .map(|(k, _)| k)
            .map_or("from", |(s, _)| *s)
            .max_by_key(|(_, s)| s.open.len())
            .then(|| format!("{ESCAPE_OPEN}{}{ESCAPE_CLOSE}", self.spelling()))
            // (`x@1`, with no space, is the mark that antt prints on a name which a nearer name of its spelling hides, and `_@0` the one on a field whose label,
            // (a name written escaped is not held to the rule, nor is that of a syntax behind a word, `sum [◌]`)
            // (a numeral that is not well formed, `0x.f`, has no kind. It counts as a name, which nothing is bound under)
            // (as in `use A.{-x, y}`)
            // (behind a field in the list of an `open` line)
            // (inside a hole `!}` closes it and is its own token, as after a run; and `--` begins a comment)
            // (its segments also spell generated names, `Sg.tail_pair_0`: no check of their parts)
            // (right after a dot stands a group's brace: `use M.{!}` brings the name `!`)
            // (the list of an `open` line: no other `use` has a brace behind it)
            // (the one word that is not reserved)
            // (whether it stands in a pattern is not known here)
            // bare, would be read as something else: no surface syntax)
            // line's end would go as this one went. (So a line is looked through once, however many it holds.)
            // No later `"` of the line is closed either: a backslash took each along, so from each the look to the
            // on the line of the previous token, with nothing between: it trails that token
            10 => b.is_ascii_digit() || b == b'_',
            [b'0', b'b' | b'B', ..] => (2, "binary"),
            [b'0', b'o' | b'O', ..] => (8, "octal"),
            [b'0', b'x' | b'X', ..] => (16, "hexadecimal"),
            [b'0'..=b'9', ..] => (10, "decimal"),
            [before @ .., open] if open.kind == TokKind::LParen => before,
            _ => "a reserved word".to_string(),
            _ => b.is_ascii_alphanumeric() || b == b'_',
            _ => kind,
            _ => MadeFor::SomethingElse,
            _ => None,
            _ => return None,
            _ => self.span(t).text(src),
            _ => {
            _ => {}
            _ => {}
            _ if t.is_inserted() => crate::ast::BinderId::inserted(t.0),
            a_hosts_line: false,
            all = before;
            assert_eq!(
            assert_eq!(
            assert_eq!(piece.base, self.end(), "the two streams have parted");
            at += 1;
            at += 1;
            at += 2;
            at += 2;
            at += close.len();
            at += open.len();
            at = end;
            at = end;
            at,
            atoms::Piece::Atom(atom) => {
            atoms::Piece::Hole => HOLE.len_utf8(),
            bad_part_message(name, part, &what)
            base,
            before => before,
            before: crate::parse::quoted(before.encode_utf8(&mut [0; 4])),
            begins_behind_use: false,
            brackets: (0, 0),
            c => return Err(self.bad_char(start, c)),
            c if is_name_char(c) || c == ESCAPE_OPEN => self.name(start)?,
            closer: crate::parse::token_of(t.kind, t.span.text(src)),
            col,
            col: 0,
            col: src[line_start as usize..at.start as usize].chars().count() as u32,
            comment: next == '-',
            counted: (0, 0),
            crate::parse::noting(&mut e.message, Note::SlipOfForm { slip });
            decimal.push_str(&format!("{limb:09}"));
            depth += 1;
            depth += 1;
            depth -= 1;
            depth -= 1;
            e
            end + self.out.syntax[k].close.len(),
            end += c.len_utf8();
            end = self.scan_escape(end)?;
            end,
            ESCAPE_CLOSE => {
            escaped = true;
            false => &self.out.syntax[..],
            false => &self.piece_of(t)?.spelled_otherwise,
            false => ReadAlone::MalformedNumeral,
            false => self.emit(kind, start, end),
            false => word_kind(written).unwrap_or(TokKind::Name),
            false => {
            false if let Some((_, name, _)) = self.was_inserted(t) => return Some((name, false)),
            first_end + 1
            for limb in &mut limbs {
            format!(", or write it escaped wherever it is a name: `{name}`")
            format!("`{word}` is read as a numeral in {in_words}, since it begins `{prefix}`");
            g.tok.0 += base;
            generated,
            generated_before,
            guests,
            hole if hole.starts_with('?') => {
            holes: 0,
            if !t.kind.is_virtual() {
            if ahead.skip().is_err() || ahead.the_listing_has_ended() {
            if c == '!' && self.holes > 0 && self.peek_at(end + 1) == Some('}') && end > at {
            if depth == 0 {
            if depth == 0 {
            if is_name_char(c) {
            if last.trailing.0 == last.trailing.1 {
            if let Some(c) = digits.chars().find(|&c| c != '_' && !c.is_digit(base)) {
            if let Some(end) = self.quotes.text_at(self.src, start) {
            if matches!(comment, Comment::Block { closed: false }) {
            if matches!(text[start], b'-' | b'{')
            if name.starts_with(ESCAPE_OPEN) || name.contains([' ', '(', '{']) {
            if open.is_empty() && !syntax && t.kind != TokKind::Eof && t.span.text(src) == until {
            if s.as_bytes()[0] == word.as_bytes()[0] && s == word {
            if self.peek_at(end) != Some(ESCAPE_OPEN) {
            if self.src[start + 2..].starts_with(|c: char| !c.is_whitespace()) {
            if t.kind.opens_bracket() {
            in_the_header: false,
            kept.clone()
            kind,
            kind: TokKind::Name,
            kind: TokKind::Name,
            last.trailing.1 = self.out.trivia.len() as u32;
            leading: (0, 0),
            leading: (0, 0),
            leading: (self.pending as u32, t),
            let (_, part, what) = part_not_a_name(name).expect("it has such a part");
            let (base, digits) = (256, word);
            let (s, r) = RESERVED[of_its_length.trailing_zeros() as usize];
            let after = &self.src[end..];
            let at = self.src.len();
            let bad = atoms::has_a_hole(name) && part_not_a_name(name).is_some();
            let character = crate::parse::quoted("@");
            let ends = self.holes > 0 && after.starts_with("!}") || after.starts_with("--");
            let last = self.out.toks.last_mut().expect("nonempty");
            let mid = from + (to - from) / 2;
            let mut carry = (eight.iter()).fold(0, |n, &d| n * u64::from(self.base) + u64::from(d));
            let mut e = self.finds(at, || Finding::UnexpectedCharacter { character });
            let mut refusal = unterminated_comment(start);
            let name = t.span.text(src);
            let scale = u64::from(self.base).pow(eight.len() as u32);
            let seen = ahead.out.toks.len();
            let slip = crate::habits::Slip::AsPattern;
            let Some(c) = self.peek() else { return Ok(()) };
            let start = self.at;
            let syntax = matches!(
            let why = said_by_antt_text(&fault.why);
            let why = said_by_antt_text(&message);
            line,
            line,
            line: 0,
            line: self.line,
            line_start: line_start as usize,
            listed: 0,
            listing: None,
            Made::Abbrev => MadeFor::AnAbbrevOfABlock,
            Made::Form(_) => MadeFor::AnUnfoldIn,
            Made::Unfolding => MadeFor::ABody,
            Made::Where => MadeFor::AFunctionOfAWhereBlock,
            marks.push((end, ")"));
            marks[at].1 = "(";
            match ahead.out.toks[seen].kind {
            match ahead.token() {
            match c {
            match self.grown.get(mid)?.base <= t.0 {
            match self.peek_at(end + 1) {
            match self.peek_at(end) {
            match t.kind {
            new()
            newlines: 0,
            no_use_before: 0,
            None => crate::ast::BinderId::at(self.span(t)),
            None => Ok(()),
            None => self.get_grown(t),
            None => self.open.to_string(),
            None => self.out.toks.is_empty() && self.begins_behind_use,
            None => self.span(t).text(src),
            None => text == &*self.open,
            None | Some(' ' | '\n' | '{') => {
            not_drawn: said,
            numeral: crate::matter::parse::Token::Numeral {
            of_a_file: false,
            of_its_length &= of_its_length - 1;
            out: Tokens {
            own @ "deriving" => {
            p.generated_before + p.generated.len() as u32
            pending: 0,
            plugins: Some(plugins),
            pos,
            quotes,
            read_as: NumeralReadAs::AProjection,
            refusal
            return &g.text;
            return Err(a_brace_that_is_another_token(s, body, next));
            return Err(a_word_with_no_opener(s, Span::new(start, end)));
            return Err(antt_text_goes_on(
            return Err(self.bad_char(start + i, c));
            return Err(self.finds(at, || Finding::HoleOfNoOperator {
            return Err(self.finds(start, || Finding::PackageAfterUsePackage));
            return Err(SyntaxError::finds(s.item, || {
            return false;
            return match self.digits.contains('_') {
            return None;
            return None;
            return None;
            return None;
            return None;
            return Ok(());
            return Ok(false);
            return Ok(true);
            return self.finds(dot, || Finding::DotAfterANameHasNoUse);
            return self.word_use(start, end, k);
            return Some(end);
            return Some(Ok(Numeral { base, digits }));
            return Some(Ok(Numeral { base, digits }));
            return Some(p);
            return tok;
            return;
            return;
            return;
            Rw::Do => "a reserved word (it opens a `do` block)".to_string(),
            Rw::From => "the beginning of an import here, because a `use` follows it".to_string(),
            Rw::Package => format!("a reserved word ({PACKAGE_STANDS_ONLY})"),
            Rw::Ruleset => "a reserved word (it declares a named list of lemmas)".to_string(),
            Rw::Unfold => "a reserved word (it opens the form `unfold f in e`)".to_string(),
            Rw::Unfoldable | Rw::Abbreviation | Rw::Axiom | Rw::Pub
            self,
            self,
            self,
            self.at += 1;
            self.blank_run();
            self.counted = (self.line_start, 0);
            self.described(),
            self.emit(TokKind::Eof, at, at);
            self.emit(TokKind::HoleClose, start, start + 2);
            self.finds(at, || Finding::ForbiddenCharacter { why })
            self.finds(at, || Finding::UnexpectedCharacter {
            self.finds(start + fault.at, || Finding::QuotedTextIllFormed { why })
            self.generated.append(&mut piece.generated);
            self.grown.push(piece.clone());
            self.holes -= 1;
            self.line += self.src[from..to].bytes().filter(|&b| b == b'\n').count() as u32;
            self.line_start = from + n + 1;
            self.listing = None;
            self.no_use_before = ahead.pos;
            self.none_before = src[at..].find('\n').map_or(src.len(), |k| at + k);
            self.or_escaped()
            self.out.trivia.push(triv);
            self.out.trivia.push(triv);
            self.out.trivia.push(Trivium::Blank(self.newlines - 1));
            self.pending = self.out.trivia.len();
            self.spelled_otherwise.append(&mut piece.spelled_otherwise);
            self.spelled_otherwise.clone_from(&live.spelled_otherwise);
            self.spelled_otherwise.sort_by_key(|e| e.0);
            self.spelling(),
            self.syntax.clone_from(&live.syntax);
            self.syntax_use(start, start + self.out.syntax[k].open.len(), k)?;
            self.toks.append(&mut piece.toks);
            self.trivia.clone_from(&live.trivia);
            Some('.') if self.peek_at(start + 2) != Some('.') => {
            Some((i, c)) => Err(self.bad_char(start + i, c)),
            Some((n, _)) => crate::ast::BinderId::generated(n),
            Some((n, g)) if g.given => crate::ast::BinderId::given(n),
            Some((spelled, _)) => spelled,
            Some(_) => {
            Some(_) if self.in_a_list_of_fields() => {
            Some(c) if c != '\n' => {
            Some(c) if is_forbidden(c) => Err(self.bad_char(start + 1, c)),
            Some(c) if is_forbidden(c) => return Err(self.bad_char(end, c)),
            Some(c) if is_name_char(c) || c == ESCAPE_OPEN => {
            Some(ESCAPE_CLOSE) => {}
            Some(last) => last == TokKind::Rw(Rw::From),
            Some(tok) => tok,
            Some(TokKind::Rw(Rw::Use)) => self.listing.is_none(),
            Some(word) => (text.strip_prefix(&**word))
            Some(word) => format!("{word} {}", self.open),
            span: at,
            span: at,
            span: Span::new(start, end),
            spelled_otherwise: more.spelled_otherwise,
            src,
            src,
            stack,
            start
            syntax: imported(s),
            SyntaxError::finds(innermost, || Finding::BracketOfAnttTextNeverClosed {
            to,
            TokKind::HoleOpen => Some(TokKind::HoleClose),
            TokKind::LBrace => Some(TokKind::RBrace),
            TokKind::LInstance => Some(TokKind::RInstance),
            TokKind::LParen
            TokKind::LParen => Some(TokKind::RParen),
            TokKind::Name
            TokKind::QName
            TokKind::RParen
            TokKind::Rw(Rw::LBrack) => Some(TokKind::Rw(Rw::RBrack)),
            TokKind::SyntaxClose,
            toks,
            toks.len() < (INSERTED - base) as usize,
            trailing: (0, 0),
            trailing: (0, 0),
            trailing: (t, t),
            true => &[],
            true => &self.spelled_otherwise,
            true => (0, &self.generated),
            true => ReadAlone::Numeral,
            true => self.emit_name(kind, start, end),
            true => TokKind::Name,
            until: ending(until),
            until: ending(until),
            while carry > 0 {
            while self.token()? {}
            word_kind(&src[start..end]).map_err(|why| self.numeral_ill_formed(start, why))?
            {
            {
            {
            {
            | '"'
            | ','
            | '.'
            | ';'
            | '@'
            | '{'
            | '}'
            | '⦃'
            | '⦄'
            | ESCAPE_CLOSE
            | ESCAPE_OPEN
            || !matches!(path.kind, TokKind::Name | TokKind::QName)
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
            } else if c == ' ' || c == '\n' || is_delimiter(c) {
            } else if mended != digits {
            } else if mended.is_empty() {
            } else if t.kind.closes_bracket() {
            } else {
            } else {
            })
            })
            }));
            }));
            },
            },
            },
            };
         place and each part between those places must itself be a name: rename it"
        !goes_on && self.col(self.pos) + u32::from(may_close) <= line.column
        "the name `{name}` has the part `{part}`, which is {what}; in a name `◌` marks an argument \
        && !word.starts_with("b'")
        && let Some(tab) = before.find('\t')
        && word.bytes().all(in_a_name)
        &p.toks[(t.0 - p.base) as usize]
        &self,
        &self,
        &self.trivia[a as usize..b as usize]
        &self.trivia[a as usize..b as usize]
        '(' | ')'
        (((t.0 - p.base) as usize) < p.toks.len()).then_some(p)
        (byte.into_iter()).chain(digits.filter_map(move |c| c.to_digit(self.base)))
        (line, line_start): (u32, u32),
        (Listing { word, column, used }, heads_it)
        (self.generated).extend_from_slice(&live.generated[self.generated.len()..]);
        (self.generated.get(n as usize)).or_else(|| {
        (self.grown.last()).map_or(self.toks.len() as u32, |p| p.base + p.toks.len() as u32)
        (self.handles).extend_from_slice(&live.handles[self.handles.len()..]);
        (self.in_a_block(t)).map_or_else(|| self.text(src, t), |it| &it.1)
        (self.is_wordlike() && self != Rw::Deriving)
        (self.out.syntax.iter().enumerate())
        (self.values()).try_fold(0u32, |n, d| n.checked_mul(self.base)?.checked_add(d))
        (self.was_inserted(t)?.2).map(|(constructor, position, _)| (constructor, position))
        )
        )
        )
        )
        ))
        ),
        );
        );
        *counted = self.out.toks.len();
        *open > 0
        ..Tokens::default()
        .filter(|t| t.kind == TokKind::Name)
        .find_map(|t| {
        .is_none_or(|c| c == ' ' || c == '\n' || (is_delimiter(c) && c != ESCAPE_OPEN))
        .is_some_and(|before| before.ends_with("package."))
        .is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
        // ([`behind_package`]): the loader reads such a path among the libraries alone, and the formatter writes the word again. Inside a group a path
        // (`use package.a.b`: right behind `use` the word is left out of the token, so whoever reads the path sees `a.b`. That the word stood there is asked of the text
        // (`{-` is one token, a comment's opener, and `{!` one, a hole's: by the longest match no `{` stands there, so the opener is not
        // (a character of a host's own text, before a stretch of antt's, may be one that is not drawn)
        // (a host's text has a word of its own for `use`, which is no token here: [`lex_use_tree`])
        // (a use of syntax is three tokens, none of which is looked at)
        // (a virtual token stands, empty, where the token after it starts)
        // (a word that begins imported syntax, held as a reserved word is: not in a dotted name, and not escaped)
        // (few files have any; and escapes are found by place, where a generated name only points)
        // (held to what a comment's text is held to, and for the same reasons)
        // (helper threads share one stream, so the number comes with the place)
        // (in most texts each piece is one token, the label of an `r.f`)
        // (no file of antt's own has any)
        // (none of a byte's characters: 256 is no base that `to_digit` takes)
        // (one of the stream's own tokens asks nothing of the pieces)
        // (one of the stream's own tokens asks nothing of the pieces: a body starts where the
        // (pieces that are not settled have no place in the lists below: not met where an owner hands its tokens over between two terms)
        // (the last piece that begins at or before `t`: they stand in the order of their numbers)
        // (these are kept in the order of their places, so a new one may stand anywhere; few streams have many)
        // (what is left would itself read as a path behind the keyword)
        // `M.N.f`: dots with a name character on both sides join runs into one token (in the list of an `open` line each is a field of its own)
        // first token of the term inside it does, and that one's escape is not the body's)
        // goes on from the group's)
        // is carried in at the lowest. So the time grows with the square of the numeral's length.
        // multiplied by the base to the power of how many were taken (2³² at most, so the product fits a u64), and their value
        // The number is held in limbs of nine decimal digits, lowest first. Digits are taken in eight at a time: every limb is
        // there. Further in, the body is its plug-in's)
        /// ([`behind_package`]). `package` is no segment, and `module` does not contain it.
        /// its `-}` stands in the text that was read. If not, the comment runs to that text's end
        /// texts, joined by dots, are `module`.
        /// The line has `package.` right behind its `use`, so the path begins at the libraries: what [`crate::cst::UseLeaf::rooted`] says of the line's leaves
        /// The segments of the paths of all the groups around the item, the outermost group's first: `L`, `a`, `b` for `use L.{a.b.{syntax ⟦◌⟧}}`. There is at least one. Their
        ahead.emit(TokKind::Rw(Rw::From), end, end);
        ahead.listing = Some(line);
        all = &all[..all.partition_point(|t| !self.minted && t.span.end <= span.end)];
        all[c as usize] = c.is_ascii_graphic() && !is_delimiter(c as char);
        all[RESERVED[k].0.len()] |= 1 << k;
        assert!(
        assert!(n < INSERTED as usize, "a number below the mark");
        at: Span,
        at: usize,
        by: std::sync::Arc::clone(by),
        c += 1;
        c,
        closed: bool,
        closer: crate::parse::token_of(t.kind, t.span.text(src)),
        const LIMB: u64 = 1_000_000_000;
        decimal.into()
        end.map(|_| ()).ok_or_else(|| {
        end: usize,
        escaped: bool,
        Finding::BraceOfASyntaxIsAnotherToken {
        for (k, t) in all.iter().enumerate() {
        for eight in values.chunks(8) {
        for g in &mut generated {
        for limb in limbs.iter().rev() {
        for mut piece in self.grown.take() {
        for t in &lx.out.toks[seen..] {
        for t in &mut toks {
        for t in &self.out.toks[*counted..] {
        format!(
        given,
        Guests {
        Guests { plugins, stack }
        guests: Guests<'s>,
        hint_len: text.len() as u32,
        if !digits.bytes().all(fits) {
        if !more {
        if !self.out.syntax.is_empty()
        if !self.src[end + spaces..].starts_with(&*s.open) {
        if !written.is_ascii()
        if &*s.open == "{"
        if (from.kind, used.kind) != (TokKind::Rw(Rw::From), TokKind::Rw(Rw::Use))
        if *len == src.len() {
        if antt_text::quoted::byte(word).is_some_and(|(len, _)| len == word.len()) {
        if kind == TokKind::Name
        if len.is_none() {
        if let Cow::Owned(spelled) = name_spelled(written) {
        if let Some(&at) = open.first() {
        if let Some((_, g)) = self.generated(t) {
        if let Some((end, _)) = byte_at(src, at) {
        if let Some((i, c)) = src[start..to]
        if let Some((tok, ..)) = self.was_inserted(t) {
        if let Some(message) = forbidden(c) {
        if let Some(n) = self.src[from..to].rfind('\n') {
        if let Some(other) = syntax[..k].iter().find(|o| o.clashes_with(s)) {
        if let Some(p) = counted.filter(|p| p.base == t.0 && !p.toks.is_empty()) {
        if live.grown.len() > 0 || self.toks.len() > live.toks.len() {
        if lower == prefix && digits.split('_').all(of_digits) {
        if matches!(text[at], b'-' | b'{')
        if rooted
        if self.base == 10 {
        if self.counted.0 < self.line_start || self.counted.0 > at {
        if self.holes > 0 && self.src[start..].starts_with("!}") {
        if self.listing.is_some() && self.the_listing_has_ended() {
        if self.newlines == 0 && !self.out.toks.is_empty() && self.pending == self.out.trivia.len()
        if self.newlines >= 2 {
        if self.out.toks.last().is_none_or(|t| t.kind != TokKind::Eof) {
        if self.spelled_otherwise.len() != live.spelled_otherwise.len() {
        if self.spelled_otherwise.len() > escapes {
        if self.syntax.len() != live.syntax.len() {
        if self.trivia.len() != live.trivia.len() {
        if span.start == span.end {
        if src.as_bytes()[at] != b'"' || at < self.none_before {
        if table.is_empty() {
        if table.is_empty() || self.generated(t).is_some() {
        if text[at..].starts_with(b"{-") {
        k += 1;
        kind
        kind,
        len.map(|len| at + len)
        let (a, b) = self.get(t).leading;
        let (a, b) = self.get(t).trailing;
        let (base, in_words) = match word.as_bytes() {
        let (before, table) = match t.ix() < self.toks.len() {
        let (counted, open) = &mut self.brackets;
        let (first_end, first_escaped) = self.scan_segment(start)?;
        let (len, _) = antt_text::quoted::scan(&self.src[start..]).map_err(|fault| {
        let (len, kept) = self.lines.get_or_init(|| (src.len(), new()));
        let (line, column) = toks.get(first).map_or(own, |t| (t.line, t.col));
        let (mut end, mut escaped) = (at, false);
        let (mut from, mut to) = (0, self.grown.len());
        let (mut marks, mut open, mut end) = (Vec::new(), Vec::new(), span.start);
        let (prefix, digits) = word.split_at(if base == 10 { 0 } else { 2 });
        let (Some(line), Some(last)) = (self.listing, self.out.toks.last()) else {
        let (src, to) = (self.src, start + len);
        let (table, at) = (&mut self.out.spelled_otherwise, path.span);
        let [.., from, path, used] = &mut self.out.toks[..] else {
        let a_mark = |t: &&Token| matches!(t.kind, TokKind::Rw(word) if word.is_a_mark());
        let all = self.in_blocks.get()?;
        let base = self.end();
        let before = match &self.out.toks[..] {
        let before = self.src[..start].chars().next_back().unwrap_or(' ');
        let begins = (self.line, self.line_start as u32);
        let behind_use = match before.last().map(|t| t.kind) {
        let body = end + spaces + s.open.len();
        let byte = antt_text::quoted::byte(self.digits).map(|(_, n)| u32::from(n));
        let closed = end.is_some();
        let col = self.col(start);
        let counted = self.grown.get(t.ix().checked_sub(self.toks.len())?);
        let digits = self.digits.chars().filter(move |_| byte.is_none());
        let end = block_comment_end(self.src, start);
        let end = block_comment_end(src, at);
        let end = crate::plugin::extent(self.src, opener, k, &self.out.syntax, self.guests)?;
        let end = src[at..].find('\n').map_or(src.len(), |k| at + k);
        let escaped = table.pop_if(|it| it.0 == at.start);
        let escapes = self.spelled_otherwise.len();
        let first = toks.len() - toks.iter().rev().take_while(a_mark).count();
        let fits = |b: u8| match base {
        let from = self.toks.partition_point(|t| t.span.start < span.start);
        let generated_before = (self.grown.last()).map_or(self.generated.len() as u32, |p| {
        let goes_on = last.line == self.line || self.listed > 0 || self.a_hosts_line;
        let groups: Vec<&str> = digits.split('_').filter(|g| !g.is_empty()).collect();
        let heads_it = toks[..first]
        let inside = at + ESCAPE_OPEN.len_utf8();
        let k = table.binary_search_by_key(&span.start, |e| e.0).ok()?;
        let kind = if qualified {
        let kind = match (kind, &src[start..end]) {
        let kind = match written.contains(ESCAPE_OPEN) {
        let len = antt_text::quoted::extent(&src[at..]);
        let len = match piece {
        let len = self.peek_at(at).map_or(0, char::len_utf8);
        let lower = prefix.to_ascii_lowercase();
        let may_close = !line.used && self.src[self.pos..].starts_with([')', '}', '⦄', ']', '!']);
        let mended = groups.join("_");
        let more = lx.token()?;
        let mut ahead = Lexer::new(self.src, end, begins, syntax, self.guests);
        let mut all = &self.toks[from..];
        let mut decimal = limbs.pop().unwrap_or(0).to_string();
        let mut end = at + self.src.as_bytes()[at..].iter().take_while(plain).count();
        let mut end = first_end;
        let mut end = inside;
        let mut escaped = first_escaped;
        let mut generated = more.generated;
        let mut limbs: Vec<u64> = Vec::new();
        let mut of_its_length = *RESERVED_BY_LENGTH.get(word.len())?;
        let mut open = 0usize;
        let mut qualified = false;
        let mut toks = more.toks;
        let n = self.inserted.numbered(it);
        let n = t.is_inserted().then_some(t.0 & !INSERTED);
        let n = table.binary_search_by_key(&t, |g| g.tok).ok()?;
        let new = || std::sync::Arc::new(crate::span::LineMap::new(src));
        let not_drawn = antt_text::lexer::forbidden_what(before);
        let of = match made {
        let of_digits = |group: &str| !group.is_empty() && group.chars().all(|c| c.is_digit(base));
        let opener = Span::new(start, body);
        let or_a_name = format!("or, for a name, write `«{word}»`");
        let own = (self.line, self.col(start));
        let p = self.grown.get(from.checked_sub(1)?)?;
        let p = self.piece_of(t).expect("a token of this stream");
        let plain = |b: &&u8| **b != b'!' && ASCII_IN_A_NAME.get(**b as usize) == Some(&true);
        let plugins = None;
        let qualified = qualified && src[start..end].contains('.');
        let quotes = Quotes::default();
        let read_as =
        let rest = &self.src[start..];
        let rooted = qualified
        let s = &self.out.syntax[k];
        let said = not_drawn.as_deref().map(said_by_antt_text);
        let said = said_by_antt_text(&why);
        let semi = u32::from(self.kind(TokIx(close.0 - 1)) == TokKind::Semi);
        let Some((made, _)) = Made::at_the_start_of(&self.src[dot + 1..]) else {
        let Some(c) = self.peek() else {
        let spaces = self.src[end..].len() - self.src[end..].trim_start_matches(' ').len();
        let span = self.span(t);
        let span = Span::new(start, start + written.len());
        let spelled = escaped.as_ref().map_or(at.text(self.src), |it| &it.1);
        let src = self.src;
        let start = if rooted && behind_use {
        let start = self.pos;
        let start = self.pos;
        let syntax = match self.in_the_header {
        let t = self.out.trivia.len() as u32;
        let table = match t.ix() < self.toks.len() {
        let text = name_spelled(written);
        let text = self.src.as_bytes();
        let tok = Token {
        let toks = &self.out.toks;
        let triv = Trivium::Comment(Span::new(start, self.pos));
        let used = false;
        let values: Vec<u32> = self.values().collect();
        let written = &self.src[at..end];
        let written = &self.src[start..end];
        Lexer {
        loop {
        loop {
        loop {
        marks
        marks.retain(|m| !m.1.is_empty());
        match &self.src[inside..end] {
        match &self.word {
        match &self.word {
        match (kind, &self.src[start..end], &mut self.listing) {
        match (self.generated(t), self.was_inserted(t)) {
        match (self.src[start..self.pos].char_indices()).find(|&(_, c)| is_forbidden(c)) {
        match c {
        match escaped {
        match self {
        match self {
        match self.generated(t) {
        match self.peek_at(end) {
        match self.peek_at(start + 1) {
        match self.spelled_otherwise(t) {
        match self.toks.get(t.ix()) {
        matches!(
        matches!(
        matches!(
        matches!(Numeral::read(word), Some(Ok(_)))
        matches!(self, Rw::Where | Rw::Mutual | Rw::Do)
        matches!(self, TokKind::VOpen | TokKind::VSep | TokKind::VClose)
        name: &str,
        None
        None
        None
        None
        None
        None => !is_delimiter(c) && !is_forbidden(c),
        None => SyntaxError::finds(Span::at(from), || Finding::AnttTextNeverEnds {
        None => TokKind::Name,
        None => {
        None if word == "?" => TokKind::Hole,
        None if word.starts_with('?') => TokKind::NamedHole,
        of: Option<(u32, usize, usize)>,
        off += len;
        Ok(())
        Ok(())
        Ok(())
        Ok(())
        Ok((end, escaped))
        Ok(end + ESCAPE_CLOSE.len_utf8())
        Ok(end)
        Ok(true)
        opener: crate::parse::quoted(at.text(src)),
        Passed::Comment(comment) => Some((span, comment)),
        Passed::Text => None,
        PassedOver {
        path.kind = TokKind::QName;
        pos: usize,
        RESERVED
        return Err(lx.bad_char(begins.1 as usize + tab, '\t'));
        return Err(SyntaxError::finds(Span::at(0), || Finding::FileTooLarge));
        return None;
        return None;
        return read.map(|n| n.small().map_or(TokKind::BigNumeral, TokKind::Numeral));
        return SyntaxError::finds(t.span, || Finding::CloserOfNothingInAnttText {
        rooted: bool,
        seen = lx.out.toks.len();
        Segment { kind, text, span }
        segments: Box<[PathSegment]>,
        self.0 & INSERTED != 0
        self.0 as usize
        self.blank_run();
        self.check_comment_text(body)?;
        self.counted.0 = at;
        self.counted.1
        self.counted.1 += self.src[self.counted.0..at].chars().count() as u32;
        self.crossed(body, end);
        self.crossed(start, self.pos);
        self.emit(
        self.emit(kind, start, end);
        self.emit(TokKind::SyntaxBody, body, end);
        self.emit(TokKind::SyntaxOpen, start, body);
        self.emit(TokKind::Text, start, to);
        self.escaped().map_or(String::new(), |name| {
        self.finds(at, || Finding::NumeralIllFormed { why: said })
        self.finds(at, || Finding::NumeralTooLargeFor {
        self.finds(dot + 1, || Finding::NameThatAnttMade { of })
        self.finds(start, || Finding::DashesRightAfterACharacter {
        self.get(t).kind
        self.get(t).span
        self.grown.push(Piece {
        self.in_blocks
        self.in_blocks.clone_from(&live.in_blocks);
        self.insert((*self.get(t), self.text(src, t).into(), None))
        self.insert((tok, name.into(), of))
        self.inserted.get(n? as usize)
        self.listed > 0 || (self.listing).is_some_and(|it| it.used && it.word == Rw::Open)
        self.minted = live.minted;
        self.newlines = 0;
        self.newlines = 0;
        self.out.toks.push(Token {
        self.passed_over(name, Some(of), at)
        self.pending = t as usize;
        self.pos = end.unwrap_or(self.src.len());
        self.pos = end;
        self.pos = end;
        self.skip()?;
        self.spelled_otherwise(t)
        self.spelling().chars().all(char::is_alphanumeric)
        self.src.get(at..).and_then(|s| s.chars().next())
        self.src[self.pos..].chars().next()
        self.syntax_use(start, body, k)
        self.toks.extend_from_slice(&live.toks[self.toks.len()..]);
        self.toks.len()
        self.word == other.word && (self.word.is_some() || self.open == other.open)
        Some(&all[all.binary_search_by_key(&t, |it| it.0).ok()?]).filter(|it| !it.1.ends_with(' '))
        Some((&*table[k].1, table[k].2))
        Some((before + n as u32, &table[n]))
        Some((end, Comment::Line))
        Some((end.unwrap_or(src.len()), Comment::Block { closed }))
        Some(Err(
        Some(innermost) => {
        Some(known) => *known,
        Some(match read.is_ok() {
        Some(part) => format!(
        Some(r) => TokKind::Rw(r),
        Some(ReadAlone::Hole)
        Some(ReadAlone::ReservedWord { word })
        Some(ReadAlone::StartOfAComment)
        Some(self.was_inserted(t)?.2?.2)
        Some(TokIx(close.0 - 1 - semi)).filter(|t| self.kind(*t) == TokKind::Rw(Rw::Rest))
        spelled_otherwise: spelled_otherwise.into_iter().collect(),
        src: &'s str,
        start += written.len() + 1;
        syntax: &[SyntaxImport],
        syntax: imported(s),
        SyntaxError::finds(Span::new(at, at + len), finding)
        table.push((at.start, format!("{spelled}.*").into(), escaped.is_some()));
        text: text.into(),
        tok: TokIx(0),
        TokIx(n as u32 | INSERTED)
        TokKind::Semi | TokKind::Rw(Colon | Eq | Where | Mutual | Open | Let | In | Do)
        toks: vec![Token {
        wanted: crate::parse::token_of(wanted, ""),
        while from < to {
        while let [before @ .., last] = all
        while let Some(c) = self.peek_at(end) {
        while let Some(c) = self.peek_at(end).filter(|&c| is_name_char(c) && c != HOLE) {
        while let Some(piece) = live.piece_of(TokIx(self.end())) {
        while of_its_length != 0 {
        while self.at < self.to {
        while self.peek_at(end) == Some('.') && !self.in_a_list_of_fields() {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        {
        |part: &&str| Rw::lookup(part).is_some_and(|rw| !rw.is_wordlike() || rw == Rw::Lambda);
        || (w.ends_with(']') && !w.starts_with('[') && inner(w.chars().rev().nth(1)))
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
        } else if c == '@' {
        } else if escaped {
        } else if let Some(end) = quotes.text_at(src, at) {
        } else if text[at..].starts_with(b"-}") {
        } else if text[at..].starts_with(close) {
        } else if text[at..].starts_with(open) {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        } else {
        })
        })
        })
        })
        })
        })
        })
        }),
        });
        });
        });
        });
        })?;
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        }],
    !w.contains(['_', HOLE]) && w.matches(']').count() > w.matches('[').count()
    #[cfg(test)]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[cold]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ("..", Rw::Rest),
    (":", Rw::Colon),
    ("=", Rw::Eq),
    ("[", Rw::LBrack),
    ("]", Rw::RBrack),
    ("_", Rw::Underscore),
    ("abbrev", Rw::Abbreviation),
    ("as", Rw::As),
    ("axiom", Rw::Axiom),
    ("coe", Rw::Coe),
    ("com", Rw::Com),
    ("data", Rw::Data),
    ("deriving", Rw::Deriving),
    ("do", Rw::Do),
    ("elim", Rw::Elim),
    ("fcoe", Rw::Fcoe),
    ("hcom", Rw::Hcom),
    ("in", Rw::In),
    ("infix", Rw::Infix),
    ("infixl", Rw::Infixl),
    ("infixr", Rw::Infixr),
    ("let", Rw::Let),
    ("mod", Rw::Mod),
    ("module", Rw::Module),
    ("mutual", Rw::Mutual),
    ("open", Rw::Open),
    ("pub", Rw::Pub),
    ("record", Rw::Record),
    ("ruleset", Rw::Ruleset),
    ("tcoe", Rw::Tcoe),
    ("Type", Rw::Type),
    ("unfold", Rw::Unfold),
    ("unfoldable", Rw::Unfoldable),
    ("unfolding", Rw::Unfolding),
    ("use", Rw::Use),
    ("where", Rw::Where),
    ("|", Rw::Bar),
    ("×", Rw::Times),
    ("λ", Rw::Lambda),
    ("→", Rw::Arrow),
    ("↦", Rw::MapsTo),
    ("𝔽", Rw::F),
    ("𝕀", Rw::I),
    (antt_text::show::ROOT_WORD, Rw::Package),
    (name.split('_').filter(|part| part.len() < name.len())).find(punctuation)
    (src[..at].chars().next_back())
    (toks[..upto].iter().rev())
    (w.starts_with('[') && !w.ends_with(']') && inner(w.trim_start_matches('[').chars().next()))
    (word.as_bytes().first()).is_some_and(u8::is_ascii_alphabetic)
    (word.strip_prefix("?ℓ"))
    (word.strip_prefix('?')).is_some_and(|n| !n.is_empty() && n.bytes().all(|b| b.is_ascii_digit()))
    )
    )
    )
    ) -> Lexer<'s> {
    ) -> Result<(usize, bool), SyntaxError> {
    ) -> TokIx {
    // ([`Tokens::spelled_otherwise`])
    // (a tab before the stretch has no fixed width, so the first line's columns can't be compared with those of later lines)
    // (bytes: in UTF-8 an ASCII character's byte stands for nothing else)
    // (no escape holds a dot)
    // (nobody sees these tokens, so neither their lines nor their columns)
    // (nothing is read at the anchor, an escape neither)
    // (the brackets that are open, each by its kind and its place)
    /// ", or write it escaped wherever it is a name: `«in»`" if the word can be a name, else nothing.
    /// "`in` is a reserved word; if it was meant as a name, rename it", and the escape.
    /// ([`crate::names::NameTable`]), in the order it minted them and with nothing between them but
    /// ([`crate::names::Origin::Generated`], [`crate::names::Origin::Given`]), in rising order of
    /// ([`is_a_printed_level_blank`])
    /// ([`Made::Generated`]).
    /// (tests) For a copy of `live`: adds what `live` has grown by since, each token under its number there.
    /// 0-based physical line and code-point column.
    /// 10, 16, 8 or 2; 256 for a byte literal, `b'a'`, which `digits` holds whole
    /// [`crate::ast::GlobalId`], the field's position, and how many of the pattern's written arguments come before the field.
    /// [`Guests::NONE`] with the thread's budget, for a whole file: the lexer parses a header with a syntax error.
    /// [`Self::scan_segment`]'s answer, unless the segment has holes that do not alternate with parts.
    /// [`Tokens::declared`], in the order of the tokens; the parser sets it
    /// [`Tokens::lines`], with the length of the text
    /// [`Tokens::text`]), and whether it counts as written with an escape ([`Tokens::is_escaped`]). And, on a `use` line, the name of a syntax that stands behind a word, with its one spelling:
    /// [`Tokens::text`].)
    /// [`Tokens::text`]; of a name that is declared at `t` in named blocks, behind their names: `X.f`.
    /// [`Tokens::written`] is the text as it stands. A name that stands in no
    /// [`TokKind::SyntaxBody`] and [`TokKind::SyntaxClose`].
    /// `!}`
    /// `-- …`, to the end of its line
    /// `..`: the fields that a record's pattern leaves out
    /// `.f` — the span includes the dot.
    /// `.k`
    /// `=` — defines, or a cofibration equation, by position
    /// `?`
    /// `?name`. Also `?12`, which is no hole ([`is_a_printed_blank`]), and `?ℓ3`, which is none where a level is read
    /// `_` alone: the placeholder term, or an anonymous binder
    /// `abbrev`: in front of a definition or a `mutual` block, after `unfoldable` and before `pub`
    /// `axiom`: in front of a signature that has no clauses, where `abbrev` would stand
    /// `deriving`, which no form uses.
    /// `do`: a block of statements, sugar for `◌>>=◌` and `◌>>◌` (spec §2.3 "`do`")
    /// `fcoe`: a coercion between the indices of a data type (spec §4.8)
    /// `from a.b use c, d`. It is not reserved: the lexer takes the name for this word only where it begins such a line
    /// `mod B`: a line of the header that says that this module has the child `B`
    /// `None`: it is not a numeral (`0≤n` and `3kg` are names).
    /// `open t use {…}`: block-scoped names for one record value's fields
    /// `open` or `from`
    /// `package`: the first segment of a dotted name, `package.lib.M.x`, where it stands for the libraries themselves ([`segments`]).
    /// `pub`: in front of a declaration, a field, a `use` or a `mod`: whoever can name this module can name that
    /// `quote {◌}`, however the spaces stand. And the path of `from a.b use *`, which spells `a.b.*`.
    /// `ruleset S = (e₁, ← e₂, T)`: a name for a list of lemmas, for the lists of tactics' calls (spec §4.13)
    /// `Some(Err(why))`: it is taken for one and is not well formed.
    /// `tcoe`: a coercion along the parameters of a data type that has indices (spec §4.8)
    /// `unfold`: opens the term `unfold f in e` (spec §4.15)
    /// `unfoldable`: in front of a definition, a `mutual` block or a `use`, before the other marks
    /// `unfolding f g`, on the line under a signature: the clauses under it see through `f` and `g` (spec §4.14)
    /// `use a.b.{c, d.e as f}`: a line of the header that brings names in (docs/packaging.md §1)
    /// `where`, `mutual` and `do` open layout blocks (spec §2.2).
    /// `{!`
    /// `{- … -}`
    /// `|`
    /// `×`
    /// `λ`
    /// `→`
    /// `↦`
    /// `⦃`
    /// `⦄`
    /// `𝔽`
    /// `𝕀`
    /// A `use` line of a text wrote it.
    /// a GIVEN name: a name like a written one, which text may cite by its spelling. Otherwise no
    /// A host gave the leaf as data ([`crate::session::entry::GuestScope::syntax`]). `module` is the names of [`crate::session::entry::GuestUse::path`] with dots between, and no
    /// A lexer at byte `pos` of `src`, told the line that this is on and where that line starts.
    /// A line comment (without its newline) or a block comment, verbatim.
    /// a line given as data, this and `module_at` are where the host's text writes the word, if the line
    /// A name for a `⦃name⦄` that the text does not write; `of` as in [`Tokens::field_passed_over`].
    /// A name for the field `⦃name⦄` that the constructor pattern at `at` does not write. It is a label, and names a binder of its own as a [`Tokens::twin_of`] does. `of`: the constructor's
    /// A new token that reads as `t`, and names a binder of its own that no text can write ([`crate::ast::BinderId::inserted`]). It is new each time, since a host may use `t` twice.
    /// A numeral too large for `u32`: accepted as a term, never as a level, fixity or projection.
    /// A qualified name `M.N.f`: two or more segments.
    /// A quoted text, `"…"`: the span includes the quotes (`antt_text::quoted`).
    /// Add the tokens of `more`, a stream of its own over the same text (a stretch of it lexed, or
    /// An identifier (possibly an operator name like `◌+◌` or a section like `∷◌`).
    /// Before the `*` of `from a.b use *`: the path's token comes to spell `a.b.*`, as that of `use a.b.*` does.
    /// begins with `0x`, `0o` or `0b` (or `0X`, `0O`, `0B`) and goes on in ASCII letters, digits and `_` only.
    /// binder the hint. For a name generated to declare by it is `hint.@generated`
    /// Brings `self` up to date with `live`, of which it is a copy that was taken when `live` had fewer tokens, or none: for whoever reads a
    /// By where their spans start, in order: each with the name that it spells ([`name_spelled`],
    /// Code-point column of byte offset `at` on the current line, counted on from the last
    /// comments after it on its own line.
    /// Comments may hold anything printable, but not the characters that are errors in code:
    /// controls hide text from a reviewer wherever they are (one inside `-}` hides a comment's
    /// Count the line breaks of `from..to`, which the lexer has gone over in one step.
    /// declaration, a use of a variable — and met its grammar instead: "a reserved word", and for some
    /// does, or that ends the text. Each with the byte at which it goes, in order: `(` at the start of a token, the others at the end of one.
    /// dots, less the delimiters of any escape), and where the innermost of those paths stands
    /// Emit the token of a name that is written with an escape, and record the name that it spells ([`name_spelled`]).
    /// end), and a line or paragraph separator (U+2028/9) inside a line comment would display as a
    /// free-standing `[`
    /// free-standing `]`
    /// how `module` was named: by a `use` line of a text, with its segments, or by a host, whole
    /// how many `{!` are open: `!}` is split off a name run only inside a hole
    /// how many braces are open in the list of an `open` line, `use {a, f.{b}}`
    /// how many names that stand in no text the stream had before this piece: such names are
    /// How many written arguments stand before the field that `t` names, if [`Tokens::field_passed_over`] gave `t`.
    /// how much of `text` is the hint or the name: all of it but for a name generated to declare by
    /// If a quoted text or a byte literal begins at byte `at` of `src`, which lies outside every comment and quoted text: where it ends.
    /// If token `t` stands in no text (a generated or a given name): its number among the stream's
    /// In the list of an `open` line.
    /// is not spelled like a name, and for `deriving`, which the lexer refuses escaped too.
    /// It may stand in front of a declaration.
    /// its `use` has been read
    /// its characters, less the delimiters of an escape: `in` for `«in»`. This is the segment as it stands in a module's name ([`antt_text::atoms::canonical`])
    /// lexer read has none.
    /// line break the lexer does not see.
    /// Move what [`Tokens::grow`] added into the stream proper, each token under its number: for an
    /// names that stand in none, and what was made of it.
    /// newlines crossed since the last token or comment
    /// no `"` before this byte begins a text
    /// No form of the language has it standing alone
    /// No list of plug-ins: every use of imported syntax ends by its counted pair, which the caller asks for by this. Nothing probes the stack.
    /// no written form; their span is empty, at the token they precede.
    /// not the lexer's: name tokens another front end minted over its own text
    /// numbered in one sequence, the stream's own first
    /// of the first so many tokens, how many brackets they leave open
    /// offset asked about (offsets only move forward within a line).
    /// one by one.)
    /// one name made), after all there are: the first gets the number [`Tokens::end`] gave before
    /// One use of imported syntax `k`, whose opener stands at `start..body`: the opener, the raw body up
    /// opener's.
    /// owner that goes on to push tokens of its own ([`crate::names::NameTable`]).
    /// plug-in makes while the file is scope-checked are among what grew ([`Piece`]).
    /// projection's), whatever it spells. (So too for the name of a syntax that stands behind a word.)
    /// Ranges into [`Tokens::trivia`]: comments and blank lines before this token, and
    /// Read the next token, or the three of a use of imported syntax. `false`: it was the `Eof`.
    /// Read the tokens that are left.
    /// Reads the run `word`. It is taken for a numeral if it begins with a digit and holds only digits and `_`, or if it
    /// Record a comment spanning `start..self.pos` as trivia.
    /// says where, and otherwise where the host's text says what the line says.)
    /// Scan a name run starting at `at` (a name character); returns its end.
    /// Scan one segment of a name starting at `at`: name runs and escapes `«…»`. An escape is one atom of the name, so on either side of it
    /// Scan the escape `«…»` that starts at `at`; returns its end.
    /// segments are made: the host has them.
    /// Skip spaces, newlines and comments, recording trivia.
    /// spaces on this line. In this file the word means nothing else.
    /// Spelled like a name (alphanumeric: `coe`, `in`, `Type`, and also `λ`, `𝕀`, `𝔽`) — what a
    /// spells, for good. So only what has come since is copied, and keeping a copy up to date costs what one copy at the end would.
    /// stands a hole, `◌«x»◌`, or nothing of the segment. Returns the segment's end, and whether it has an escape.
    /// start, in `out.trivia`, of the trivia not yet attached to a token
    /// stream's tokens after its owner is gone, while the owner still adds to it ([`crate::print::Kept`]). A token keeps its number, and what it
    /// tabs would make a re-indented comment lie about columns, invisible or bidirectional
    /// text names it.
    /// text spells what its maker gave it ([`GeneratedTok::text`]).
    /// The `..` with which the braces of a record end, if they do; `close` is the closing brace.
    /// the `open` or `from` line that is being read
    /// The binder dot.
    /// the call. Their trivia is let go.
    /// The closer of an opener.
    /// the column already counted on the current line: of byte offset `counted.0`
    /// The constructor and the field's position, if [`Tokens::field_passed_over`] gave `t`.
    /// The error of the finding that `finding` makes, at the character beginning at byte `at` (its span covers that character).
    /// the export's own name there
    /// The host's handle for each ticket that was asked for, by the ticket's number ([`crate::names::NameTable::place`]). A file that antt's
    /// The id of the binder whose name is token `t`: the one road from a name to its binder's id.
    /// The imported syntax whose opener stands at `start`, where a token starts: of two, the longer
    /// the inserted tokens, numbered apart from the stream
    /// The kind of the word at `start..end`, which by itself is a `kind`: `open`, `use`, `from` or `*`. Updates [`Self::listing`].
    /// The line map of `src`, the text of these tokens. It is made once, since each refusal that names a place asks for it.
    /// The line that `word`, at `start`, would begin, and whether nothing but marks stands before the word on its line, or in its block.
    /// the module that the item is taken from, as it is spelled (the paths of the groups around the item, joined by
    /// The name that [`Tokens::generated`] numbers `n`. (For a message: it goes through the pieces
    /// the name that it spells ([`name_spelled`])
    /// The number in decimal digits. A decimal numeral keeps its leading zeros.
    /// the number of its first token
    /// The number that the next token added by [`Tokens::grow`] gets.
    /// The number, if it fits.
    /// The opener in its one spelling: `⟦`, `quote {`.
    /// The opener of an imported syntax (`⟦`; [`Tokens::syntax`]). Always followed by its
    /// The piece that holds `t`, which is none of the stream's own tokens.
    /// The places of [`crate::cst::Cst::declared_in_blocks`].
    /// The quoted text whose opening quote stands at `start`.
    /// The raw text between the two delimiters, possibly empty, possibly of several lines.
    /// The refusal of a run of characters at `at` that is taken for a numeral and is not well formed; `why` is [`Numeral::read`]'s word.
    /// The refusal of the `--` at `start`, which stands right after a character after which it begins no comment.
    /// The refusal of the dot at `dot`, which stands right after a name and before what is no segment that a text can write.
    /// The run `start..end` is the word of the imported syntax `k`, written by itself: a use follows, its opener after
    /// The syntax that the file's header imports, in the order written ([`SyntaxImport`]).
    /// the text begins with the tree of a `use` line, behind a host's own word for `use` ([`lex_use_tree`])
    /// the text is a file: in a term or a host's tree `from` is a name
    /// the text is one whole import line of a host's, which has no layout ([`lex_import_line`])
    /// the token is read for the header, where a line's arguments are read with no syntax in force
    /// the tokens added since the text was lexed ([`Tokens::grow`])
    /// the tokens of the terms that antt read for it (`crate::session::entry::Entry::term`).
    /// The tokens that spell another name than their text: those written with an escape (`«in»`, `M.«in».f`, `.«in»`).
    /// The tokens that stand in no text: names that a front end generated or gave
    /// The word written as a NAME, `«in»`, for a message to someone who meant it as one. `None` for what
    /// their numbers in `toks`. A file that antt's lexer read has none of its own: those that a
    /// This many blank lines.
    /// those of `toks` that stand in no text, as [`Tokens::generated`] holds the stream's own
    /// to the matching closer, the closer.
    /// TODO: free the word, with Rattle's road for names that antt cannot spell
    /// Token `t` as it stands in `src`, escapes and all. (For a name that stands in no text: its
    /// user may try to use as a binder, as opposed to punctuation (`→`, `:`, `[`).
    /// Virtual layout tokens (spec §2.2): block open, item separator, block close. They have
    /// What [`Tokens::text`] gives for it. For a given name this is the name, and for a generated
    /// what follows the prefix: digits of that base, with one `_` between some pairs of them
    /// what it is for.
    /// What joins a file's tokens back into text must not be asked of these.
    /// what the lexer makes of the segment where it stands by itself
    /// What the text at `span` must write for its `do` blocks if it is put on one line: a `;` where a line begins a statement, and brackets round a block that would not end where it
    /// What the word is, for a message to someone who wrote it as a NAME — a binder, a
    /// What token `t` spells, if that is not its text, and whether it is written with an escape.
    /// What token `t` spells. For a name this is the name, in its canonical spelling ([`name_spelled`]);
    /// where it stands in the text, the delimiters of an escape included
    /// where it stands, the delimiters of an escape included
    /// where the item's local name stands: the alias if there is one, else the export's name. (Of
    /// where the last look for a `use` that found none has ended: a `from` before it begins no declaration
    /// where the line begins, its marks counted in
    /// Whether [`Tokens::passed_over`] or [`Tokens::twin_of`] gave it. Only a field's is ever a label.
    /// Whether `text`, the text of a [`TokKind::SyntaxOpen`], opens a use of this import.
    /// Whether `word` is a well-formed numeral.
    /// Whether a `use` follows on `line` from `end` on, outside brackets and before whatever [`ends_the_look_for_a_use`].
    /// Whether a file cannot bring in both: they have one word, or neither has a word and they have one opener.
    /// Whether the next token is past the end of [`Self::listing`]'s line, by the layout rule.
    /// Whether token `t` is written with an escape: then it is a name (a qualified one, a
    /// who made it: a noun phrase of the maker's choosing
    a_hosts_line: bool,
    Abbreviation,
    all
    all
    alone.then_some((at + len, n))
    anchor: Span,
    Arrow,
    As,
    at.text(src).split('.').map(move |written| {
    at: Span,
    at: Span,
    at: Span,
    at: Span,
    at: usize,
    at: usize,
    at: usize,
    atoms::canonical(written)
    Axiom,
    Bar,
    base: u32,
    base: u32,
    begins: (u32, u32),
    begins_behind_use: bool,
    BigNumeral,
    Blank(u32),
    Block {
    brackets: (usize, i32),
    by: &std::sync::Arc<str>,
    close: &str,
    Coe,
    Colon,
    column: u32,
    Com,
    Comma,
    Comment(Comment),
    Comment(Span),
    counted: (usize, u32),
    crate::m![" (note: at ", at, format!(", {told})")]
    Data,
    Deriving,
    digits: &'a str,
    Do,
    Dot,
    Elim,
    Eof,
    Eq,
    F,
    Fcoe,
    fn a_glob_behind_use(&mut self) {
    fn a_segment(
    fn a_use_follows(&mut self, line: Listing, end: usize) -> bool {
    fn bad_char(&self, at: usize, c: char) -> SyntaxError {
    fn begun(&mut self, word: Rw, start: usize) -> (Listing, bool) {
    fn blank_run(&mut self) {
    fn block_comment(&mut self) -> Result<(), SyntaxError> {
    fn check_comment_text(&self, start: usize) -> Result<(), SyntaxError> {
    fn clashes_with(&self, other: &SyntaxImport) -> bool {
    fn col(&mut self, at: usize) -> u32 {
    fn comment(&mut self, start: usize) {
    fn crossed(&mut self, from: usize, to: usize) {
    fn dashes_begin_no_comment(&self, start: usize) -> SyntaxError {
    fn dot(&mut self, start: usize) -> Result<(), SyntaxError> {
    fn emit(&mut self, kind: TokKind, start: usize, end: usize) {
    fn emit_name(&mut self, kind: TokKind, start: usize, end: usize) {
    fn finds(&self, at: usize, finding: impl FnOnce() -> Finding) -> SyntaxError {
    fn get_grown(&self, t: TokIx) -> &Token {
    fn in_a_bracket(&mut self) -> bool {
    fn in_a_list_of_fields(&self) -> bool {
    fn insert(&self, it: Inserted) -> TokIx {
    fn name(&mut self, start: usize) -> Result<(), SyntaxError> {
    fn new(
    fn next(&mut self) -> Option<(Span, Passed)> {
    fn no_segment_follows(&self, dot: usize) -> SyntaxError {
    fn numeral_ill_formed(&self, at: usize, why: String) -> SyntaxError {
    fn opener_at(&self, start: usize) -> Option<usize> {
    fn peek(&self) -> Option<char> {
    fn peek_at(&self, at: usize) -> Option<char> {
    fn piece_of(&self, t: TokIx) -> Option<&Piece> {
    fn run(&mut self) -> Result<(), SyntaxError> {
    fn scan_escape(&self, at: usize) -> Result<usize, SyntaxError> {
    fn scan_run(&self, at: usize) -> Result<usize, SyntaxError> {
    fn scan_segment(&self, at: usize) -> Result<(usize, bool), SyntaxError> {
    fn skip(&mut self) -> Result<(), SyntaxError> {
    fn spelled_otherwise(&self, t: TokIx) -> Option<(&str, bool)> {
    fn syntax_use(&mut self, start: usize, body: usize, k: usize) -> Result<(), SyntaxError> {
    fn text(&mut self, start: usize) -> Result<(), SyntaxError> {
    fn the_listing_has_ended(&mut self) -> bool {
    fn token(&mut self) -> Result<bool, SyntaxError> {
    fn too_large_for_a_projection(&self, at: usize, numeral: &str) -> SyntaxError {
    fn values(self) -> impl Iterator<Item = u32> {
    fn was_inserted(&self, t: TokIx) -> Option<&Inserted> {
    fn word_of_a_listing(&mut self, kind: TokKind, start: usize, end: usize) -> TokKind {
    fn word_use(&mut self, start: usize, end: usize, k: usize) -> Result<(), SyntaxError> {
    for (k, s) in syntax.iter().enumerate() {
    for piece in atoms::pieces(name) {
    format!(
    From,
    from: usize,
    from: usize,
    generated: Vec<GeneratedTok>,
    generated_before: u32,
    Given,
    given: bool,
    guests: Guests<'_>,
    guests: Guests<'_>,
    guests: Guests<'_>,
    guests: Guests<'_>,
    guests: Guests<'s>,
    Hcom,
    header::read_a_file(&mut lx)?;
    Hole,
    HoleClose,
    HoleOpen,
    holes: u32,
    I,
    if !Span::reaches(src.len()) {
    if let Some(read) = Numeral::read(word) {
    if name.contains(char::is_alphanumeric) && !name.starts_with("λ_") {
    if part.is_empty() {
    if rest.starts_with(b"{-") {
    if src.as_bytes()[at] != b'b' || src[..at].chars().next_back().is_some_and(goes_on) {
    if stretch.trim_end().contains('\n')
    In,
    in_the_header: bool,
    Infix,
    Infixl,
    Infixr,
    inside.len() < w.len() && inside.starts_with(begins)
    Lambda,
    LBrace,
    LBrack,
    let (before, stretch) = src[begins.1 as usize..].split_at((at.start - begins.1) as usize);
    let (len, n) = antt_text::quoted::byte(&src[at..])?;
    let (line, line_start) = lines.line_of(at.start);
    let (mut all, mut c) = ([false; 128], 0u8);
    let (mut all, mut k) = ([0; 11], 0);
    let (mut at, mut depth) = (start, 0u32);
    let (mut at, mut depth, mut quotes) = (from, 0usize, Quotes::default());
    let (mut seen, mut open): (usize, Vec<(TokKind, Span)>) = (0, Vec::new());
    let (text, open, close) = (src.as_bytes(), open.as_bytes(), close.as_bytes());
    let alone = !src[at + len..].chars().next().is_some_and(is_name_char);
    let begins = |c: char| c.is_alphanumeric() || c == '_' || c == ']' && w.starts_with("[[");
    let goes_on = |c| is_name_char(c) || c == '.' || c == ESCAPE_OPEN;
    let in_a_name = |b: u8| ASCII_IN_A_NAME.get(b as usize) == Some(&true);
    let inner = |c: Option<char>| c.is_some_and(|c| !matches!(c, '[' | ']' | '_' | HOLE));
    let inside = w.trim_start_matches('[');
    let line_start = src[..at.start as usize].rfind('\n').map_or(0, |i| i + 1);
    let mut lx = Lexer::new(src, 0, (0, 0), &[], guests);
    let mut lx = Lexer::new(src, at.start as usize, begins, syntax, guests);
    let mut lx = Lexer::new(src, from, (0, from as u32), syntax, guests);
    let mut off = 0;
    let mut one = one_name(src, anchor, lines);
    let mut start = at.start as usize;
    let punctuation =
    let rest = &src.as_bytes()[at..];
    let Some((kind, at)) = opener else {
    let spelled_otherwise = (*name != *at.text(src)).then(|| (at.start, name.into(), true));
    let src = &src[..at.end as usize];
    let text = src.as_bytes();
    let told = match glued_punctuation(name) {
    let upto = toks.len().min(at + 1);
    let wanted = kind.closer().expect("an opener");
    Let,
    lex_header, lex_import_line, lex_use_tree, may_show_a_line, syntax_name_spelled, use_tree_end,
    lex_stretch_on(src, at, syntax, (0, line_start as u32), guests)
    lex_stretch_on(src, at, syntax, lines.line_of(at.start), guests)
    lex_with(src, Guests::NONE)
    Line,
    line: u32,
    line_start: usize,
    lines: &crate::span::LineMap,
    lines: &crate::span::LineMap,
    lines: &crate::span::LineMap,
    LInstance,
    listed: u32,
    listing: Option<Listing>,
    loop {
    LParen,
    lx.out.toks.reserve(64);
    lx.run()?;
    MapsTo,
    match ASCII_IN_A_NAME.get(c as usize) {
    match innermost {
    matches!(
    matches!(
    Mod,
    Module,
    Mutual,
    Name,
    name: Cow<'_, str>,
    NamedHole,
    newlines: u32,
    no_use_before: usize,
    None
    None
    none_before: usize,
    Numeral(u32),
    of_a_file: bool,
    Ok(lx.out)
    Ok(lx.out)
    Ok(match Rw::lookup(word) {
    Ok(None)
    one
    one.generated.push(GeneratedTok {
    one.spelled_otherwise.clear();
    one_name_spelling(src, at, lines, name_spelled(at.text(src)))
    Open,
    open: &str,
    opener: Option<(TokKind, Span)>,
    out: Tokens,
    Package,
    PassedOver::new(src, at, to).filter_map(|(span, what)| match what {
    path.start as usize >= at.start as usize + "package.".len() && behind_package(src, path)
    pending: usize,
    pos: usize,
    ProjName,
    ProjNum(u32),
    pub at: Span,
    pub by: std::sync::Arc<str>,
    pub close: Box<str>,
    pub col: u32,
    pub export: Box<str>,
    pub fn binder_id(&self, t: TokIx) -> crate::ast::BinderId {
    pub fn closer(self) -> Option<TokKind> {
    pub fn closes_bracket(self) -> bool {
    pub fn declared<'s>(&'s self, src: &'s str, t: TokIx) -> &'s str {
    pub fn declared_in_blocks(&self) -> impl Iterator<Item = TokIx> {
    pub fn described(self) -> String {
    pub fn generated(&self, t: TokIx) -> Option<(u32, &GeneratedTok)> {
    pub fn get(&self, t: TokIx) -> &Token {
    pub fn is_escaped(&self, t: TokIx) -> bool {
    pub fn is_virtual(self) -> bool {
    pub fn is_wordlike(self) -> bool {
    pub fn ix(self) -> usize {
    pub fn kind(&self, t: TokIx) -> TokKind {
    pub fn leading(&self, t: TokIx) -> &[Trivium] {
    pub fn len(&self) -> usize {
    pub fn lookup(word: &str) -> Option<Rw> {
    pub fn new(plugins: &'a crate::plugin::Plugins, stack: antt_terms::StackBudget) -> Guests<'a> {
    pub fn opener(&self) -> String {
    pub fn opens(&self, text: &str) -> bool {
    pub fn opens_block(self) -> bool {
    pub fn opens_bracket(self) -> bool {
    pub fn rest_before(&self, close: TokIx) -> Option<TokIx> {
    pub fn span(&self, t: TokIx) -> Span {
    pub fn spelling(self) -> &'static str {
    pub fn text<'s>(&'s self, src: &'s str, t: TokIx) -> &'s str {
    pub fn trailing(&self, t: TokIx) -> &[Trivium] {
    pub fn written<'s>(&'s self, src: &'s str, t: TokIx) -> &'s str {
    pub generated: Vec<GeneratedTok>,
    pub given: bool,
    pub handles: Vec<crate::span::Handle>,
    pub hint_len: u32,
    pub item: Span,
    pub kind: TokKind,
    pub kind: TokKind,
    pub leading: (u32, u32),
    pub line: u32,
    pub minted: bool,
    pub module: Box<str>,
    pub module_at: Span,
    pub open: Box<str>,
    pub path: ImportPath,
    pub span: Span,
    pub span: Span,
    pub spelled_otherwise: Vec<(u32, Box<str>, bool)>,
    pub syntax: Vec<SyntaxImport>,
    pub text: Box<str>,
    pub text: Box<str>,
    pub text: Cow<'s, str>,
    pub tok: TokIx,
    pub toks: Vec<Token>,
    pub trailing: (u32, u32),
    pub trivia: Vec<Trivium>,
    pub word: Option<Box<str>>,
    pub(crate) const fn none_on(stack: antt_terms::StackBudget) -> Guests<'static> {
    pub(crate) const NONE: Guests<'static> = Guests::none_on(antt_terms::StackBudget::UNLIMITED);
    pub(crate) fn catch_up(&mut self, live: &Tokens) {
    pub(crate) fn decimal(self) -> std::borrow::Cow<'a, str> {
    pub(crate) fn end(&self) -> u32 {
    pub(crate) fn escaped(self) -> Option<String> {
    pub(crate) fn field_of(&self, t: TokIx) -> Option<(u32, usize)> {
    pub(crate) fn field_passed_over(&self, name: &str, of: (u32, usize, usize), at: Span) -> TokIx {
    pub(crate) fn grow(&self, more: Tokens) {
    pub(crate) fn grow_as(&self, live: &Tokens) {
    pub(crate) fn if_meant_as_a_name(self) -> String {
    pub(crate) fn in_a_block(&self, t: TokIx) -> Option<&crate::cst::InABlock> {
    pub(crate) fn is(word: &str) -> bool {
    pub(crate) fn is_a_mark(self) -> bool {
    pub(crate) fn is_inserted(self) -> bool {
    pub(crate) fn layout_on_one_line(&self, span: Span) -> Vec<(u32, &'static str)> {
    pub(crate) fn lines(&self, src: &str) -> std::sync::Arc<crate::span::LineMap> {
    pub(crate) fn new(src: &'s str, at: usize, to: usize) -> PassedOver<'s> {
    pub(crate) fn nth_generated(&self, n: u32) -> Option<&GeneratedTok> {
    pub(crate) fn or_escaped(self) -> String {
    pub(crate) fn passed_over(
    pub(crate) fn read(word: &'a str) -> Option<Result<Self, String>> {
    pub(crate) fn settle(&mut self) {
    pub(crate) fn small(self) -> Option<u32> {
    pub(crate) fn text_at(&mut self, src: &str, at: usize) -> Option<usize> {
    pub(crate) fn twin_of(&self, src: &str, t: TokIx) -> TokIx {
    pub(crate) fn written_before(&self, t: TokIx) -> Option<usize> {
    pub(crate) grown: crate::appended::Appended<Piece>,
    pub(crate) in_blocks: std::sync::OnceLock<std::sync::Arc<[crate::cst::InABlock]>>,
    pub(crate) inserted: crate::appended::Appended<Inserted>,
    pub(crate) lines: std::sync::OnceLock<(usize, std::sync::Arc<crate::span::LineMap>)>,
    pub(crate) plugins: Option<&'a crate::plugin::Plugins>,
    pub(crate) stack: antt_terms::StackBudget,
    Pub,
    QName,
    quotes: Quotes,
    RBrace,
    RBrack,
    read_alone(part).map(|read| crate::matter::Wording::of_a_clause_alone(&read))
    Record,
    Rest,
    RInstance,
    RParen,
    Ruleset,
    Rw(Rw),
    Semi,
    spelled_otherwise: Vec<(u32, Box<str>, bool)>,
    src.get(..path.start as usize)
    src: &'a str,
    src: &'s str,
    src: &'s str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    src: &str,
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    syntax: &[SyntaxImport],
    SyntaxBody,
    SyntaxClose,
    SyntaxError::finds(at, || Finding::BracketOfAnttTextClosedByAnother {
    SyntaxError::finds(at, || Finding::WordOfASyntaxWithNoOpener {
    SyntaxError::finds(Span::new(at, at + 2), || Finding::BlockCommentNotClosed)
    SyntaxError::finds(Span::new(body - 1, body + 1), || {
    SyntaxOpen,
    t: &Token,
    Tcoe,
    Text,
    Text,
    text: &str,
    Times,
    to: usize,
    to: usize,
    Tokens {
    toks: &[Token],
    toks: Vec<Token>,
    type Item = (Span, Passed);
    Type,
    Underscore,
    Unfold,
    Unfoldable,
    Unfolding,
    until: &str,
    until: &str,
    use crate::matter::names::ReadAlone;
    use Rw::{Colon, Do, Eq, In, Let, Mutual, Open, Where};
    Use,
    used: bool,
    VClose,
    VOpen,
    VSep,
    Where,
    while at < text.len() {
    while at < text.len() {
    while c < 128 {
    while k < RESERVED.len() {
    word: Rw,
    Written {
    {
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
    } else if let Some(read) = Numeral::read(part) {
    } else if let Some(word) = Rw::lookup(part) {
    } else if part.starts_with("--") {
    } else if part.starts_with('?') {
    } else if rest.starts_with(b"--") && dashes_begin_a_comment(src, at) {
    } else {
    } else {
    })
    })
    })
    })
    })
    })
    });
    },
    },
    };
    };
#[cold]
#[cold]
#[cold]
#[cold]
#[derive(Clone, Copy)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash)]
#[derive(Copy, Clone, PartialEq, Eq, Debug, Hash, PartialOrd, Ord, Default)]
#[derive(Default)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
#[inline(never)]
) -> impl Iterator<Item = (Span, Comment)> + '_ {
) -> Option<(Place, &'a str)> {
) -> Result<Option<usize>, usize> {
) -> Result<Tokens, SyntaxError> {
) -> Result<Tokens, SyntaxError> {
) -> Result<Tokens, SyntaxError> {
) -> Result<usize, SyntaxError> {
) -> SyntaxError {
) -> Tokens {
) -> Tokens {
//
// ------------------------------------------------------------- what is a comment, by characters alone
// a quoted text nothing begins a comment; nor does anything begin in a byte literal, `b'"'` ([`byte_at`]). A `"` that is not so closed is a character like any other. The lexer
// a quoted text: `--` begins a comment to the line's end where nothing stands before it, or a space, a line's
// below finds comments and texts where a token starts, and refuses there a `--` or a `"` that the rule does not take
// Copyright 2026 Anthropic PBC
// end, or one of `( ) { } ⦃ ⦄ . ; , @ " »` (the delimiters but `«`), and `{-` opens a comment wherever it
// for one. So on a text that the lexer accepts and that holds no use of imported syntax, its comments are the rule's.
// in the core format's lexer.
// quoted text if a `"` that no backslash takes along closes it on its line (`antt_text::quoted::extent`), and in
// SPDX-License-Identifier: Apache-2.0
// stands, which its `-}` closes; inside one only `{-` and `-}` count, byte by byte, and they nest. A `"` begins a
// The characters no text may hold, and the message for each: one rule for both front ends, kept
// THE rule (spec §2.1), for antt's own text, wherever that stands. It does not reach into the raw body of a
// use of imported syntax, which is its plug-in's from the opener to the closer. Outside a comment and outside
//!
//! `[]`, `x=y` and `+_comm` are identifiers while the free-standing `[`, `=`, `|` are reserved.
//! `«` and `»` enclose an *escaped name*, `«in»`: one identifier, whatever it spells.
//! A *name* is a maximal run of characters other than whitespace and `( ) { } ⦃ ⦄ . ; , @ " « »`;
//! A dot right before a brace is a token by itself too, `a.b.{c, d}`: the parser takes it on a `use` line and in the list of an `open` line.
//! a run is then a reserved word, a numeral, a hole, the placeholder, or an identifier — so
//! code points from 0, for the layout pass.
//! comment of antt's: the body is its plug-in's.) Columns count
//! comment shares its line), for the formatter; every later phase ignores them. (In a raw body nothing is a
//! Comments (`--` beginning a run, to end of line; nestable `{- -}`) and runs of blank
//! dot; a segment may be a reserved word, `M.in`,
//! In a file whose header imports *syntax* from a plug-in's module (`crate::plugin`), the imported
//! lines are kept as *trivia* attached to the following token (or to the preceding one when a
//! or a numeral, `p.0`), a postfix projection `.f`/`.0` (a run right after the dot; the parser
//! pair of delimiters encloses raw text from the end of the header on: three tokens, the opener,
//! says what may stand before it: `(g x).f.0`), the binder dot (a dot followed by whitespace), and an error otherwise.
//! the body and the closer. A word may stand before the pair, `quote { … }`, and is a part of the opener's token.
//! The dot forms four tokens decided here: a qualified name `M.N.f` (no space around any
//! Tokens and the lexer (spec §2.1).
//! What each segment of a qualified name is, a reserved word, a name or a numeral, is said on demand: [`segments`].
//! Where the body ends is the plug-in's to say ([`Guests`]).
///
///
///
/// ([`antt_text::atoms`]). Every road from text to a name goes through here.
/// ([`crate::plugin::LexScope::pair`]).
/// (`crate::names::may_generate`, for a place that a host gives).
/// (`crate::plugin::Plugin::extent`). With a `word`, it is the word as a whole token, spaces, and `open` that begin the body,
/// (`in` in `◌in◌`, `0` in `count◌0`): its byte offset in `name`, the atom, and what it is.
/// [`antt_end`]'s refusal of a text that ends before its `until` comes; `innermost`: the innermost bracket that is still open.
/// [`antt_end`]'s refusal of the closer `t`, which meets no open bracket, or `opener`, one of another kind. (Out of line, with the next: `antt_end` stands once in the stack for each
/// [`behind_package`] for the first token `path` of a `use` tree that stands by itself at `at` of `src` ([`lex_use_tree`]): the word must stand in the stretch. What a host's own
/// [`crate::plugin::body_end`] with comments, quoted texts and byte literals passed over: a delimiter in one does not count. `Err`:
/// [`is_name_char`] of the ASCII characters: the printable ones, but for the delimiters.
/// [`lex_stretch`] with no map of `src`: the lines are counted from the stretch's first. Spans and columns are those of
/// [`lex_stretch`], told the line that the stretch begins on and where that line starts.
/// [`lex_with`] with no plug-in: every use of imported syntax ends where its pair, counted, says
/// [`one_name`] for a name that stands in no text: a given name (`given`), or a binder's generated
/// [`one_name`], for a token that spells `name`, whatever stands at `at`.
/// `[]`, `[[◌]]` and the like, which are ordinary names made of brackets.
/// `_` is. Where a term is read, it is the hole named `ℓ3`, as before: antt prints none there.
/// `Err`: the run is taken for a numeral and is not well formed ([`Numeral::read`]).
/// `Lexer::word_use`'s refusal of `{-` or `{!` (`next` is its second character) where the body of the imported syntax `s` would begin, at byte `body`.
/// `Lexer::word_use`'s refusal of the word of the imported syntax `s`, which stands at `at` with no opener after it. (Out of line, with the next: `word_use` stands once in the stack for
/// `src`. Nothing of `src` is read before the line that the stretch begins on. For a caller who shows nobody a token's
/// `syntax` may come of leaves that a host gave as data, which nobody has looked at: two with one word, or with no word and
/// `syntax`, which is in force throughout. The text is lexed and not parsed, but a closer that meets an open bracket
/// a `{-` at that byte is met first, which nothing closes. (Public as [`crate::plugin::pair_end`].)
/// A lexed file.
/// A line that has a list behind its `use`.
/// A name that begins like a list with no spaces in its brackets: `[a]`, `[a`, `[[1`, `[[]]`.
/// A name that looks like a bracket written tight against its contents: `[i`, `[[i` or `a]` — but not
/// A name with more `]` than `[`, such as `]]` or `[]]`, which may have taken the closer of a `[` that is still open.
/// A numeral as it is written (spec §2.1): `31`, `1_000`, `0x1f`, `0o37`, `0b1_1111`, `b'a'`.
/// A token that no stream holds, its name, and the `of` of [`Tokens::field_passed_over`].
/// a use of its own syntax ends ([`crate::plugin::Plugin::extent`]), and the budget of the calling thread's
/// after it are taken for. A host's own text may hold one.
/// An index into [`Tokens::toks`].
/// ANCHOR, the place that a message about the name points at: nothing is read there.
/// and after `◌↦◌ : …` the clause `A ↦ B = A` does not parse.
/// and the word is reserved (`crate::plugin::shape`).
/// asks here. Each segment is classified as a word that stands by itself is, by the same function (`word_kind`), and an escaped segment is a
/// below it, and would otherwise cut the string at its dots.
/// Beside a word it is a name like any other, as `×_prop` is.
/// By length in bytes: a bit for each place in [`RESERVED`] at which a word of that length stands.
/// by number; a term that a plug-in finds inside a raw body is lexed only then, and a name that a
/// checker holds a file's tokens shared for as long as it runs, and the tree it makes names tokens
/// Comments and blank-line runs, kept for the formatter.
/// each level of a nest of plug-ins' syntaxes.)
/// first.
/// For a syntax error at token `at` of `toks`: the nearest name at or before it in which punctuation is glued
/// here so a run stops in front of one.
/// How the module of a [`SyntaxImport`] was named, which the string [`SyntaxImport::module`] alone does not show. For a host that has to know the path's first name, or the names
/// If a comment begins at byte `at` of `src`, which lies outside every comment and quoted text: where it ends, and
/// it ([`crate::plugin::LexScope::antt`]): the offset of the first token that is written `until` and stands
/// its place, as `crate::names::NameTable` mints them. `lines` is `src`'s map.
/// level of a nest of plug-ins' syntaxes.)
/// Lex the stretch `at` of `src`, which holds a term and no header, with `syntax` in force
/// lies outside every comment and quoted text.
/// line as a line of `src`, which a parser's refusal does in its words.
/// May occur inside a name run. Forbidden characters are errors wherever met and are excluded
/// mirror the rule exactly. After any other character it does not. That is a name character, `«`, or a character that
/// name whatever it spells. So `package.x` begins with a reserved word and `«package».x` with a name, and no later phase compares
/// names `lib` and `in`, and the numeral `0`.
/// no text of antt's may hold (`is_forbidden`). In antt's text that one is refused wherever it stands, whatever the dashes
/// Nothing else can stand so: between that word and its path the lexer takes white space and comments, and a comment does not end in that word and a dot.
/// of a `use` line (`crate::plugin::MARKER`). From the end of the header on, `open` where a token
/// of another kind is refused, at that bracket.
/// of words. [`Lexer::name`] asks it of a run that no dot joins to another, and [`segments`] asks it of each segment of a dotted name.
/// One name token at `at` of `src`, in a stream of its own, for [`Tokens::grow`]: a name minted at
/// one opener, are refused here as a file's header is, at the second.
/// One segment of a dotted name ([`segments`]).
/// One segment of a module's path as a text writes it ([`ImportPath::Written`]).
/// One syntax import of a file's header: `syntax ⟦◌⟧`, `syntax quote {◌}`, or `syntax ⟦◌⟧ as ⟪◌⟫`, in a group
/// one, that spells `text`, made by `by` and anchored at `anchor` ([`GeneratedTok`]). The caller sees to it that `anchor` is a place of `src`
/// Outside brackets, it stands between no `from` and its `use`. (A term's later line may begin with the name `from`: a `use` behind it stands behind a `where`.)
/// outside every bracket of antt's opened since `from` (`( )`, `{ }`, `[ ]`, `{! !}`) and outside every use of
/// plug-in generates is made only then.
/// read as `_` is, so that a goal which shows one can be pasted back. It names no hole.
/// Reserved words: runs that are never identifiers.
/// spellings to tell the two apart. What a reserved word means where it stands is the reader's to say: the scope checker takes `package` as
/// stack, against which a nest of the two lexers is probed.
/// starts begins a body of raw text that ends at a `close`: at which, the exporting module's plug-in says
/// stretch's end. `at` is a range of `src` on character boundaries, and `lines` is `src`'s map.
/// text has before the stretch is not antt's.
/// The byte literal that stands at byte `at` of `src` as a word of its own, behind no dot: where it ends, and its number.
/// The comments among [`PassedOver`], each with which it is.
/// The comments and the quoted texts (byte literals among them) of `src` that begin at byte `at` or later and before byte `to`, in order. `at`
/// The delimiters of an escaped atom, `«in»` (§2.1; Lean's).
/// The first atom of `name`, an undotted name in its canonical spelling, that would not lex as a name by itself
/// The first piece of `name` that is punctuation (or `λ`) glued to a `_`: more often a missing space (`λ_. t`, `↦ _]`) than a name.
/// the first segment for the libraries, and every other reserved word, and `package` in a later segment, for the name that it spells.
/// The lexer makes one token of a dotted name ([`TokKind::QName`]), and so puts off saying what its segments are. Whoever reads the token
/// The name that `written` spells, `written` being a name as antt's own text writes it, dotted or not: its canonical spelling
/// The note on `name`, which stands at `at` ([`bad_part_near`]).
/// The refusal of `name` for its `part`, which is `what`: what happened, the rule, what to do.
/// The segments of the dotted name that stands at `at` of `src`, in order. `package.lib.«in».0` has four: the reserved word `package`, the
/// The text need not be a token's: a dotted name that antt has printed, or a module's name, is read the same way.
/// The token of a name that stands in no text ([`Tokens::generated`]). Its [`Token::span`] is its
/// throughout. Spans, lines and columns are those of `src`; the last token is an `Eof` at the
/// to a `_`, or a part is no name, and its place, for [`bad_part_note_of`]. The name is a likely cause: `λ_. t` and `… ↦ _]` lex a name where punctuation was meant,
/// Tokens added to a stream through a shared reference, numbered on from those before. The scope
/// What `part` lexes as when written alone, if not as a name.
/// What `part` lexes as when written alone, if not as a name: [`read_alone`], in words.
/// What a `{-` at byte `at` that nothing closes is told.
/// What a run of name characters is when it stands by itself: a numeral, a reserved word, a hole or a name. It is the lexer's one classifier
/// What the lexer asks where a use of imported syntax opens: the plug-ins at hand, each of which says where
/// What the rule passes over.
/// Where quoted texts begin, for one walk through a text from left to right.
/// Where the antt text that begins at byte `from` of `src` ends, for a reader of another language around
/// Where the comment whose `{-` stands at byte `start` of `src` ends, past its `-}`. `None`: the text ends
/// Where the word `package` can stand, for [`Rw::described`].
/// Whether `path`, the token right behind the `use` or `from` that begins a line of `src`, had `package.` before it, which the lexer leaves out of the token: `use package.a.b`.
/// Whether `word` is `?` and then digits alone, as antt prints a metavariable that is not yet solved. Where a term is read, such a word is
/// Whether `word` is `?ℓ` and then digits alone, as antt prints a level that is not yet solved. Where a level is read, such a word is read as
/// Whether `word` is an ASCII letter and then ASCII name characters alone, and does not begin `b'` as a byte literal does. By itself the lexer reads such a word as one token: a reserved word or a name.
/// Whether a `--` at byte `at` of `src` begins a comment: by a closed list of characters, so that a host can
/// which it is. A `{-` that nothing closes runs to the text's end.
/// Which of antt's two kinds of comment a comment is ([`crate::plugin::comments_by_kind`]).
];
const ASCII_IN_A_NAME: [bool; 128] = {
const fn is_delimiter(c: char) -> bool {
const INSERTED: u32 = 1 << 31;
const PACKAGE_STANDS_ONLY: &str = "it stands only before a module's whole path, `package.lib.M.x`, and there it stands for the libraries themselves";
const RESERVED_BY_LENGTH: [u64; 11] = {
fn a_brace_that_is_another_token(s: &SyntaxImport, body: usize, next: char) -> SyntaxError {
fn a_closer_amiss(
fn a_word_with_no_opener(s: &SyntaxImport, at: Span) -> SyntaxError {
fn antt_text_goes_on(src: &str, until: &str, from: usize, innermost: Option<Span>) -> SyntaxError {
fn block_comment_end(src: &str, start: usize) -> Option<usize> {
fn comment_at(src: &str, at: usize) -> Option<(usize, Comment)> {
fn dashes_begin_a_comment(src: &str, at: usize) -> bool {
fn lex_stretch_on(
fn word_kind(word: &str) -> Result<TokKind, String> {
impl Iterator for PassedOver<'_> {
impl Quotes {
impl Rw {
impl SyntaxImport {
impl Tokens {
impl TokIx {
impl TokKind {
impl<'a> Guests<'a> {
impl<'a> Numeral<'a> {
impl<'s> Lexer<'s> {
impl<'s> PassedOver<'s> {
mod found;
mod header;
pub enum Comment {
pub enum ImportPath {
pub enum Rw {
pub enum TokKind {
pub enum Trivium {
pub fn behind_package(src: &str, path: Span) -> bool {
pub fn is_name_char(c: char) -> bool {
pub fn lex(src: &str) -> Result<Tokens, SyntaxError> {
pub fn lex_with(src: &str, guests: Guests<'_>) -> Result<Tokens, SyntaxError> {
pub fn name_spelled(written: &str) -> Cow<'_, str> {
pub fn segments(src: &str, at: Span) -> impl Iterator<Item = Segment<'_>> {
pub struct GeneratedTok {
pub struct Guests<'a> {
pub struct PathSegment {
pub struct Segment<'s> {
pub struct SyntaxImport {
pub struct Token {
pub struct Tokens {
pub struct TokIx(pub u32);
pub use antt_text::atoms::{ESCAPE_CLOSE, ESCAPE_OPEN, HOLE};
pub(crate) const RESERVED: &[(&str, Rw)] = &[
pub(crate) enum Passed {
pub(crate) fn antt_end(
pub(crate) fn bad_part_message(name: &str, part: &str, what: &str) -> String {
pub(crate) fn bad_part_near<'a>(
pub(crate) fn bad_part_note_of(at: Place, name: &str) -> Parts {
pub(crate) fn begins_like_a_list(w: &str) -> bool {
pub(crate) fn byte_at(src: &str, at: usize) -> Option<(usize, u8)> {
pub(crate) fn comments(
pub(crate) fn ends_the_look_for_a_use(kind: TokKind) -> bool {
pub(crate) fn glued_punctuation(name: &str) -> Option<&str> {
pub(crate) fn is_a_plain_word(word: &str) -> bool {
pub(crate) fn is_a_printed_blank(word: &str) -> bool {
pub(crate) fn is_a_printed_level_blank(word: &str) -> bool {
pub(crate) fn lex_stretch(
pub(crate) fn lex_stretch_for_spans(
pub(crate) fn looks_tight_bracket(w: &str) -> bool {
pub(crate) fn may_hold_a_closer(w: &str) -> bool {
pub(crate) fn not_a_name(part: &str) -> Option<String> {
pub(crate) fn one_name(src: &str, at: Span, lines: &crate::span::LineMap) -> Tokens {
pub(crate) fn one_name_spelling(
pub(crate) fn one_unwritten(
pub(crate) fn pair_end(
pub(crate) fn part_not_a_name(name: &str) -> Option<(usize, &str, String)> {
pub(crate) fn read_alone(part: &str) -> Option<crate::matter::names::ReadAlone> {
pub(crate) fn rooted_in(src: &str, at: Span, path: Span) -> bool {
pub(crate) fn unterminated_comment(at: usize) -> SyntaxError {
pub(crate) struct Numeral<'a> {
pub(crate) struct PassedOver<'s> {
pub(crate) struct Piece {
pub(crate) struct Quotes {
pub(crate) use found::{imported, said_by_antt_text, said_of_a_use};
pub(crate) use header::{
struct Lexer<'s> {
struct Listing {
type Inserted = (Token, Box<str>, Option<(u32, usize, usize)>);
use antt_text::atoms;
use antt_text::lexer::{forbidden, is_forbidden};
use antt_text::names::Made;
use crate::error::SyntaxError;
use crate::matter::parse::{Finding, MadeFor, Note, NumeralReadAs};
use crate::message::{Parts, Place};
use crate::span::Span;
use found::ending;
use std::borrow::Cow;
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
};
};
};
