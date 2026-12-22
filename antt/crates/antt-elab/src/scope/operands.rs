































                                        .contains(':')
                                        .then(|| of_a_slip(ColonSetTight)))
                                    .map_or(String::new(), |way| format!("; {way}")),
                                    .or_else(|| text
                                "`{text}` is not a level parameter in scope{way}",
                                // a spelling from another language
                                name: s.named_at(*t),
                                name: s.named_at(*t),
                                name: s.named_at(t),
                                text = crate::names::shown(&text),
                                way = (crate::habits::way(text))
                            ),
                            crate::matter::scope::Finding::BoundOfALevelParameter {
                            crate::matter::scope::Finding::NoSuchCofibration {
                            crate::matter::scope::Finding::NotALevel {
                            format!(
                            name: s.named_at(*t),
                            name: s.named_at(*t),
                            name: s.named_at(t),
                            self.span(*t),
                            }
                            }
                            }
                        (self.lent_levels.iter()).rfind(|it| it.0.canonical() == text) =>
                        );
                        b::Cof::var(var)
                        b::Level::param(k)
                        b::Level::param(lent.1)
                        crate::matter::scope::Finding::CofibrationWhereADimensionIsRead {
                        crate::matter::scope::Finding::LevelParameterAlreadyInScope {
                        crate::matter::scope::Finding::NoSuchDimension {
                        field: Self::label_spelling(label),
                        let (site, kind, var) = (self.site(l.site), l.kind, l.var);
                        let (site, kind, var) = (self.site(l.site), l.kind, l.var);
                        let s = self.site(self.span(self.levels[k as usize]));
                        Ok(b::Dim::var(var))
                        return self.err(
                        return self.finds_cold(at, |s| {
                        return self.finds_cold(self.span(*t), |s| {
                        return self.finds_cold(self.span(*t), |s| {
                        self.record(self.span(*t), s, ResKind::LevelParam);
                        self.record(self.span(*t), site, ResKind::Local(kind));
                        self.record(self.span(*t), site, ResKind::Local(kind));
                        unreachable!("the parser admits only numerals after +")
                        use crate::habits::{Slip::ColonSetTight, of_a_slip};
                        || self.lookup_frames(text).is_some() =>
                        }
                        }
                        }
                        });
                        });
                        });
                    // a λ- or pattern-bound name's sort is known only when checked; the elaborator
                    // rejects one that is not an interval variable
                    _ => {
                    base = a;
                    crate::matter::scope::Finding::FieldStandsTwiceInARecordType {
                    crate::names::NameRef::of_name_tok(field.tok),
                    false => b::ArgPat::named(name, p),
                    grp!(self).level_at_least(k, least, at);
                    if !least.can_be_a_bound(k) {
                    let (at, k) = (self.span(t), self.levels.len() as u32);
                    let body = s.cof(body, whole)?;
                    let i = s.bind_tok(name, LocalKind::Dim)?;
                    let label = crate::names::NameRef::of_name_tok(*label);
                    let least = self.level(&bound.least, at)?;
                    let TokKind::Numeral(k) = self.toks.kind(*n) else {
                    None => self.finds_cold(self.span(*t), |s| {
                    None => {
                    None if let Some(lent) =
                    None if self.lookup_local(text).is_some()
                    Ok(grp!(s).cof_forall(i, body, whole))
                    out.push((label, self.built_pat(p, whole)?));
                    out.push(self.built_arg_pat(p, whole)?);
                    out.push(self.built_pat(p, whole)?);
                    return self.err(self.span(t), why);
                    return self.finds_cold(self.span(t), |s| {
                    self.bind_tok(name, LocalKind::Term)?
                    self.built_pat(p, whole)?,
                    self.check_usable(f.name)?;
                    self.labels_before_as.push((f.name, name));
                    Some((_, l)) if l.kind != LocalKind::Cof => {
                    Some((_, l)) if l.kind != LocalKind::Dim => {
                    Some(_) => self.finds_cold(self.span(*t), |s| {
                    Some(k) => {
                    total += u64::from(k);
                    true => b::ArgPat::instance(name, p),
                    {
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
                    }),
                    }),
                    });
                    };
                (self.level_places).insert(self.text(t), self.levels.len() as u32);
                );
                .any(|g| self.text(g.name) == label)
                .iter()
                .take(fs.len())
                // `ℓ + m + n …` is the grammar's one left recursion, read by a loop, so the chain
                // can be longer than any stack is deep: sum it here (in u64: exact — at most 2³²
                // or the same refusal — as the summands one by one
                // tokens of at most 2³² each) into ONE node; the elaborator shifts by the total,
                // which the kernel's additive, monotone `Level::plus` turns into the same level —
                _ => unreachable!("the parser admits only numerals here"),
                at: c.con_span,
                b::Dim::ONE
                b::Dim::ZERO
                body: grp!(self).raw_node(c.body),
                con: Self::built_pat_head(c.con),
                false => later = Some(or(g, std::mem::replace(&mut meet, part), later.take())),
                for (label, p) in labels.iter().zip(std::mem::take(ps)) {
                for p in std::mem::take(pats) {
                for p in std::mem::take(ps) {
                grp!(self).level_max(l, r, whole)
                grp!(self).level_plus(base, total, whole)
                grp!(self).pat_con(Self::built_pat_head(con), out, *span)
                grp!(self).pat_record(b::RecordPattern { fields, rest }, *span)
                grp!(self).pat_tuple(out, whole)
                hidden: matches!((text, binds), ("∧" | "∨", false) | ("∀", true)),
                if let Some(bound) = l.bounds.iter().find(|it| it.name == t) {
                if let Some(why) = crate::names::no_level_name(self.text(t)) {
                if self.level_index(self.text(t)).is_some() {
                let (fields, rest) = (out, labels.rest);
                let (l, r) = (self.level(l, whole)?, self.level(r, whole)?);
                let (mut total, mut base) = (0u64, l);
                let (name, p) = (
                let base = self.level(base, whole)?;
                let con = std::mem::replace(con, PatHead::Con(Vec::new()));
                let j = s.bind_tok(name, LocalKind::Dim)?;
                let mut out = Vec::with_capacity(pats.len());
                let mut out = Vec::with_capacity(ps.len());
                let mut out = Vec::with_capacity(ps.len());
                let name = *name;
                let text = self.text(*t);
                let text = self.text(*t);
                let text = self.text(*t);
                match field.instance {
                match self.level_index(text) {
                match self.lookup_local(text) {
                match self.lookup_local(text) {
                name: s.named_at(t),
                None => self.bind_label(f.name)?,
                Ok((j, s.term(tb.body)?))
                pats,
                pats.push(self.built_arg_pat(p, c.con_span)?);
                return self.err(at, self.not_in_scope_at(text, self.locals.len(), at));
                return self.finds_cold(at, |_| {
                self.bound.labels.insert(self.text(field.tok).to_string());
                self.check_usable(t)?;
                self.connective(*kw, true)?;
                self.levels.push(t);
                self.record_binding(t, ResKind::LevelParam);
                self.scoped(|s| {
                Some((_, name)) => {
                Some(it.1)
                TokKind::Numeral(n) => b::Level::num(n),
                true => meet = g.cof_and(part, meet, at),
                while let cst::Level::Plus(a, _, n) = base {
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                });
                })?
            .collect();
            .collect();
            .map(|(f, r)| (crate::names::NameRef::of_name_tok(f), g.raw_node(r)))
            .map(|(f, x, r)| (label(f), x, g.raw_node(r)))
            // (`fun x. e`)
            // (no prelude lends it here, and nothing hides it)
            // (the restriction is the operator resolver's to place: it takes raw faces)
            _ => None,
            _ => None,
            _ => None,
            _ => None,
            _ => self.finds_cold(at, |s| crate::matter::scope::Finding::NoConnective {
            _ => self.named_spelled(text, at, at, usize::MAX)?,
            _ if a_part => None,
            ArgPat::Explicit(p) => b::ArgPat::explicit(self.built_pat(p, whole)?),
            ArgPat::Named(field, p) => {
            at,
            body: g.raw_node(body),
            cap: g.raw_node(cap),
            cap: g.raw_node(cap),
            crate::habits::way(sign).expect("in the table").to_string(),
            cs.push(b::Case {
            cst::Cof::Eq(l, _, r) => b::Cof::eq(self.dim(l)?, self.dim(r)?),
            cst::Cof::Forall { kw, name, body, .. } => {
            cst::Cof::Joined(..) => return self.joined(c, whole),
            cst::Cof::Paren { inner, .. } => self.cof(inner, whole)?,
            cst::Cof::Var(t) => {
            cst::Dim::End(t) => Ok(if self.toks.kind(*t) == TokKind::Numeral(0) {
            cst::Dim::Var(t) => {
            cst::Level::Max(l, _, r) => {
            cst::Level::Num(t) => match self.toks.kind(*t) {
            cst::Level::Paren { inner, .. } => self.level(inner, whole)?,
            cst::Level::Plus(..) => {
            cst::Level::Var(t) => {
            cst::Level::Var(t) if !self.is_name_tok(*t) => b::Level::blank(),
            dim,
            dim,
            for &t in &l.names {
            for p in c.pats {
            from: g.raw_node(r),
            from: g.raw_node(r),
            from: g.raw_node(r),
            fs.push((f.name, x, ty));
            if fields
            let (dim, body) = self.scoped(|s| {
            let (label, at) = (self.text(f.name), self.span(f.name));
            let at = f.cof.span(self.toks);
            let at = tb.cof.span(self.toks);
            let body = self.scoped(|s| s.term(f.body))?;
            let c = self.grouped(parts, last, at);
            let cof = self.cof(&f.cof, at)?;
            let cof = self.cof(&tb.cof, at)?;
            let l = self.cof(l, whole)?;
            let l = self.level(l, at)?;
            let mut pats = Vec::with_capacity(c.pats.len());
            let n = g.sys(faces, at);
            let n = grp!(self).cof(c, at);
            let name = tb.name;
            let ty = self.expr_scoped(f.val)?;
            let x = match f.alias {
            line: g.raw_node(line),
            line: g.raw_node(line),
            ls.push(grp!(self).raw_level(l, at));
            match and {
            None => g.record_lit(fields, at),
            None => l,
            None if !a_part && let Some(it) = Former::ALL.iter().find(|it| it.0 == text) => {
            None if binds && text != "∀" && crate::habits::way(text).is_some() => {
            out.push(b::Face { cof, at, body });
            out.push(b::Tube { cof, at, dim, body });
            parts.push((l, self.connective(*op, false)? == Former::And));
            Pat::Anon(t) => b::Pat::anon(Blank::of_underscore(self.var_of(*t))),
            Pat::Con { con, span, pats } => {
            Pat::Hyp(x, h) => b::Pat::hyp(self.var_of(*x), self.var_of(*h)),
            Pat::Record(span, labels, ps) => {
            Pat::Tuple(ps) => {
            Pat::Var(t) => b::Pat::var(self.var_of(*t)),
            PatHead::Con(cs) => b::PatHead::Con(cs),
            PatHead::Def(g) | PatHead::As(g, _) => b::PatHead::Def(g),
            PatHead::Rest => b::PatHead::Rest,
            PatHead::Sibling(t) => b::PatHead::Sibling(crate::names::NameRef::of_name_tok(t)),
            rest = r;
            return Ok(self.placed(n, at));
            s.bind_tok(name, LocalKind::Dim)?;
            s.expr(l.body)
            self.note(at, NO_EMPTY_LIST.to_string(), false);
            SeqItem::Joins(and, _) => Some((part(it)?, *and)),
            SeqItem::Joins(and, at) => Some((if *and { "∧" } else { "∨" }, *at)),
            SeqItem::Operand(self.placed(n, at))
            SeqItem::Operand(t) => g.raw_cof(*t),
            SeqItem::Restrict(g.raw_faces(faces, at), at)
            Some(it @ (Former::And | Former::Or)) if !binds => Ok(it),
            Some(it @ Former::Forall) if binds => Ok(it),
            Some(Named::Tactic(it)) => Former::of(it.shapes),
            Some(of) => g.record_update(of, fields, at),
            Some(r) => g.cof_or(l, r, at),
            to: g.raw_node(s),
            to: g.raw_node(s),
            to: g.raw_node(s),
            TokKind::QName => Some(self.item_qname(t, at)?),
            tubes,
            tubes,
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
            } else {
            }),
            }),
            });
            })?;
            },
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (dim, line): (TokIx, TmRef),
        (dim, line): (TokIx, TmRef),
        )
        // (level arguments are the operator resolver's to place: it takes raw levels)
        [r, s, cap]: [TmRef; 3],
        [r, s]: [TmRef; 2],
        [r, s]: [TmRef; 2],
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        at: Span,
        body: TmRef,
        cap: TmRef,
        cases: Vec<Case>,
        fields: &[cst::RecField],
        fields: Vec<(TokIx, TmRef)>,
        first: bool,
        for (part, and) in parts.into_iter().rev() {
        for c in cases {
        for f in &sys.faces {
        for f in fields {
        for l in levels {
        for tb in &t.tubes {
        if faces.is_empty() && self.frames.means(LIST_NIL).is_some() {
        if let Some((parts, last)) = parts.zip(last.and_then(part)) {
        if let Some(l) = l {
        kind: Coercion,
        last: b::Cof<'t>,
        let (g, mut meet, mut later) = (grp!(self), last, None);
        let (mut fs, outside) = (Vec::with_capacity(fields.len()), self.locals.len());
        let (sign, at) = first.expect("there is one");
        let (text, at) = (self.text(t), self.span(t));
        let a_part = self.ops_at(self.locals.len()).is_part(text);
        let body = self.scoped(|s| {
        let c = self.cof(cof, at)?;
        let dim = self.var_of(dim);
        let dim = self.var_of(dim);
        let faces = self.faces(sys)?;
        let fields = (fields.into_iter())
        let fields = (fields.into_iter())
        let first = items.iter().find_map(|it| match it {
        let former = match named {
        let g = grp!(self);
        let g = grp!(self);
        let g = grp!(self);
        let g = grp!(self);
        let g = grp!(self);
        let g = grp!(self);
        let g = grp!(self);
        let g = grp!(self);
        let g = grp!(self);
        let g = grp!(self);
        let l = self.level(level, at)?;
        let label = crate::names::NameRef::of_name_tok;
        let last = (items.last()).filter(|_| items.len() % 2 == 1);
        let last = self.cof(rest, whole)?;
        let motives = motives.into_iter().map(|r| g.raw_node(r)).collect();
        let mut cs = Vec::with_capacity(cases.len());
        let mut ls = Vec::new();
        let mut out = Vec::new();
        let mut out = Vec::new();
        let mut part = |it: &SeqItem| match it {
        let mut parts = Vec::new();
        let n = g.coercion(kind, parts, at);
        let n = g.com(parts, at);
        let n = g.elim(scrut, motives, cs, at);
        let n = g.hcom(parts, at);
        let n = g.record_type_as(fields, at);
        let n = g.tuple(parts, at);
        let n = grp!(self).universe(l, at);
        let n = if proof { g.prf(c, at) } else { g.cof(c, at) };
        let n = match update_of.map(|of| g.raw_node(of)) {
        let name = l.name;
        let named = match self.toks.kind(t) {
        let or = |g: &mut b::Group<'t>, l, later| match later {
        let parts = b::Coe {
        let parts = b::Com {
        let parts = b::Hcom {
        let parts = items.as_chunks().0.iter().map(|[it, then]| match then {
        let parts = parts.collect::<Option<Vec<_>>>();
        let parts = parts.into_iter().map(|r| g.raw_node(r)).collect();
        let scrut = scrut.map(|r| g.raw_node(r));
        match d {
        match former {
        match h {
        motives: Vec<TmRef>,
        Ok(())
        Ok((name, body))
        Ok(fs)
        Ok(if first {
        Ok(match &mut p {
        Ok(match c {
        Ok(match l {
        Ok(match p {
        Ok(out)
        Ok(out)
        Ok(self.grouped(parts, last, whole))
        Ok(self.placed(n, at))
        Ok(self.placed(n, at))
        Ok(self.placed(n, at))
        Ok(SeqItem::Levels(ls, at))
        or(g, meet, later)
        parts: Vec<(b::Cof<'t>, bool)>,
        scrut: Option<TmRef>,
        self.check_distinct(outside, &crate::matter::scope::BindsTogether::Record)?;
        self.err(
        self.no_face_here(sign, at)
        self.placed(n, at)
        self.placed(n, at)
        self.placed(n, at)
        self.placed(n, at)
        self.placed(n, at)
        self.placed(n, at)
        self.probe(whole)?;
        self.probe(whole)?;
        self.probe(whole)?;
        sys: &'a cst::Sys,
        tubes: Vec<b::Tube<'t>>,
        tubes: Vec<b::Tube<'t>>,
        update_of: Option<TmRef>,
        while let cst::Cof::Joined(l, op, r) = rest {
        }
        }
        }
        }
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
        })
        })
        })
        })
        })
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
    #[cold]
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
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    ) -> b::Cof<'t> {
    ) -> SResult<SeqItem> {
    ) -> SResult<TmRef> {
    ) -> SResult<Vec<FieldRead<'t>>> {
    ) -> TmRef {
    ) -> TmRef {
    ) -> TmRef {
    ) -> TmRef {
    // ---- cubical pieces
    // ---- the compound operands that bind nothing, made by the builder's formers
    // ---- the cubical operands and levels, made by the builder's formers
    // Each wraps its parts, already scoped to raw references, as nodes again and calls the former.
    // Never inlined, and called only after the parts are scoped: `seq_item`'s frame is paid per level.
    // Never inlined: their locals (the builder's cofibrations, faces and nodes are larger than raw
    // references) must not be in `seq_item`'s frame. The last three are handed parts already scoped.
    /// [`Self::cof`] of a chain. (Never inlined: that frame is paid at each level of a nest.)
    /// `(i. A)`
    /// `elim` from parts already scoped to raw references: the cases' patterns, already read back,
    /// `parts`, each with whether `∧` follows it, and then `last`: `∧` binds tighter than `∨`, and both group to the right.
    /// A cofibration formula. `whole` is the span of the formula this is part of, as the caller
    /// A level expression. `whole`: the span of the item it stands in, as for [`Scoper::cof`].
    /// a long operator pattern nests deep without its text nesting. `whole`: where a refusal is said.
    /// A sequence with a connective among its items: cofibrations in parentheses and variables, joined.
    /// are made again by the builder's pattern formers. Its one error is the deep-nesting refusal
    /// Bring a declaration's level parameters into scope (distinct among themselves and from
    /// of a pattern. Never inlined, as the finishers below.
    /// recursion probes once per connective; the span is not recomputed per node).
    /// The builder's pattern for one already read back. It probes the stack as the read-back does:
    /// The connective `sign` stands at `at`, in what is no cofibration.
    /// The connective that the name at `t` stands for. `binds`: it stands before a dimension and a dot.
    /// the enclosing modules'), recording their binding occurrences.
    /// The fields of `record { f : A; … }`, each type scoped under the binders before it. These are left in scope: the caller takes them out.
    /// wrote it down: where the refusal of a formula nested deeper than the stack is located (the
    fn built_pat(&mut self, mut p: Pat, whole: Span) -> SResult<b::Pat<'t>> {
    fn built_pat_head(h: PatHead) -> b::PatHead<'t> {
    fn connective(&mut self, t: TokIx, binds: bool) -> SResult<Former> {
    fn faces(&mut self, sys: &cst::Sys) -> SResult<Vec<b::Face<'t>>> {
    fn grouped(
    fn joined(&mut self, mut rest: &cst::Cof, whole: Span) -> SResult<b::Cof<'t>> {
    pub(super) fn built_arg_pat(&mut self, p: ArgPat, whole: Span) -> SResult<b::ArgPat<'t>> {
    pub(super) fn cof(&mut self, c: &cst::Cof, whole: Span) -> SResult<b::Cof<'t>> {
    pub(super) fn dim(&mut self, d: &cst::Dim) -> SResult<b::Dim<'t>> {
    pub(super) fn finish_coe(
    pub(super) fn finish_com(
    pub(super) fn finish_elim(
    pub(super) fn finish_hcom(
    pub(super) fn finish_record(
    pub(super) fn finish_record_type(&mut self, fields: Vec<FieldRead<'t>>, at: Span) -> TmRef {
    pub(super) fn finish_tuple(&mut self, parts: Vec<TmRef>, at: Span) -> TmRef {
    pub(super) fn item_cof(&mut self, cof: &'a cst::Cof, proof: bool, at: Span) -> SResult<TmRef> {
    pub(super) fn item_levels(&mut self, levels: &'a [cst::Level], at: Span) -> SResult<SeqItem> {
    pub(super) fn item_sys(
    pub(super) fn item_type(&mut self, level: &'a cst::Level, at: Span) -> SResult<TmRef> {
    pub(super) fn joined_in_a_term(&mut self, items: &[SeqItem], at: Span) -> SResult<TmRef> {
    pub(super) fn level(&mut self, l: &cst::Level, whole: Span) -> SResult<b::Level> {
    pub(super) fn line(&mut self, l: &cst::Line) -> SResult<(TokIx, TmRef)> {
    pub(super) fn no_face_here<T>(&self, sign: &str, at: Span) -> SResult<T> {
    pub(super) fn push_levels(&mut self, l: Option<&cst::LevelParams>) -> SResult<()> {
    pub(super) fn record_type_fields(
    pub(super) fn tubes(&mut self, t: &cst::Tubes) -> SResult<Vec<b::Tube<'t>>> {
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
//! The compound operands: `elim`, the cubical forms, levels, tuples and records.
impl<'a, 't> Scoper<'a, 't> {
use crate::tactic::Former;
use super::*;
}
