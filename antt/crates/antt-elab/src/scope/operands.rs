// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The compound operands: `elim`, the cubical forms, levels, tuples and records.

use super::*;
use crate::tactic::Former;

impl<'a, 't> Scoper<'a, 't> {
    /// `elim` from parts already scoped to raw references: the cases' patterns, already read back,
    /// are made again by the builder's pattern formers. Its one error is the deep-nesting refusal
    /// of a pattern. Never inlined, as the finishers below.
    #[inline(never)]
    pub(super) fn finish_elim(
        &mut self,
        scrut: Option<TmRef>,
        motives: Vec<TmRef>,
        cases: Vec<Case>,
        at: Span,
    ) -> SResult<TmRef> {
        let mut cs = Vec::with_capacity(cases.len());
        for c in cases {
            let mut pats = Vec::with_capacity(c.pats.len());
            for p in c.pats {
                pats.push(self.built_arg_pat(p, c.con_span)?);
            }
            cs.push(b::Case {
                con: Self::built_pat_head(c.con),
                at: c.con_span,
                pats,
                body: grp!(self).raw_node(c.body),
            });
        }
        let g = grp!(self);
        let scrut = scrut.map(|r| g.raw_node(r));
        let motives = motives.into_iter().map(|r| g.raw_node(r)).collect();
        let n = g.elim(scrut, motives, cs, at);
        Ok(self.placed(n, at))
    }

    fn built_pat_head(h: PatHead) -> b::PatHead<'t> {
        match h {
            PatHead::Con(cs) => b::PatHead::Con(cs),
            PatHead::Sibling(t) => b::PatHead::Sibling(crate::names::NameRef::of_name_tok(t)),
            PatHead::Def(g) | PatHead::As(g, _) => b::PatHead::Def(g),
            PatHead::Rest => b::PatHead::Rest,
        }
    }

    pub(super) fn built_arg_pat(&mut self, p: ArgPat, whole: Span) -> SResult<b::ArgPat<'t>> {
        Ok(match p {
            ArgPat::Explicit(p) => b::ArgPat::explicit(self.built_pat(p, whole)?),
            ArgPat::Named(field, p) => {
                self.bound.labels.insert(self.text(field.tok).to_string());
                let (name, p) = (
                    crate::names::NameRef::of_name_tok(field.tok),
                    self.built_pat(p, whole)?,
                );
                match field.instance {
                    true => b::ArgPat::instance(name, p),
                    false => b::ArgPat::named(name, p),
                }
            }
        })
    }

    /// The builder's pattern for one already read back. It probes the stack as the read-back does:
    /// a long operator pattern nests deep without its text nesting. `whole`: where a refusal is said.
    fn built_pat(&mut self, mut p: Pat, whole: Span) -> SResult<b::Pat<'t>> {
        self.probe(whole)?;
        Ok(match &mut p {
            Pat::Var(t) => b::Pat::var(self.var_of(*t)),
            Pat::Anon(t) => b::Pat::anon(Blank::of_underscore(self.var_of(*t))),
            Pat::Hyp(x, h) => b::Pat::hyp(self.var_of(*x), self.var_of(*h)),
            Pat::Tuple(ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for p in std::mem::take(ps) {
                    out.push(self.built_pat(p, whole)?);
                }
                grp!(self).pat_tuple(out, whole)
            }
            Pat::Record(span, labels, ps) => {
                let mut out = Vec::with_capacity(ps.len());
                for (label, p) in labels.iter().zip(std::mem::take(ps)) {
                    let label = crate::names::NameRef::of_name_tok(*label);
                    out.push((label, self.built_pat(p, whole)?));
                }
                let (fields, rest) = (out, labels.rest);
                grp!(self).pat_record(b::RecordPattern { fields, rest }, *span)
            }
            Pat::Con { con, span, pats } => {
                let mut out = Vec::with_capacity(pats.len());
                for p in std::mem::take(pats) {
                    out.push(self.built_arg_pat(p, whole)?);
                }
                let con = std::mem::replace(con, PatHead::Con(Vec::new()));
                grp!(self).pat_con(Self::built_pat_head(con), out, *span)
            }
        })
    }

    // ---- the cubical operands and levels, made by the builder's formers
    // Never inlined: their locals (the builder's cofibrations, faces and nodes are larger than raw
    // references) must not be in `seq_item`'s frame. The last three are handed parts already scoped.

    #[inline(never)]
    pub(super) fn item_cof(&mut self, cof: &'a cst::Cof, proof: bool, at: Span) -> SResult<TmRef> {
        let c = self.cof(cof, at)?;
        let g = grp!(self);
        let n = if proof { g.prf(c, at) } else { g.cof(c, at) };
        Ok(self.placed(n, at))
    }

    #[inline(never)]
    pub(super) fn item_sys(
        &mut self,
        sys: &'a cst::Sys,
        first: bool,
        at: Span,
    ) -> SResult<SeqItem> {
        let faces = self.faces(sys)?;
        if faces.is_empty() && self.frames.means(LIST_NIL).is_some() {
            self.note(at, NO_EMPTY_LIST.to_string(), false);
        }
        let g = grp!(self);
        Ok(if first {
            let n = g.sys(faces, at);
            SeqItem::Operand(self.placed(n, at))
        } else {
            // (the restriction is the operator resolver's to place: it takes raw faces)
            SeqItem::Restrict(g.raw_faces(faces, at), at)
        })
    }

    #[inline(never)]
    pub(super) fn item_levels(&mut self, levels: &'a [cst::Level], at: Span) -> SResult<SeqItem> {
        // (level arguments are the operator resolver's to place: it takes raw levels)
        let mut ls = Vec::new();
        for l in levels {
            let l = self.level(l, at)?;
            ls.push(grp!(self).raw_level(l, at));
        }
        Ok(SeqItem::Levels(ls, at))
    }

    #[inline(never)]
    pub(super) fn item_type(&mut self, level: &'a cst::Level, at: Span) -> SResult<TmRef> {
        let l = self.level(level, at)?;
        let n = grp!(self).universe(l, at);
        Ok(self.placed(n, at))
    }

    #[inline(never)]
    pub(super) fn finish_coe(
        &mut self,
        kind: Coercion,
        [r, s]: [TmRef; 2],
        (dim, line): (TokIx, TmRef),
        body: TmRef,
        at: Span,
    ) -> TmRef {
        let dim = self.var_of(dim);
        let g = grp!(self);
        let parts = b::Coe {
            from: g.raw_node(r),
            to: g.raw_node(s),
            dim,
            line: g.raw_node(line),
            body: g.raw_node(body),
        };
        let n = g.coercion(kind, parts, at);
        self.placed(n, at)
    }

    #[inline(never)]
    pub(super) fn finish_hcom(
        &mut self,
        [r, s, cap]: [TmRef; 3],
        tubes: Vec<b::Tube<'t>>,
        at: Span,
    ) -> TmRef {
        let g = grp!(self);
        let parts = b::Hcom {
            from: g.raw_node(r),
            to: g.raw_node(s),
            cap: g.raw_node(cap),
            tubes,
        };
        let n = g.hcom(parts, at);
        self.placed(n, at)
    }

    #[inline(never)]
    pub(super) fn finish_com(
        &mut self,
        [r, s]: [TmRef; 2],
        (dim, line): (TokIx, TmRef),
        cap: TmRef,
        tubes: Vec<b::Tube<'t>>,
        at: Span,
    ) -> TmRef {
        let dim = self.var_of(dim);
        let g = grp!(self);
        let parts = b::Com {
            from: g.raw_node(r),
            to: g.raw_node(s),
            dim,
            line: g.raw_node(line),
            cap: g.raw_node(cap),
            tubes,
        };
        let n = g.com(parts, at);
        self.placed(n, at)
    }

    // ---- the compound operands that bind nothing, made by the builder's formers
    // Each wraps its parts, already scoped to raw references, as nodes again and calls the former.
    // Never inlined, and called only after the parts are scoped: `seq_item`'s frame is paid per level.

    #[inline(never)]
    pub(super) fn finish_tuple(&mut self, parts: Vec<TmRef>, at: Span) -> TmRef {
        let g = grp!(self);
        let parts = parts.into_iter().map(|r| g.raw_node(r)).collect();
        let n = g.tuple(parts, at);
        self.placed(n, at)
    }

    #[inline(never)]
    pub(super) fn finish_record(
        &mut self,
        update_of: Option<TmRef>,
        fields: Vec<(TokIx, TmRef)>,
        at: Span,
    ) -> TmRef {
        let g = grp!(self);
        let fields = (fields.into_iter())
            .map(|(f, r)| (crate::names::NameRef::of_name_tok(f), g.raw_node(r)))
            .collect();
        let n = match update_of.map(|of| g.raw_node(of)) {
            Some(of) => g.record_update(of, fields, at),
            None => g.record_lit(fields, at),
        };
        self.placed(n, at)
    }

    /// The fields of `record { f : A; … }`, each type scoped under the binders before it. These are left in scope: the caller takes them out.
    #[inline(never)]
    pub(super) fn record_type_fields(
        &mut self,
        fields: &[cst::RecField],
    ) -> SResult<Vec<FieldRead<'t>>> {
        let (mut fs, outside) = (Vec::with_capacity(fields.len()), self.locals.len());
        for f in fields {
            let (label, at) = (self.text(f.name), self.span(f.name));
            if fields
                .iter()
                .take(fs.len())
                .any(|g| self.text(g.name) == label)
            {
                return self.finds_cold(at, |_| {
                    crate::matter::scope::Finding::FieldStandsTwiceInARecordType {
                        field: Self::label_spelling(label),
                    }
                });
            }
            let ty = self.expr_scoped(f.val)?;
            let x = match f.alias {
                Some((_, name)) => {
                    self.check_usable(f.name)?;
                    self.labels_before_as.push((f.name, name));
                    self.bind_tok(name, LocalKind::Term)?
                }
                None => self.bind_label(f.name)?,
            };
            fs.push((f.name, x, ty));
        }
        self.check_distinct(outside, &crate::matter::scope::BindsTogether::Record)?;
        Ok(fs)
    }

    #[inline(never)]
    pub(super) fn finish_record_type(&mut self, fields: Vec<FieldRead<'t>>, at: Span) -> TmRef {
        let g = grp!(self);
        let label = crate::names::NameRef::of_name_tok;
        let fields = (fields.into_iter())
            .map(|(f, x, r)| (label(f), x, g.raw_node(r)))
            .collect();
        let n = g.record_type_as(fields, at);
        self.placed(n, at)
    }

    // ---- cubical pieces

    pub(super) fn dim(&mut self, d: &cst::Dim) -> SResult<b::Dim<'t>> {
        match d {
            cst::Dim::End(t) => Ok(if self.toks.kind(*t) == TokKind::Numeral(0) {
                b::Dim::ZERO
            } else {
                b::Dim::ONE
            }),
            cst::Dim::Var(t) => {
                let text = self.text(*t);
                match self.lookup_local(text) {
                    // a λ- or pattern-bound name's sort is known only when checked; the elaborator
                    // rejects one that is not an interval variable
                    Some((_, l)) if l.kind != LocalKind::Cof => {
