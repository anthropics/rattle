

























                            "` coerced back along its tube",
                            "box: the cap differs from the side on `",
                            .value(ty)
                            .value(ty)
                            .versus(t, sides)
                            .versus(t, turned)
                            .words("` both hold")
                            .words("` disagree where both hold")
                            .words(format!("` binds {n}"))
                            _ => "split components disagree where `",
                            _ => None,
                            face,
                            false => "hcom: a tube at r differs from the cap",
                            Tm::ExtLam(_, body) => Some(body),
                            true => "hcom: two tubes disagree on their overlap",
                            Val::NONE => "the components of a system of types disagree where `",
                        "` must be a cofibration in the type's own bound dimensions and 0, 1 only (no other interval variable, no cofibration variable): otherwise the type is not Kan",
                        "every face of `",
                        "field {} is `{}`, the type has `{}` there",
                        "it has {} field(s), the type has {}",
                        &*ts.name_str(given(k)),
                        &*ts.name_str(labels[k])
                        (to.about("`", t, "` applies `").text(ts.arg(all, 0)).words(given))
                        (to.about("box: the sides on `", later, "` and `").text(earlier))
                        (to.about(what, earlier, "` and `").text(later))
                        )
                        .about(
                        .map(|it| it.to_string()),
                        .value(asked),
                        .value(built)
                        .value(ty)
                        .versus(t, sides)
                        .versus(t, sides),
                        .versus(t, sides),
                        .versus(t, sides),
                        .versus(t, turned),
                        .versus(t, turned),
                        .words(" under another"),
                        .words("` does not ask for (λ, λ𝕀, λ𝔽 and λ* are distinct forms)"),
                        .words("`, but is checked against one at `")
                        .words("in_s: the element does not restrict to the prescribed partial element")
                        .words("the abstraction's body does not restrict to the boundary its type prescribes")
                        .words("two faces of the extension type disagree where both hold")
                        .words("vin: under r = 0 the B-component differs from the equivalence applied to the A-component")
                        .words(format!("the constructor `{con}` builds a `{of}` at index {} `", k + 1))
                        above
                        at = ts.arg(all, 0);
                        fields.len(),
                        if by.carried || matches!(form, Tm::HCom(_)) =>
                        k + 1,
                        k == next && std::mem::discriminant(&it) == form && heads > 0
                        labels.len()
                        let (_, above): (TmId, Option<_>) = met[n];
                        let given = format!("` at {} dimension(s) but its type `", all.len() - 1);
                        let got = std::iter::successors(Some(t), inner).count() - 1;
                        let inner = |&it: &TmId| match ts.get(it) {
                        let said = format!("` abstracts {got} dimension(s) but is checked against the {n}-ary extension type `");
                        let ty = to.r.m.former(one);
                        let what = match by.compared.1 {
                        matches!(ts.get(t), Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..))
                        t,
                        to.about("`", t, &said).value(ty).words("`")
                        to.about("the face `", face, "` of `").depth = depth;
                        to.depth = to.names.len();
                        to.names.extend(dims);
                        to.text(t).words("` can never hold (its cofibration is inconsistent in the bound dimensions): a dead face is refused")
                        to.words(format!("the constructor `{con}` of `{of}` is checked against `"))
                        to.words(match overlap {
                        to.wrong_head(at, "is applied to dimensions but has", "extension", ty)
                        to.wrong_head(t, "is a λ* checked against", "function", ty)
                        })
                        };
                        };
                    "` do not have one sort (one universe level, or all pretypes): `",
                    "`",
                    "`: an fcoe moves along the INDICES of its sort; parameter #{k} of the line varies with `{}` (that is coe's to do)",
                    "`: the line of a tcoe must be an INDEXED data sort applied to exactly its parameters, `z. X ps(z)`",
                    "the components of the system of types `",
                    &*ts.name_str(x)
                    (_, View::Ext(n, ..)) => {
                    (_, View::Pi(..)) => (to.about("`", t, "` binds a proof, which its type `"))
                    (Tm::Box(_), [Some(face), None]) => to
                    (Tm::Box(_), [Some(later), Some(earlier)]) => {
                    (Tm::Ext(..), _) => to
                    (Tm::ExtApp(all), _) => {
                    (Tm::ExtApp(all), View::Ext(n, ..)) => {
                    (Tm::ExtLam(..), _) => to
                    (Tm::HCom(_) | Tm::Box(_) | Tm::Cap(_), _)
                    (Tm::InS(_), _) => to
                    (Tm::LamP(..), _) => {
                    (Tm::Sys(_), [Some(later), Some(earlier)]) => {
                    (Tm::VIn(_), _) => to
                    ),
                    ),
                    ),
                    .value(by.domain)
                    .versus(t, sides)
                    .words("` does not ask for (λ, λ𝕀, λ𝔽 and λ* are distinct forms)")
                    .words(format!("`: {why}"))
                    @ (Tm::App(..) | Tm::Pi(..) | Tm::Let(..) | Tm::Ext(..) | Tm::ExtLam(..)) => {
                    _ => "` does not fit the fields of `",
                    _ => "a term",
                    _ => ("a (Kan) type in some universe", "a pretype"),
                    _ => false,
                    _ => format!(
                    _ => return None,
                    _ => to.wrong_head(t, "is a dimension abstraction checked against", "extension", ty),
                    _ => to.wrong_head(t, "is a function checked against", "function", ty),
                    at = to.goes_under(at);
                    at,
                    Err(No("ExpectedType"))
                    false => (to.about(" and `", ts.arg(all, 2 * then.0 + 1), "` is ")).sort(then.1),
                    it
                    let form = if let Tm::Box(_) = form { "box" } else { "cap" };
                    let names = (way.iter().rev()).flat_map(|&(n, k)| bound_over(ts, met[n].0, k));
                    let up = |&(n, _): &(usize, usize)| {
                    let way = Vec::from_iter(std::iter::successors(above, up));
                    names.extend(more);
                    None => to.about(
                    None => to.r.own_names.get(c.con as usize)?.clone(),
                    None => {
                    None if kind == K::IndexMismatch => return None,
                    return None;
                    return None;
                    return Some((t, names.collect()));
                    self.m.refused = (its, cx.depth, [Val::STAR, Val::NONE]);
                    Some((face, _)) => {
                    Some((k, [built, asked])) => to
                    Some(data) => [&data.con(c).name, &data.sorts[data.con(c).sort as usize].name]
                    Some(k) if fields.len() == labels.len() => format!(
                    t = part;
                    t,
                    Tm::CLam(..) => "a cofibration",
                    Tm::CofType => ("a type", "the sort of cofibrations 𝔽"),
                    Tm::ExtBody(..) | Tm::Spec(_) => true,
                    Tm::ILam(..) => "a dimension",
                    Tm::IType => ("a type", "the interval 𝕀"),
                    Tm::Lam(..) | Tm::ILam(..) | Tm::CLam(..) => {
                    Tm::PrfType(_) => ("a type", "a proof sort [φ]"),
                    Tm::Sys(_) => matches!(ts.get(t), Tm::ExtBody(..)),
                    to.words("a function out of a proof sort [φ] is written λ* (it must carry φ): ");
                    to.words(format!("{form}: the type it carries is not well formed — "));
                    todo.push((part, at, above, false));
                    todo.push((part, at, above, true));
                    true => (to.words(" under one clause of its face and ").sort(then.1))
                    View::RecTy(..) => "` does not fit the field telescope `",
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
                    };
                "(not shown: writing it out takes more than {TO_READ} steps. A definition is written by its name, so making a shared part a definition may make it small enough)"
                "` but the type's hypothesis is different",
                "` does not cover the context (its disjunction is not entailed)",
                "` is a pretype, not a term: it is in no universe, so it has no type",
                "` is an interval or cofibration variable used as a term",
                "`",
                "`",
                "`",
                "`: the line of an fcoe must be an INDEXED data sort applied to its parameters and indices (at a sort without indices a formal coercion is its argument and is not written)",
                "a universe level beyond the kernel's bound of {} for written levels",
                "the split `",
                "λ* assumes `",
                #[expect(clippy::disallowed_methods, reason = "the check has read it")]
                (to.about("expected a type, but `", t, "` has type `").value(one)).words("`")
                (to.about("the record `", t, fit).value(ty))
                (to.text(ts.arg(all, 2 * first.0 + 1)).words("` is ")).sort(first.1);
                )
                );
                );
                .value(other)
                .versus(t, sides),
                .words("` but is expected to have type `")
                .words("`")
                .words("`"),
                .words("vin: the V type it carries is not the type it is checked against")
                [(A_JUDGMENT, a, None), (A_JUDGMENT, b, None)]
                [(A_JUDGMENT, ty, Some(a)), (A_JUDGMENT, ty, Some(b))]
                [(A_JUDGMENT, ty, Some(tm)), ("", ty, None)]
                _ => all.len().saturating_sub(1),
                after = less;
                antt_terms::level::Level::INPUT_MAX
                at = head(by.behind);
                at = head(by.behind);
                at = of;
                at = of;
                at = to.goes_under(t);
                continue;
                Error::new(K::Internal, said)
                for _ in 0..by.behind {
                if by.carried {
                if of_the_cube(ts.get(t), k) {
                if to.r.m.kind_of(by.domain) == Some(new::Kind::ProofSort) {
                let (at, above) = (at + more, Some((met.len() - 1, k)));
                let (body, ty) = (body?, self.eval(empty.0.env, ty));
                let (dims, _, faces) = ts.ext_parts(t)?;
                let (k, x) = (to.r.m.parameter_that_varies()? + 1, first_bound(ts, t)?.1[0]);
                let (wanted, is) = match form {
                let [con, of] = match to.r.g.data(c.data) {
                let binds = match ts.get(at) {
                let dead = |it: &(TmId, TmId)| ours.get(&it.0) == Some(&by.faces[0]);
                let fit = match to.r.m.view(ty) {
                let given = |k| ts.field(fields, k).0;
                let has = format!("` has no field `{}`; its type is `", &*ts.name_str(field));
                let has = to.r.m.data(d).sorts[sort as usize].indices.len();
                let how = if all.len() - 4 > has { "more" } else { "fewer" };
                let labels = to.r.m.terms.labels(to.r.m.labels(ty));
                let labels = Vec::from_iter(labels.iter().map(|&it| to.r.name(it)));
                let mut all = (0..fields.len()).map(|k| ts.field(fields, k).0);
                let mut seen = Set::new();
                let new::Node::Data(d, sort, _) = to.r.m.node(to.r.m.terms.head_of(line)) else {
                let new::Node::TCoe([_, _, line, _], _) = to.r.m.node(text) else {
                let of_the_run = match ts.get(part) {
                let overlap = by.faces[1] != new::Tm(0);
                let said = format!(
                let said = format!("`: {how} indices in the tuple than the sort's telescope has");
                let said = format!("the field name `{}` occurs twice in `", &*ts.name_str(twice));
                let said = format!("this is a bug in antt: the kernel refuses this ({kind:?}), but the elaborator's checker accepts it; please report it with the file");
                let Some(less) = after.checked_sub(1) else {
                let turned = [other, one];
                let twice = all.find(|&it| !seen.insert(it))?;
                let ty = to.r.m.former(one);
                let ty = to.r.m.former(one);
                let ty = to.r.m.former(one);
                let why = match (0..fields.len()).find(|&k| labels.get(k) != Some(&given(k))) {
                match (form, faces) {
                match (form, to.r.m.view(ty)) {
                match (form, to.r.m.view(ty)) {
                match first.0 == then.0 {
                match index {
                match ts.sys_parts(faces).into_iter().find(dead) {
                None => {}
                None if k == 0 => return None,
                Ok(new::Sort::Binder) => {
                other => other.map(drop),
                phi,
                return Some(("body", name, self.denied(empty, body, Some(ty)).err()?));
                self.step();
                Some((part, more)) => {
                t,
                t,
                t,
                t,
                Tm::App(..) => 0,
                to.about(
                to.about(
                to.about("`", at, "` applies a partial element outside its cofibration")
                to.about("`", at, &format!("` binds {binds}, which its type's domain `"))
                to.about("`", of, &has).value(one).words("`")
                to.about("`", t, "` is not a cofibration")
                to.about("`", t, "` is not a dimension")
                to.about("`", t, &said)
                to.about("`", t, &said)
                to.about("cannot infer the type of `", t, "`; ascribe it with `the`")
                to.about(&format!("expected {wanted}, but `"), t, &format!("` is {is}"))
                to.about(&said, t, "`")
                to.words("box: the composite type it carries is not the type it is checked against")
                to.words("the argument of a [φ]-function must be *")
                to.wrong_head(at, "is applied to an argument but has", "function", one)
                to.wrong_head(of, "is an out_s of something with", "expected", one)
                to.wrong_head(of, "is projected from but has", "record", one)
                to.wrong_head(t, "is a record checked against", "record", one)
                to.wrong_head(t, "is an in_s checked against", "expected", one)
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                }
                } else if is_it(part, at) && !(of_the_run && matches!(ts.get(part), Tm::App(..))) {
                } else if of_the_run && at <= depth {
                };
                };
                };
                };
                };
                };
                };
                };
                };
            && let Some(face) = ts.children_under(t).iter().skip(4).position(later)
            (0..behind).fold(t, |t, _| if let Tm::App(f, _) = ts.get(t) { f } else { t })
            (K::BoundaryMismatch, form) if both => {
            (K::CannotInfer, _) => {
            (K::CannotInfer, Tm::Prf) => to.words("* used as a term"),
            (K::CofibrationNotEntailed, Tm::App(..)) => {
            (K::CofibrationNotEntailed, Tm::Sys(_)) => to.about(
            (K::ExpectedCofibration, _) => to.words("a cofibration used as a term"),
            (K::ExpectedCofibration, _) if one == Val::COF_SORT => {
            (K::ExpectedDataType | K::IndexMismatch, Tm::Con(c, _)) => {
            (K::ExpectedDataType, Tm::FCoe(..)) => to.about(
            (K::ExpectedDataType, Tm::TCoe(_)) => {
            (K::ExpectedDimension, _) => to.words("a dimension used as a term"),
            (K::ExpectedDimension, _) if one == Val::INTERVAL => {
            (K::ExpectedDimension, Tm::Var(_)) => to.about(
            (K::ExpectedFunction, _) if by.domain != Val::NONE => {
            (K::ExpectedFunction, form) => {
            (K::ExpectedFunction, Tm::App(..)) => {
            (K::ExpectedPath, form @ (Tm::ExtApp(_) | Tm::ExtLam(..))) => {
            (K::ExpectedRecord, Tm::Proj(of, _)) => {
            (K::ExpectedRecord, Tm::Rec(_)) => {
            (K::ExpectedType | K::NotKan, _) => {
            (K::ExpectedType | K::NotKan, form) if one == Val::STAR => {
            (K::ExpectedType | K::NotKan, Tm::Sys(all)) if let Some([first, then]) = by.sorts => {
            (K::ExtBoundaryScope, Tm::Ext(..)) => {
            (K::FieldMismatch, Tm::Rec(fields)) => {
            (K::IndexMismatch, Tm::TCoe(all)) => {
            (K::InvalidRecordType, Tm::RecTy(fields)) => {
            (K::LevelTooLarge, _) => to.words(format!(
            (K::TypeMismatch | K::AnnotationMismatch | K::ExpectedComposite, Tm::Box(_)) if both => {
            (K::TypeMismatch | K::AnnotationMismatch | K::ExpectedVType, Tm::VIn(_)) if both => to
            (K::TypeMismatch, _) if both => (to.about("`", t, "` has type `").value(one))
            (K::TypeMismatch, _) if one == Val::INTERVAL => {
            (K::TypeMismatch, Tm::FCoe(..)) => {
            (K::TypeMismatch, Tm::InS(_)) => {
            (K::TypeMismatch, Tm::LamP(phi, _)) => to.about(
            (K::TypeMismatch, Tm::OutS(of)) => {
            (K::UnknownField, Tm::Proj(of, field)) => {
            (of_the_rules(no.0)?, self.m.refused_by(), self.m.refused);
            (ts.get(t), depth < by.compared.0 as usize)
            )),
            ));
            ),
            ),
            ),
            ),
            ),
            // (the head of an application, and the last part of a binder, may go on with the run)
            _ => return None,
            _ => usize::MAX,
            _ if by.pretype.is_some() => to.about(
            Asked::Declared(it, limits) => return self.fault_of(limits, it),
            Asked::Def(name, ty, body) => [(name, ty, body), ("", ty, None)],
            Asked::Judge(Statement::Equal { ty, a, b }) => {
            Asked::Judge(Statement::EqualTypes { a, b }) => {
            Asked::Judge(Statement::Holds { ty, tm }) => {
            depth,
            Err(found) => found.filter(|it| declared || it.kind == kind),
            for (k, (part, more)) in all.into_iter().enumerate().rev() {
            heads -= 1;
            if !goes_on {
            inner = next;
            let (next, more) = first_bound(ts, inner).unwrap_or((inner, vec![ts.name("i")]));
            let after = after.get(&listed).copied().unwrap_or(0);
            let all = ts.children_under(t);
            let Err(no) = self.denied(empty, ty, None) else {
            let its = ts.children_under(t).into_iter().map(|it| it.0);
            let listed = k + usize::from(unlisted.is_none());
            let next = match ts.get(t) {
            levels,
            match self.found_in(&ours, (t, names.len() as u32), it, after) {
            met.push((t, above));
            names,
            names.extend(bound_over(ts, t, 4 + face + 1));
            names.extend(more);
            None => match self.m.sort_in(cx, its) {
            None => self.words("a pretype"),
            Ok(()) => ours.then(|| {
            r: self,
            return Ok(());
            return Part::Words(format!(
            return Some((within, Vec::new()));
            said: Vec::new(),
            Some(("type", name, no))
            Some(it) => self.words("a type in `").value(it).words("`"),
            Some(new::Node::App(_, args)) => args.len(),
            Some(ty) => self.m.check_in(cx, its, ty),
            { its }.find(|part| ours.get(part) == Some(&it))
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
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
            },
            };
            };
        &mut self,
        &mut self,
        &mut self,
        &mut self,
        (cx, names, levels): (new::Cx, &[Name], &[Arc<str>]),
        (self.said).push(self.r.g.shown(t, names, self.levels.to_vec()));
        (text != new::Tm(0) || by.pretype.is_some()).then_some(())?;
        (text, depth): (new::Tm, u32),
        (within, top): (TmId, u32),
        // (a long application is several)
        // (of each text that is gone into: the one above it, and which part of that it is)
        // (what the rule has bound for its premise: the dimensions of a cube, or that of a tube)
        _ => false,
        _ => Vec::from_iter(ts.shape(t).and_then(|it| it.1[k].binder)),
        AnnotationMismatch,
        asked: Asked<'_>,
        BoundaryMismatch,
        CannotInfer,
        CofibrationNotEntailed,
        Err(Some(no.worded(said, at)))
        ExpectedCofibration,
        ExpectedComposite,
        ExpectedDataType,
        ExpectedDimension,
        ExpectedFunction,
        ExpectedPath,
        ExpectedRecord,
        ExpectedType,
        ExpectedVType,
        ExtBoundaryScope,
        FieldMismatch,
        for (k, &it) in way.iter().enumerate().rev() {
        held.map_err(|no| self.refused(names, levels, t, no))
        if is_it(within, top) {
        if let (Tm::HCom(_) | Tm::Box(_) | Tm::Cap(_), true) =
        if self.steps() > q.until {
        IndexMismatch,
        InvalidRecordType,
        kind: K,
        let ([one, other], mut at) = (sides, t);
        let (kind, by, (text, depth, sides)) =
        let (mut met, mut todo) = (Vec::new(), vec![(within, top, None, true)]);
        let (mut t, mut names) = (root, names.to_vec());
        let (no, lead) = (no.ok_or(None)?, format!("in the {part} of `{name}`: "));
        let (part, names) = first_bound(self.r.ts, t).expect("it binds");
        let (ts, form) = (self.ts, std::mem::discriminant(&self.ts.get(within)));
        let (ts, mut all) = (self.ts, Vec::new());
        let after: Map<_, _> = self.m.refused_after.iter().copied().rev().collect();
        let all = match asked {
        let at = no.term;
        let both = other != Val::NONE;
        let declared = matches!(asked, Asked::Declared(..));
        let depth = names.len();
        let doing = format!("` {doing} the non-{what} type `");
        let empty = (new::Cx::empty(Lenv::NONE), &[][..], levels);
        let face = |it: new::Tm| {
        let faces = by.faces.map(face);
        let first = all.into_iter().find_map(|(name, ty, body)| {
        let head = |behind: u32| {
        let held = match ty {
        let index = self.m.index_that_differs();
        let is_it = |t: TmId, at: u32| at == depth && ours.get(&t) == Some(&text);
        let it = self.r.part_for(&self.names, self.levels, v);
        let its = super::taken(self.g, self.m, &[t])[0];
        let later = |it: &(TmId, u32)| ours.get(&it.0) == Some(&by.faces[0]);
        let lead = Part::Words(lead);
        let mut heads = match ours.get(&within).map(|&it| self.m.node(it)) {
        let mut inner = t;
        let mut to = Saying {
        let mut way = self.m.refused_within.clone();
        let names = self.names[..self.depth].to_vec();
        let ours = Map::from_iter(all.iter().copied().zip(super::taken(self.g, self.m, &all)));
        let ours = may_tell(kind) || declared && kind == K::InvalidSignature;
        let q = Q::new(names.len() as u32).until(self.steps() + TO_READ);
        let said = Vec::from_iter([lead].into_iter().chain(no.parts().iter().cloned()));
        let Some((part, name, no)) = first else {
        let t = self.quote_as_a_graph(q, v, Unfolding::Nothing.into());
        let ty = self.r.m.former(ty);
        let unlisted = by.pretype.or(way.is_empty().then_some((text, depth)));
        levels: &[Arc<str>],
        levels: &[Arc<str>],
        LevelTooLarge,
        match (kind, ts.get(t)) {
        match (ours || declared).then(|| self.takes(levels, asked))? {
        match level.map(|it| self.r.m.universe_at(it)) {
        mut after: usize,
        names: &[Name],
        no: No,
        None
        NotKan,
        ours: &Map<TmId, new::Tm>,
        part
        root: TmId,
        self
        self
        self
        self.about("` (at `", t, "`)")
        self.about("`", t, &doing).value(ty).words("`")
        self.depth = self.names.len();
        self.g.shown(t, names.to_vec(), levels.to_vec())
        self.names.extend(names);
        self.names.truncate(self.depth);
        self.said.push(it);
        self.said.push(Part::Words(it.into()));
        self.words(": `").value(a).words("` versus `").value(b);
        self.words(before).text(t).words(after)
        Some(Error::new(kind, "").worded(to.said, Some(at)))
        t: TmId,
        Tm::Box(_) => k < 2 || k >= 4 && k % 3 == 1,
        Tm::Coe(..) | Tm::FCoe(..) | Tm::TCoe(_) => k < 2,
        Tm::ExtApp(_) => k > 0,
        Tm::HCom(_) | Tm::Cap(_) => k < 2 || k >= 4 && k.is_multiple_of(2),
        Tm::Lam(x, _) => vec![x],
        Tm::Let(x, ..) => Vec::from_iter((k == 2).then_some(x)),
        Tm::Pi(x, ..) => Vec::from_iter((k == 1).then_some(x)),
        Tm::RecTy(fields) => Vec::from_iter((0..k).map(|j| ts.field(fields, j).0)),
        Tm::SubTy(..) => k == 1,
        Tm::Sys(_) => k.is_multiple_of(2),
        Tm::V(..) | Tm::VIn(_) | Tm::VProj(_) | Tm::LamP(..) => k == 0,
        ts.for_each_reachable(&[root], |t, _| all.push(t));
        ty: Option<Val>,
        TypeMismatch,
        UnknownField,
        way.splice(..0, unlisted);
        while let Some((t, at, above, goes_on)) = todo.pop() {
        while names.len() < by.compared.0 as usize {
        {
        }
        }
        }
        }
        }
        }
        }
        }
        });
        };
        };
        };
        };
        };
        };
        };
        };
    ) -> Option<Error> {
    ) -> Option<Error> {
    ) -> Option<Placed> {
    ) -> Result<(), Option<Error>> {
    /// `within` goes into, which takes a run of one form at once. With the names that are bound on the way.
    /// A text that stands where the refused one does.
    /// A value under variables of these names, for a refusal to show.
    /// If not: why, if that can be said.
    /// name, type and body
    /// None: a pretype.
    /// of the variables over the refused text, and then of those under which two values were compared
    /// The first part of `t` that stands under a binder, where texts are shown from now on.
    /// The part of `within` that the machine has as this text at this depth, `after` so many equal ones: of those that the rule for
    /// To be called when the rules have just said `no` of `root`, a term under variables of these `names`. `None`: the place is not found.
    /// What is to be said of what was `asked`, which the kernel has refused as `kind`. If the rules take it, one of the two is at fault.
    /// Whether the rules take `t`, which holds no metavariable, at `ty`, or else as a type or pretype, in a context whose variables and levels have these names.
    /// Whether the rules take it. If not: why, if that can be said.
    ];
    all.into_iter().find(|it| format!("{it:?}") == name)
    Declared(super::declared::Declared<'a>, antt_terms::store::Limits),
    Def(&'a str, TmId, Option<TmId>),
    depth: usize,
    fn about(&mut self, before: &str, t: TmId, after: &str) -> &mut Self {
    fn found_in(
    fn goes_under(&mut self, t: TmId) -> TmId {
    fn sort(&mut self, level: Option<new::Level>) -> &mut Self {
    fn takes(&mut self, levels: &[Arc<str>], asked: Asked<'_>) -> Result<(), Option<Error>> {
    fn text(&mut self, t: TmId) -> &mut Self {
    fn value(&mut self, v: Val) -> &mut Self {
    fn versus(&mut self, t: TmId, [a, b]: [Val; 2]) -> &mut Self {
    fn words(&mut self, it: impl Into<String>) -> &mut Self {
    fn wrong_head(&mut self, t: TmId, doing: &str, what: &str, ty: Val) -> &mut Self {
    Judge(Statement),
    let all = [
    let all = ts.children_under(t);
    let k = all.iter().position(|it| it.1 > 0)?;
    levels: &'x [Arc<str>],
    match form {
    match ts.get(t) {
    names: Vec<Name>,
    of_the_rules(&format!("{kind:?}")).is_some()
    pub(crate) fn denied(
    pub(crate) fn refusal_of(
    pub(crate) fn refused(
    pub(super) fn part_for(&mut self, names: &[Name], levels: &[Arc<str>], v: Val) -> Part {
    r: &'x mut Reader<'a, 'h>,
    said: Vec<Part>,
    Some((all[k].0, bound_over(ts, t, k)))
    use K::*;
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
#[derive(Clone, Copy)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Words for a no of the kernel's rules, which gives its kind alone: the rules are run on values, and tell the place and what they compared there.
/// A text with the names of the variables over it.
/// As the door calls it.
/// The first part of `t` that stands under a binder, with the names.
/// The kinds that the typing rules give. The others come of the form of a text, which the rules take for granted.
/// The names that `t` binds over its part `k`.
/// The steps in which a value that is shown is read.
/// What a door was asked of closed terms.
/// What is said, as it is put together.
/// Whether part `k` of the form is a dimension or a face, which no rule checks.
/// Whether the rules may be asked about what the kernel has refused so.
const TO_READ: u64 = 200_000;
fn bound_over(ts: &Terms, t: TmId, k: usize) -> Vec<Name> {
fn first_bound(ts: &Terms, t: TmId) -> Option<Placed> {
fn of_the_cube(form: Tm, k: usize) -> bool {
fn of_the_rules(name: &str) -> Option<K> {
impl Reader<'_, '_> {
impl Saying<'_, '_, '_> {
pub(crate) const A_JUDGMENT: &str = "a judgment";
pub(crate) enum Asked<'a> {
pub(crate) fn may_tell(kind: K) -> bool {
struct Saying<'x, 'a, 'h> {
type Placed = (TmId, Vec<Name>);
use antt_terms::error::Part;
use antt_terms::globals::Statement;
use antt_terms::syntax::{Name, Terms, Tm, TmId};
use antt_terms::{Error, ErrorKind as K};
use antt_values::limit::No;
use antt_values::{self as new, Lenv, Val, View};
use crate::hash::{Map, Set};
use std::sync::Arc;
use super::read::{Q, Reader, Unfolding};
}
}
}
}
}
}
}
}
}
