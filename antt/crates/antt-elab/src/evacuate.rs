


























































                                .collect();
                                .map(|t| (names[t.index() as usize % 2], t))
                            args.push(ts.args(&some(&mut below, n)));
                            fields.push(ts.fields(&fs));
                            let fs: Vec<_> = (some(&mut below, n).into_iter())
                            let ls: Vec<_> = (0..below(3)).map(|k| level(k as u32)).collect();
                            let n = below(3);
                            let n = below(4);
                            levels.push(ts.level_args(&ls));
                        "round {round}: {t:?} is there twice"
                        held.insert((root, ts.get(t))),
                        if below(2) == 0 {
                        if below(2) == 0 {
                        if below(2) == 0 {
                        Tm::Con(con, args[below(args.len())])
                        Tm::Def(DefId(0), levels[below(levels.len())])
                        Tm::Rec(fields[below(fields.len())])
                        }
                        }
                        }
                    $(This::$variant)|+ => {}
                    (0..n).map(|_| nodes[below(nodes.len())]).collect()
                    (t, n) = (u, n + 1);
                    );
                    .chain([(beyond, 999)])
                    .collect(),
                    .is_none_or(|r| named(r).eq(named(runs_of(other).1.expect("one form"))))
                    .map(|i| (all[i], i as u32))
                    0 => Tm::Var(Ix(below(5) as u32)),
                    1 => Tm::App(k[0], k[1]),
                    2 => Tm::Lam(names[below(2)], k[0]),
                    3 => Tm::Coe(k[0], k[1], k[2], k[3]),
                    4 | 5 => {
                    6 => {
                    _ => {
                    an_eliminator |= matches!(ts.get(t), Tm::Elim(..));
                    assert!(
                    bodies.insert(body);
                    boundary: Vec::new(),
                    break None;
                    break Some(olds[firsts[k as usize].0 as usize]);
                    dims: Vec::new(),
                    entries: room as u64,
                    fields: Vec::new(),
                    indices: Vec::new(),
                    kept[k / 64] |= 1 << (k % 64);
                    last
                    last = ts.add(Tm::PrfType(last));
                    let _: (&std::sync::Arc<str>, &bool, u64) = (name, instance, told_by.bits());
                    let antt_text::show::ImplicitName { name, instance } = name;
                    met.push((t, root));
                    name: "c".into(),
                    name: "S".into(),
                    sort: 0,
                    table,
                    table[slot] = firsts.len() as u32 + 1;
                    target_indices: Vec::new(),
                    todo.extend(ts.children(t).into_iter().map(|c| (c, root)));
                    ts.add(Tm::I1)
                    ts.each_child(t, &mut |c| todo.push(c));
                    }
                    }
                    }
                 elaborator (evacuate.rs), please report it"
                 used, or give the file's types a field-by-field `Handles` (evacuate.rs)"
                "a handle older than the task is left alone"
                "a node reached twice is copied once"
                "a term that is kept in the term arena names one that is not ({t:?}): a bug in antt's \
                "antt-text's show.rs",
                "by this line a type of {file} might hold a term handle: import the name where it is \
                "{vouched_for} was not looked at"
                $($crate::evacuate::Handles::each_handle($field, f);)+
                $($crate::evacuate::Handles::rekey($field, moved);)+
                $(self.$at.each_handle(f);)+
                $(self.$at.rekey(moved);)+
                && !item.starts_with("use crate::span::")
                && !item.starts_with("use serde_json::")
                && fields_run
                && form(other) == form(node)
                && run.is_none_or(|r| entries(r).eq(entries(runs_of(other).0.expect("one form"))))
                &mut self,
                (0, motives - 1)
                (0..200)
                ..ArenaCapacity::with_nodes(1 << 16)
                .any(|s| item.starts_with(s))
                .collect::<Vec<_>>()
                .find_map(|v| code.strip_prefix(v))
                .fold(code.to_string(), |c, ok| c.replace(ok, ""));
                .iter()
                .iter()
                .iter()
                .join(","),
                .map(|i| ts.name_str(ts.field(fs, i).0).to_string())
                .unwrap_or(code);
                [(a, 1), (junk, 2), (older, 3)].into_iter().collect(),
                _ if stays => break None,
                all.push(if i % 3 == 2 {
                assert_eq!(depth(*new), before[i], "node {i}");
                assert_eq!(held.1.get(new), Some(&(i as u32)), "the key of node {i}");
                bytes: 0,
                cons: vec![ConSig {
                doms,
                doms.each_handle(f);
                false => r,
                false => r,
                false => ts.level_args(&levels),
                fields: Vec::new(),
                if let Tm::Lam(_, body) = ts.get(argument) {
                if t.index() as usize >= start[0] && reached.insert(t) {
                in_a_type = false;
                in_a_type = true;
                include_str!("../../antt-text/src/show.rs"),
                indices,
                indices.each_handle(f);
                keep_only_audited(&g, since, &mut roots, false)
                kept_older, older,
                kept_ones().map(|i| all[i]).collect(),
                let $t { $($field),+ } = self;
                let $t { $($field),+ } = self;
                let _: Told = told;
                let k = some(&mut below, 4);
                let mut n = 0;
                let mut walk = Walk::over(ts, &names, &unrenamed);
                let names = ByNumber(&g);
                let some = |below: &mut dyn FnMut(usize) -> usize, n: usize| -> Vec<TmId> {
                let tm = match below(8) {
                level: Level::constant(0),
                level: Level::constant(0),
                level_names: Vec::new(),
                level_names: Vec::new(),
                limit: cap.nodes as u64,
                match self {
                moved: &dyn Fn(antt_terms::syntax::TmId) -> Option<antt_terms::syntax::TmId>,
                n
                name,
                name.each_handle(f);
                name.each_handle(f);
                name: "R".into(),
                news[kept_place(t)]
                nodes.push(ts.add(tm));
                None => all_new = false,
                None => {
                offense, None,
                panic!()
                params: Vec::new(),
                params: Vec::new(),
                Position::Explicit => {}
                Position::Implicit { name, told_by } => {
                resource: Resource::TermArena(ArenaFull::Table {
                return (Some(line), seen);
                return (Some(line), seen);
                roots.iter().copied().zip(0..roots.len()).rev().collect();
                roots.iter().map(|t| walk.term(*t)).collect()
                runs: 1 << 13,
                seen.contains(&vouched_for),
                seen.push(item);
                self.last.rotate_right(1);
                self.last[0] = Some((short, *one));
                Some(_) => slot = (slot + 1) & (table.len() - 1),
                Some(_) => {}
                Some(k) if kept[k / 64] >> (k % 64) & 1 == 0 => {
                Some(k) if same(firsts[k as usize]) => {
                sort,
                sort.each_handle(f);
                sorts: vec![SortSig {
                steps: 0,
                t
                true => fields.copy(r, (0..r.len()).map(field), |it| ts.fields(it)),
                true => first,
                true => levels.copy(r, (0..r.len()).map(level), |it| ts.level_args(it)),
                ts.arg_vec(r1),
                ts.args(it)
                ts.level(Level::constant(1)),
                ts.level(Level::constant(k.get())),
                ty.each_handle(f);
                unreachable!()
                use $t as This;
                vec![a, older],
                vec![top, a, older],
                while let Tm::PrfType(u) = ts.get(t) {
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
                };
                };
                }],
                }],
             in antt's elaborator (evacuate.rs), please report it"
            "a term changed while it was copied out of the term arena's scratch region ({old:?}): a bug \
            "antt_terms::ErrorKind",
            "antt_terms::level::Level",
            "antt_terms::store::ResourceLimitExceeded",
            "antt_text::show::Mounts",
            "antt_text::show::Node",
            "antt_text::show::Room",
            "antt_text::show::Term",
            "antt_tree::call::Datum",
            "crate::ast::ImplicitBinder",
            "crate::elab::error::",
            "crate::elab::forms::grind::told::Count",
            "crate::hash::Map",
            "crate::lines::Joint",
            "crate::matter::",
            "crate::matter::clauses::",
            "crate::matter::matches::",
            "crate::matter::parse::",
            "crate::matter::reason::",
            "crate::matter::scope::",
            "crate::message::",
            "crate::report::",
            "crate::span::",
            "enum Item {",
            "enum Node {",
            "enum NoteKind {",
            "enum Part {",
            "enum Signature {",
            "pub struct X {\n    t: antt_terms::syntax::TmId,\n}\n",
            "pub use crate::elab::*;\n",
            "pub(crate) enum X {\n    A(crate::elab::NfJob),\n}\n",
            "std::",
            "std::borrow::Cow",
            "std::sync::Arc",
            "std::sync::OnceLock",
            "struct ElabError {",
            "struct Goal {",
            "struct Home {",
            "struct Message {",
            "struct Note {",
            "struct Obligation {",
            "struct Parts(Vec<Part>);",
            "struct Ref {",
            "struct Span {",
            "struct Term {",
            "struct X {\n    m: crate::hash::Map<crate::elab::NfJob, u8>,\n}\n",
            "type X = antt_text::refusal::Refusal;\n",
            "use antt_terms::syntax::TmId;\n",
            "{said}"
            "{said}"
            (
            ("elab/error.rs", include_str!("elab/error.rs")),
            ("matter.rs", include_str!("matter.rs")),
            ("message.rs", include_str!("message.rs")),
            ("report.rs", include_str!("report.rs")),
            ("span.rs", include_str!("../../antt-bytes/src/span.rs")),
            (0..before + 2).fold(elim, |head, _| ts.add(Tm::App(head, lam())))
            (body(case), body(ts.children(head)[1]))
            (case_and_motive(both[0]), case_and_motive(both[1]));
            (seed % n as u64) as usize
            )
            ) {
            ),
            );
            );
            );
            );
            );
            );
            *node = tests::spoiled(*node);
            *t = copy_of(*t).expect("shown when the handles were collected");
            .add_data(&DataSig {
            .add_record(&antt_terms::record::RecordSig {
            .expect("a panic with words")
            .expect("R is admitted");
            .expect("S is admitted");
            .or_else(|| payload.downcast_ref::<&str>().map(|s| s.to_string()))
            .unwrap_or_else(|| panic!("{:?}", ts.get(t)))
            // (a name and a flag)
            // (every form of `Tm` but the literal, which needs a bound extension: a leaf, copied as it is)
            // (it leaves room for seven entries)
            // (its own types are looked at below; those of the files under it are held by the compiler: `matter::Datum`. What a tactic's crate declares, behind
            // (its terms are places in a task's bytes)
            // (numbers alone)
            // (the container alone: what stands in its brackets is looked at like any other name)
            // (three numbers)
            // (which limit, and three numbers)
            // 200 nodes: every third is junk, and each of the others names the one kept before it
            // `Box<dyn matter::OfATactic>`, is seen by neither: plug-ins are trusted)
            // a handle of a region dropped earlier
            // and a handle of what was dropped names nothing
            // final nodes, and final runs of each kind (one of them empty), made before the region
            // some of them, some twice
            // the map lost the dropped node's key and follows the others
            // three nodes are kept, where the final tables stood when the task began
            // what the roots reach of the new nodes is all that was written, and no two that one root is the first to reach are equal
            ])
            _ => new,
            _ => spines.get(&head).copied(),
            _ => String::new(),
            alike && left.next().is_none(),
            alike &= left.next().is_some_and(|&was| copy_of(was) == Some(c))
            args.met += if r.is_scratch() { r.len() } else { 0 };
            args.stand_in((r, r.is_scratch()), entries)
            assert!(
            assert!(a.index() < s1.index() && s1.index() < top.index());
            assert!(first_offense(bad).0.is_some(), "{bad}");
            assert!(held.0.windows(2).all(|w| w[0].index() < w[1].index()));
            assert!(read.is_err());
            assert_eq!(
            assert_eq!(
            assert_eq!(
            assert_eq!(before, after);
            assert_eq!(before, trees(&roots), "round {round}");
            assert_eq!(before.len(), 50);
            assert_eq!(held.1.len(), held.0.len(), "junk's keys are gone");
            assert_eq!(kept.is_ok(), one_run);
            assert_eq!(keys, vec![(a, 1), (older, 3)]);
            assert_eq!(s1, s2, "two equal nodes are one");
            assert_eq!(ts.final_lengths() == start, !one_run);
            assert_eq!(ts.final_lengths()[0], start[0] + reached.len());
            assert_eq!(ts.len(), start + 3);
            ConRef { data, con: 0 },
            continue;
            copies,
            drop(earlier);
            entries(r).for_each(|it| it.hash(&mut sum));
            entries,
            Err(e) => e.each_handle(f),
            Err(e) => e.rekey(moved),
            false => r,
            false => t,
            false => t,
            false => t,
            fields.met += if r.is_scratch() { r.len() } else { 0 };
            fields.stand_in((r, r.is_scratch()), (0..r.len()).map(field))
            FieldSig::Ext { name, ty } => {
            FieldSig::Rec {
            first,
            firsts.push((at as u32, node));
            fn each_handle(&mut self, _: &mut dyn FnMut(&mut TmId)) {
            fn each_handle(&mut self, _: &mut dyn FnMut(&mut TmId)) {}
            fn each_handle(&mut self, f: &mut dyn FnMut(&mut antt_terms::syntax::TmId)) {
            fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
            fn rekey(
            fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
            for (new, i) in held.0.iter().zip(kept_ones()) {
            for _ in 0..1 + below(150) {
            for i in 0..200 {
            g,
            How::ByArguments(told) => {
            How::ByResult => {}
            if ["struct ", "enum ", "type "]
            if code.starts_with('}') || (!code.starts_with(' ') && code.ends_with(';')) {
            if in_a_type && rest.contains("::") {
            if is_scratch(t) {
            if item.starts_with("use ")
            if let Some(short) = short {
            if self.1 { [a, b] } else { [b, a] }.into_iter().for_each(f);
            k.set(k.get() + 1);
            keep_only_audited(&g, since, &mut held, audit);
            keep_only_audited(&g, since, &mut held, audit);
            keep_only_audited(&g, since, &mut roots, audit);
            keep_only_audited(&g, since, &mut roots, round % 2 == 0);
            keys.sort_by_key(|&(_, n)| n);
            last: [None; 4],
            let (g, _, con, _) = session();
            let (g, sort, con, record) = session();
            let (head, case) = (ts.children(t)[0], ts.children(t)[1]);
            let (offense, types) = first_offense(text);
            let (start, since) = (ts.final_lengths(), ts.scratch());
            let [a, b] = &mut self.0;
            let [top, a, kept_older] = held.0[..] else {
            let a = ts.add(Tm::Var(Ix(0)));
            let after: Vec<String> = roots.iter().map(|&t| spell(ts, t)).collect();
            let before = g.data(sort.data).expect("declared").nparams();
            let before = trees(&roots);
            let before: Vec<String> = roots.iter().map(|&t| spell(ts, t)).collect();
            let before: Vec<usize> = all.iter().map(|&t| depth(t)).collect();
            let beyond = (0..100).map(|_| ts.add(Tm::I1)).last().unwrap();
            let body = |lam| ts.children(lam)[0];
            let code = line.split("//").next().unwrap_or("");
            let depth = |mut t: TmId| {
            let earlier = ts.scratch();
            let elim = ts.add(Tm::Elim(sort, ts.level_args(&[])));
            let entries = (0..r.len()).map(|i| entry(ts.arg(r, i)));
            let entries = (0..r.len()).map(|i| ts.level_arg_id(r, i));
            let field = |i| (ts.field(r, i).0, entry(ts.field(r, i).1));
            let field = |i| (ts.field(r, i).0, entry(ts.field(r, i).1));
            let first = ts.level_args(&levels);
            let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
            let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
            let g = Globals::with_limits(limits);
            let item = ["pub(crate) ", "pub(super) ", "pub "]
            let junk = ts.add(Tm::I1);
            let kept = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| {
            let kept_ones = || (0..200).filter(|i| i % 3 != 2);
            let lam = || ts.add(Tm::Lam(x, ts.add(Tm::Var(Ix(7)))));
            let level = |i| ts.level_arg_id(r, i);
            let level = |k: u32| ts.level(Level::constant(k));
            let levels = [1, 2].map(|n| ts.level(Level::constant(n)));
            let limits = Limits::on(antt_terms::StackBudget::UNLIMITED).with_arena(room);
            let mut all: Vec<TmId> = Vec::new();
            let mut args = vec![ts.args(&nodes[..3]), ts.args(&[])];
            let mut fields = vec![ts.fields(&[(names[0], nodes[1])]), ts.fields(&[])];
            let mut held = crate::hash::Set::<(usize, Tm)>::default();
            let mut held = Keyed(
            let mut held = Keyed(
            let mut keys: Vec<(TmId, u32)> = held.1.into_sorted().collect();
            let mut last = older;
            let mut levels = vec![ts.level_args(&[level(3), level(4)]), ts.level_args(&[])];
            let mut nodes: Vec<TmId> = (0..4).map(|k| ts.add(Tm::Var(Ix(100 + k)))).collect();
            let mut reached = crate::hash::Set::<TmId>::default();
            let mut roots = every_form(ts, sort, con, record);
            let mut roots = Vec::from_iter((0..4).map(|k| ts.add(Tm::Def(DefId(k), run(k)))));
            let mut roots: Vec<TmId> = (0..below(6)).map(|_| nodes[below(nodes.len())]).collect();
            let mut todo: Vec<(TmId, usize)> =
            let names = [ts.name("x"), ts.name("y")];
            let older = ts.add(Tm::I0);
            let older = ts.add(Tm::I0);
            let older = ts.level_args(&vec![levels[0]; room.runs - ts.final_lengths()[2] - 7]);
            let read = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| ts.get(junk)));
            let rest = MAY_BE_NAMED
            let room = ArenaCapacity {
            let run = ts.args(&[a, older]);
            let run = |k| match one_run || k == 0 {
            let s1 = ts.add(Tm::Sys(run));
            let s2 = ts.add(Tm::Sys(run));
            let since = ts.scratch();
            let since = ts.scratch();
            let since = ts.scratch();
            let since = ts.scratch();
            let start = ts.final_lengths();
            let start = ts.len();
            let Tm::App(s1, s2) = ts.get(top) else {
            let Tm::Sys(r1) = ts.get(s1) else { panic!() };
            let top = ts.add(Tm::App(s1, s2));
            let trees = |roots: &[TmId]| -> Vec<TreeDigest> {
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            let ts = g.terms();
            levels.stand_in((r, r.is_scratch()), entries)
            match is_scratch(t).then(|| row(t)) {
            match position {
            match r.is_scratch() {
            match r.is_scratch() {
            match table[slot].checked_sub(1) {
            met,
            named(r).for_each(|it| it.hash(&mut sum));
            news[at] = news[kept_place(news[at])];
            None | Some((0, 0)) => continue,
            Ok(x) => x.each_handle(f),
            Ok(x) => x.rekey(moved),
            olds.push(t);
            panic!(
            reached_from[its as usize] == root
            record,
            return *one;
            return it.1;
            return Some(t);
            return Some(t);
            roots.push(ts.add(Tm::Def(DefId(4), older)));
            said.starts_with("a task's result gave a different list of the terms that it holds"),
            said.starts_with("a term changed while it was copied"),
            seed ^= seed << 13;
            seed ^= seed << 17;
            seed ^= seed >> 7;
            seen.extend(types);
            self.0.iter_mut().for_each(f);
            self.1 = !self.1;
            self.1 = std::mem::take(&mut self.1).rekeyed(moved);
            Some((0, motives)) => {
            Some((before, motives)) => (before - 1, motives),
            SortRef { data, sort: 0 },
            stays[at] = true;
            std::mem::discriminant(&ts.get(old)) == std::mem::discriminant(&ts.get(new));
            std::panic::catch_unwind(std::panic::AssertUnwindSafe(f)).expect_err("a panic");
            std::panic::panic_any(ResourceLimitExceeded {
            Tm::App(f, x) if SPOILS.get() => Tm::App(x, f),
            Tm::App(v(), v()),
            Tm::Bind(x, v()),
            Tm::Box(run(7)),
            Tm::Cap(run(6)),
            Tm::CLam(x, v()),
            Tm::Coe(v(), v(), v(), v()),
            Tm::CofAnd(v(), v()),
            Tm::CofBot,
            Tm::CofEq(v(), v()),
            Tm::CofOr(v(), v()),
            Tm::CofTop,
            Tm::CofType,
            Tm::Con(c, _) => format!("{c:?}"),
            Tm::Con(con, run(3)),
            Tm::DataTy(s, ls) | Tm::Elim(s, ls) => format!("{s:?}{:?}", levels_of(ts, ls)),
            Tm::DataTy(sort, ls()),
            Tm::Def(d, ls) => format!("{d:?}{:?}", levels_of(ts, ls)),
            Tm::Def(DefId(0), ls()),
            Tm::Elim(sort, _) => (globals.data(sort.data)).map(|d| (d.nparams(), d.nsorts())),
            Tm::Elim(sort, ls()),
            Tm::Ext(y, v()),
            Tm::ExtApp(run(2)),
            Tm::ExtBody(v(), v()),
            Tm::ExtLam(x, v()),
            Tm::FCoe(v(), v(), v(), v()),
            Tm::HCom(run(6)),
            Tm::I0,
            Tm::I1,
            Tm::ILam(y, v()),
            Tm::InS(v()),
            Tm::IType,
            Tm::Lam(y, v()),
            Tm::LamP(v(), v()),
            Tm::Let(x, ..)
            Tm::Let(x, v(), v(), v()),
            Tm::Meta(antt_terms::syntax::MetaId(5)),
            Tm::Meta(m) => format!("{m:?}"),
            Tm::OutS(v()),
            Tm::PathCon(c, ls) => format!("{c:?}{:?}", levels_of(ts, ls)),
            Tm::PathCon(con, ls()),
            Tm::Pi(x, v(), v()),
            Tm::Prf,
            Tm::PrfType(v()),
            Tm::Proj(v(), y),
            Tm::Rec(ts.fields(&[(y, v()), (x, v())])),
            Tm::RecordTy(r, ls) => format!("{r:?}{:?}", levels_of(ts, ls)),
            Tm::RecordTy(record, ls()),
            Tm::RecTy(fs) | Tm::Rec(fs) => (0..fs.len())
            Tm::RecTy(ts.fields(&[(x, v()), (y, v())])),
            Tm::Spec(run(2)),
            Tm::SubTy(v(), v(), v()),
            Tm::Sys(run(4)),
            Tm::TCoe(run(5)),
            Tm::The(v(), v()),
            Tm::Type(l) => format!("{:?}", ts.get_level(l)),
            Tm::Type(ts.level(Level::constant(4))),
            Tm::V(v(), v(), v(), v()),
            Tm::Var(i) => format!("{i:?}"),
            Tm::Var(Ix(7)),
            Tm::VIn(run(6)),
            Tm::VProj(run(5)),
            true => args.copy(r, (0..r.len()).map(|i| entry(ts.arg(r, i))), |it| {
            true => news[kept_place(t)],
            true => news[kept_place(t)],
            true => tm(news[kept_place(t)]),
            ts.add(Tm::App(junk, junk));
            ts.add(Tm::App(s1, junk));
            ts.add(Tm::I1);
            ts.add(Tm::Var(Ix(k.get())))
            ts.each_child(t, &mut |part| todo.push(part));
            ts.level_args(&[
            TypeHead::Record(_) | TypeHead::Definition(..) => {}
            TypeHead::Whole(ty, _) => f(ty),
            while let Some((t, root)) = todo.pop() {
            {
            {
            | Tm::Bind(x, _)
            | Tm::CLam(x, _) => ts.name_str(x).to_string(),
            | Tm::Ext(x, _)
            | Tm::ExtLam(x, _)
            | Tm::ILam(x, _)
            | Tm::Lam(x, _)
            | Tm::Pi(x, ..)
            | Tm::Proj(_, x)
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            } => {
            } else {
            })
            })
            }));
            }),
            });
            };
            };
            };
            };
            };
            };
         it: a bug in antt's elaborator (evacuate.rs), please report it"
         please report it"
         then {listed}): a bug in antt's elaborator (an `each_handle`), please report it",
        "a task's result gave a different list of the terms that it holds when it was asked a second time ({} terms, \
        "a term changed while it was copied out of the term arena's scratch region: a bug in antt, \
        "the copy out of the term arena's scratch region wrote more entries than were counted for \
        #[cfg(test)]
        (
        (0..4).all(|k| ts.final_lengths()[k] <= start[k] + need[k]),
        (0..ls.len()).map(|i| ts.level_arg(ls, i)).collect()
        (ArenaTable::Args, cap.runs),
        (ArenaTable::Fields, cap.runs),
        (ArenaTable::LevelArgs, cap.runs),
        (ArenaTable::Nodes, cap.nodes),
        (asked.find(|(((_, room), have), need)| have + need > *room)).map(|it| it.0.0)
        (bits & bit != 0).then(|| (before[k / 64] + (bits & (bit - 1)).count_ones()) as usize)
        (c.data.0.to_string().into(), c.con.to_string().into())
        (None, seen)
        (olds.get(place) == Some(&t)).then(|| news[place])
        (olds[at], reached_from[at]) = (t, root);
        (payload.downcast_ref::<String>().cloned())
        (root, form(node)).hash(&mut sum);
        )
        );
        );
        );
        *(self.copies.entry(r)).or_insert_with(|| write(&Vec::from_iter(entries)))
        *node = with_its_parts(*node, &copy, (a, fs, ls));
        // (`copy` takes a stand-in; a run's entry is an old node, so `entry` goes to its stand-in first)
        // (a run's entry is an old node, whose stand-in may have one of its own by now)
        // (no need to look below a node that is left out: its parts are older than `first` too, or were copied before it)
        // a fresh leaf, told from every other, after a node nothing names
        // and the look sees what it is for
        /// While set, [`spoiled`] swaps the two parts of every application that is copied.
        ] {
        ] {
        ] {
        ];
        ];
        alike && listed == roots.len(),
        alike &= roots.get(listed) == Some(t);
        antt_text::digest::RefNames::ext_name(self.0, x)
        assert!(
        assert!(
        assert!(
        assert!(motive1 != motive2 && motive1 != case1 && motive2 != case1);
        assert_eq!((held.0, ts.len()), (vec![older], len));
        assert_eq!(case1, case2);
        assert_eq!(held.1.get(&older), Some(&1));
        assert_eq!(parts[0], parts[1]);
        assert_eq!(ts.final_lengths(), start);
        assert_ne!(case1, case_and_motive(roots[1]).0);
        before.push(so_far);
        children.clear();
        const MAY_BE_NAMED: [&str; 26] = [
        d.0.to_string().into()
        drop(since);
        every_form(ts, sort, con, record);
        f(self);
        false => Set::new(),
        fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
        fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
        fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
        for (file, text) in [
        for audit in [false, true] {
        for audit in [false, true] {
        for audit in [false, true] {
        for bad in [
        for line in text.lines() {
        for one_run in [true, false] {
        for position in self.iter() {
        for round in 0..400 {
        for vouched_for in [
        format!("{head}[{names}]({})", kids.join(" "))
        format!("{}.{}", s.data.0, s.sort).into()
        forms.into_iter().map(|tm| ts.add(tm)).collect()
        if !is_scratch(t) {
        if !is_scratch(t) {
        if alike {
        if is_scratch(news[at]) {
        if let Some((table, room)) = full(need) {
        if let Some(at) = ts.written_index(t).and_then(place_of_row) {
        if let Some(it) = (self.last.iter().flatten()).find(|it| Some(it.0) == short) {
        if let Some(one) = self.first.get(run) {
        if let Some(r) = run {
        if one.is_none() {
        if t.index() >= first && !news.contains_key(&t) && met.insert(t) {
        impl $crate::evacuate::Handles for $t {
        impl Handles for $t {
        impl Handles for $t {
        impl<$($part: Handles),+> Handles for ($($part,)+) {
        keep_only_audited(&g, since, &mut held, false);
        keep_only_audited(&g, since, &mut roots, true);
        keep_only_audited(&g, since, &mut roots, true);
        let ((case1, motive1), (case2, motive2)) =
        let (bits, bit) = (kept[k / 64], 1u64 << (k % 64));
        let (f, x) = (ts.add(Tm::Var(Ix(0))), ts.add(Tm::Var(Ix(1))));
        let (first, met, copies, entries) = Default::default();
        let (first, second) = (run(), run());
        let (g, sort, ..) = session();
        let (g, sort, con, record) = session();
        let (mut in_a_type, mut seen) = (false, Vec::new());
        let (run, fields_run) = runs_of(node);
        let a = |r: Args| match r.is_scratch() {
        let a = |r: Args| once(&mut args, r, r.is_scratch(), r.len());
        let a = |r: Args| {
        let applied = || {
        let at = place_of_row(row(t)).expect("it was reached");
        let both = ts.children(roots[0]);
        let case_and_motive = |t: TmId| {
        let copy = |t: TmId| {
        let data = g
        let entries = |r: Args| (0..r.len()).map(move |i| tm(ts.arg(r, i)));
        let entry = |t: TmId| copy(copy(t));
        let entry = |t: TmId| match is_scratch(t) {
        let field = |i| (ts.field(r, i).0, tm(ts.field(r, i).1));
        let forms: Vec<Tm> = vec![
        let fs = |r: Fields| once(&mut fields, r, r.is_scratch(), r.len());
        let fs = |r: Fields| {
        let fs = |r: Fields| {
        let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
        let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
        let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
        let g = Globals::on(antt_terms::StackBudget::UNLIMITED);
        let head = format!("{tm:?}");
        let head = head.split('(').next().unwrap().to_string();
        let k = std::cell::Cell::new(0u32);
        let kids: Vec<String> = ts.children(t).into_iter().map(|c| spell(ts, c)).collect();
        let left = match left {
        let left = match ts.get(head) {
        let len = ts.len();
        let ls = |r: LevelArgs| once(&mut levels, r, r.is_scratch(), r.len());
        let ls = |r: LevelArgs| {
        let ls = |r: LevelArgs| {
        let ls = || {
        let mut alike =
        let mut asked = tables.into_iter().zip(ts.final_lengths()).zip(need);
        let mut below = move |n: usize| {
        let mut g = crate::session::kernel::judged(Globals::on(antt_terms::StackBudget::UNLIMITED));
        let mut held = Fickle([ts.add(Tm::I0), ts.add(Tm::I1)], false);
        let mut held = Keyed(vec![older], [(older, 1)].into_iter().collect());
        let mut left = children.iter();
        let mut roots = vec![ts.add(Tm::App(f, x))];
        let mut roots = vec![ts.add(Tm::App(over(first), over(second)))];
        let mut roots = vec![ts.add(Tm::The(applied(), applied())), applied()];
        let mut seed = 0x9E37_79B9_7F4A_7C15u64;
        let mut seen = Vec::new();
        let mut slot = (sum.finish() >> 32) as usize & (table.len() - 1);
        let mut sum = antt_terms::store::FixedHasher::default();
        let named = |r: Fields| (0..r.len()).map(move |i| (ts.field(r, i).0, tm(ts.field(r, i).1)));
        let names = match tm {
        let node = with_its_parts(ts.get(old), &tm, (|r| r, |r| r, ls));
        let older = ts.add(Tm::I0);
        let one = loop {
        let over = |run| ts.add(Tm::Def(DefId(0), run));
        let parts = ts.children(roots[0]);
        let payload =
        let place = place_of_row(row(t))?;
        let record = g
        let run = &self.entries[..];
        let run = |n: usize| ts.args(&(0..n).map(|_| v()).collect::<Vec<_>>());
        let run = || ts.level_args(&[ts.level(Level::constant(3))]);
        let said = panic_of(|| keep_only_audited(&g, since, &mut held, false));
        let said = panic_of(|| keep_only_audited(&g, since, &mut roots, false));
        let same = |(its, other): (u32, Tm)| {
        let short = (run.len() < 2).then(|| run.first().copied());
        let since = ts.scratch();
        let since = ts.scratch();
        let since = ts.scratch();
        let since = ts.scratch();
        let since = ts.scratch();
        let since = ts.scratch();
        let start = ts.final_lengths();
        let stays = stays[at];
        let tm = ts.get(t);
        let tm = |t: TmId| match is_scratch(t) {
        let tm = |t: TmId| match is_scratch(t) {
        let Tm::App(head, argument) = ts.get(old) else {
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let ts = g.terms();
        let v = || {
        let x = ts.name("x");
        let x = ts.name("x");
        let y = ts.name("y");
        listed += 1;
        match *self {
        match new {
        match self {
        match self {
        match self {
        match self {
        met.1 += if scratch && met.0.insert(r) { len } else { 0 };
        need = room_for_copies(ts, &olds);
        news.insert(old, copy_of(ts, old, news));
        news.push(one.unwrap_or(old));
        news[*at as usize] = ts.add(*node);
        place_of_row(row(t)).unwrap_or_else(|| {
        r
        r
        r.0.to_string().into()
        refuse_if_full(need);
        roots.len()
        Runs {
        self.entries.clear();
        self.entries.extend(entries);
        self.first.insert(run.to_vec(), r);
        self.iter_mut().for_each(|x| x.each_handle(f));
        self.iter_mut().for_each(|x| x.each_handle(f));
        self.iter_mut().for_each(|x| x.rekey(moved));
        self.iter_mut().for_each(|x| x.rekey(moved));
        self.met += if scratch { run.len() } else { 0 };
        so_far + bits.count_ones()
        Some(news[place_of_row(ts.written_index(t)?)?])
        spines.insert(old, left);
        SPOILS.set(false);
        SPOILS.set(true);
        static SPOILS: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
        to_write.push((at, with_its_parts(node, &tm, (a, fs, |r| r))));
        todo.push(handle);
        trees_before.is_none_or(|before| before == root_trees(globals, held)),
        true => bodies_of_motives(globals, &olds),
        ts.each_child(new, &mut |c| {
        ts.each_child(old, &mut |c| children.push(c));
        ts.fields(&(0..r.len()).map(field).collect::<Vec<_>>())
        ts.written_index(t)
        use antt_terms::data::FieldSig;
        use antt_terms::data::{ConSig, DataSig, SortSig};
        use antt_terms::{store::Limits, syntax::ArenaCapacity};
        use antt_text::copy::Position;
        use antt_text::copy::TypeHead;
        use crate::elab::determined::{How, Told};
        vec![0; met.len()],
        Vec::from_iter(met.iter().map(|it| it.0)),
        while let Some(t) = todo.pop() {
        with_its_parts(ts.get(old), &|t| t, (a, fs, ls));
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
        } else if let Some(r) = fields_run {
        })
        });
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
        };
        };
        };
    #[expect(clippy::disallowed_methods, reason = "a test of its own session")]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    ($($part:ident . $at:tt),+) => {
    ($($t:ty),+ $(,)?) => {$(
    ($t:path { $($field:ident),+ $(,)? }) => {
    ($t:path { $($variant:ident),+ $(,)? }) => {
    (),
    (args, fields)
    (args.met, fields.met) = counted;
    (roots.iter().map(|t| news.get(t).copied().unwrap_or(*t))).collect()
    )+};
    );
    );
    );
    );
    // (`met` has each node with the number of the first handle that reaches it)
    // (`Terms::each_child`): it has the original's form, and its children are the original's, a scratch
    // (a motive needs an eliminator, which is among these nodes unless an older node is reached)
    // (and the handles rewritten are those that were collected, in their order)
    // (counted above for every old node; the loop below must not count again)
    // (open addressing: 0 for a free slot, or 1 + a place in `firsts`)
    // (the room was asked for by these counts, before anything was written)
    // (this counts a run for each node that names it; if that does not fit, each run is counted once, and that count decides)
    // a scratch term's place among those written (a handle of a region that is gone has none, and the
    // an eliminator applied: how many arguments come before its motives still, and how many motives are still to come
    // arena's own words say so)
    // child replaced by the copy that stands at that child's own place in `olds`. So, oldest first, each
    // copy is its original's tree but for what is no handle. That is not compared: an arm above moves a
    // declaration too large for the arena does not fill it for those that follow
    // Each copy is held to its original, in every build, by a reading other than the one that made it
    // First the equal nodes that one handle reached first are made one. `firsts` has the first of each kind with its place. Its children and levels are stand-ins; its run of terms or fields is still the old one.
    // name or a reference as it found it, having no other of that type in hand, and `fs` and `ls` copy a
    // no room for them all: the arena's own refusal, raised before anything is written, so that one
    // oldest first, which is children first: a node's place is how many older ones are reached
    // run's field names and levels entry by entry, in order.
    // the nodes that are their own stand-ins, in order, with their places
    // What to write is settled before the turn, since other threads wait during it. Until then `news` holds each old node's stand-in ([`Runs`]).
    // which of them are reached, a bit for each that was written
    /// (A final run is not written again. It counts by what it holds: which items share a run turns on how they came into the session.)
    /// a buffer
    /// A run that several nodes name takes its room once. Equal runs take it each, and a refusal for room leaves nothing behind.
    /// A session with a data type of one constructor and a record (content hashes ask for the names
    /// A value that lists its two handles the other way round every second time that it is asked.
    /// Calls `f` on every handle whose term must survive.
    /// handle unseen, if any; and the type definitions looked at. A definition may name plain data,
    /// how many entries the scratch runs have, a run counted for each node that names it
    /// imported for the whole file could stand in a definition without its path, few may be.
    /// is well typed; nothing here is checked.)
    /// not change. (Content hashes leave binder names out.)
    /// of what a term refers to).
    /// One node of every form, each over its own fresh leaves, with junk written between them. (None
    /// Rewrites what is only KEYED on handles and keeps nothing alive. `moved` answers `None` for a
    /// Roots, and a map keyed on handles.
    /// term that did not survive.
    /// The copy is held to its original without the audit too, as in a build without debug assertions.
    /// The copy of `r`, a scratch run that stands for itself, given the copies of its entries.
    /// The first line of `text`, a source file, by which one of its types could come to hold a term
    /// the first run met with each content, by the stand-ins of its entries
    /// the last answers for runs of no entry or one
    /// The node that `copy_out` is about to write, or, for the test below, a wrong one in its place.
    /// the scratch runs of `first`, each with its final copy
    /// The term as a tree of text with every run written out, names and levels by value: what must
    /// Two eliminators with equal motives keep a node each for the motive's body. All else that is equal in them is one node, under one handle.
    /// types of the six files below, those of the files under `matter/`, and three types without a handle, two of the kernel's and the breaker of lines'; and since a name
    /// What `f` panics with.
    /// What stands for `r`, given what stands for its entries: the first run met that holds the same.
    /// Which items share a run turns on how they came into the session. So two nodes over equal runs that are older than the task are one node.
    [olds.len(), fields.1, levels.1, args.1]
    ];
    about,
    against,
    ambient
    ambient
    anonymous
    Answer,
    antt_terms::level::Level,
    antt_terms::syntax::DefId,
    antt_terms::syntax::MetaId,
    antt_terms::syntax::RecordId,
    ArenaFull, ArenaTable, Args, Fields, LevelArgs, ScratchRegion, Terms, Tm, TmId, with_its_parts,
    as_data,
    as_recorded
    asked
    assert!(
    assert!(
    assert!(
    assumed,
    assumed,
    assumed,
    assumed,
    at,
    at,
    at_a_limit,
    audit: bool,
    beside,
    binder,
    binders,
    blank,
    blocks,
    bodies
    body
    bool,
    bound,
    bound_as,
    boundary
    Box<crate::elab::error::Related>,
    branch,
    by_lines,
    Caller
    Checked,
    clippy::disallowed_methods,
    Cof,
    Computed,
    cons
    copies: Map<R, R>,
    copies_of(ts, &to_copy_in(ts, first, roots, news), roots, news)
    copy,
    copy_out(globals, &scratch, held);
    crate::ast::GlobalId,
    crate::elab::About,
    crate::elab::error::ElabError,
    crate::elab::ModulePrefix,
    crate::elab::NamedHead,
    crate::elab::NameIn,
    crate::elab::Place,
    crate::matter::Compared,
    crate::matter::SideIs,
    crate::report::Goal,
    crate::report::Note,
    crate::report::Obligation,
    crate::report::Signature,
    crate::span::Span,
    cut,
    defined,
    depth
    depth,
    differ,
    Dim,
    dims,
    Display,
    drop(scratch);
    drop(table);
    drop(turn);
    entries,
    entries: Vec<T>,
    faces,
    faces,
    faces_against,
    faces_bear,
    Field
    fields
    fields,
    fields,
    first: Map<Vec<T>, R>,
    first: u32,
    first: u32,
    fixity
    fn a_copy_with_two_parts_exchanged_is_caught_without_the_audit() {
    fn a_long_stretch_keeps_its_order_and_its_keys() {
    fn a_task_that_stopped_keeps_nothing() {
    fn a_task_that_wrote_nothing_changes_nothing() {
    fn a_value_that_lists_other_handles_the_second_time_is_caught() {
    fn an_older_run_counts_by_what_it_holds() {
    fn con_key(&self, c: antt_terms::syntax::ConRef) -> (std::sync::Arc<str>, std::sync::Arc<str>) {
    fn copy(&mut self, r: R, entries: impl Iterator<Item = T>, write: impl Fn(&[T]) -> R) -> R {
    fn def_name(&self, d: antt_terms::syntax::DefId) -> std::sync::Arc<str> {
    fn each_handle(&mut self, _: &mut dyn FnMut(&mut TmId)) {
    fn each_handle(&mut self, _: &mut dyn FnMut(&mut TmId)) {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId)) {
    fn each_handle(&mut self, f: &mut dyn FnMut(&mut TmId));
    fn every_form(ts: &Terms, sort: SortRef, con: ConRef, record: RecordId) -> Vec<TmId> {
    fn every_form_comes_back_as_it_was() {
    fn ext_name(&self, x: antt_terms::native::ExtIx) -> &'static str {
    fn first_offense(text: &str) -> (Option<&str>, Vec<&str>) {
    fn levels_of(ts: &Terms, ls: LevelArgs) -> Vec<Level> {
    fn new() -> Self {
    fn once<R: Copy + Eq + Hash>(met: &mut (Set<R>, usize), r: R, scratch: bool, len: usize) -> R {
    fn panic_of(f: impl FnOnce()) -> String {
    fn random_graphs_come_back_as_the_same_trees_with_each_node_once() {
    fn record_name(&self, r: antt_terms::syntax::RecordId) -> std::sync::Arc<str> {
    fn rekey(&mut self, _moved: &dyn Fn(TmId) -> Option<TmId>) {}
    fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
    fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
    fn rekey(&mut self, moved: &dyn Fn(TmId) -> Option<TmId>) {
    fn session() -> (Globals, SortRef, ConRef, RecordId) {
    fn sort_name(&self, s: antt_terms::syntax::SortRef) -> std::sync::Arc<str> {
    fn spell(ts: &Terms, t: TmId) -> String {
    fn stand_in(&mut self, (r, scratch): (R, bool), entries: impl Iterator<Item = T>) -> R {
    fn the_body_of_a_motive_keeps_a_node_of_its_own() {
    fn the_room_for_a_run_is_asked_once_however_many_nodes_name_it() {
    fn the_types_said_to_hold_no_handle_name_only_each_other_and_plain_data() {
    fn what_no_handle_reaches_is_dropped_and_equal_nodes_are_one() {
    for &old in olds {
    for &old in olds {
    for &old in olds {
    for &t in apart.sorted() {
    for (&handle, root) in roots.iter().zip(0..) {
    for (&old, &new) in olds.iter().zip(&news) {
    for (at, (&old, &root)) in olds.iter().zip(&reached_from).enumerate() {
    for (at, node) in &mut to_write {
    for (at, node) in firsts {
    for (t, root) in met {
    for at in 0..news.len() {
    found_again,
    globals: &Globals,
    goal,
    goal,
    goal,
    goal,
    head,
    HeadAtItsUse,
    held.each_handle(&mut |t| roots.push(*t));
    held.each_handle(&mut |t| trees.push(walk.term(*t)));
    held.each_handle(&mut |t| {
    held.rekey(&moved);
    held: &mut dyn Handles,
    held_a_form,
    helpers,
    if full(need).is_some() {
    if_mentioned,
    impl Handles for Fickle {
    impl Handles for Keyed {
    Implicit,
    in_a_signature,
    instances,
    is,
    is_around_the_part,
    item,
    keep_only_audited(globals, scratch, held, AUDITED);
    kept.iter().fold(0, |so_far, bits| {
    kind,
    kinds,
    kinds,
    kinds,
    Label,
    labels,
    last: [Option<(Option<T>, R)>; 4],
    let (mut all_new, mut an_eliminator, mut todo) = (true, false, Vec::new());
    let (mut args, mut fields) = (None, None);
    let (mut args, mut fields, mut levels) = (Runs::new(), Runs::new(), Runs::new());
    let (mut args, mut fields, mut levels) = Default::default();
    let (mut listed, mut alike) = (0, true);
    let (mut met, mut roots): (Vec<(TmId, u32)>, Vec<TmId>) = (Vec::new(), Vec::new());
    let (mut olds, mut met, mut todo) = (Vec::new(), Set::new(), roots.to_vec());
    let (mut olds, mut reached_from) = (
    let a = |r: Args| ts.args(&ts.arg_vec(r).into_iter().map(tm).collect::<Vec<_>>());
    let a = |r| *args.insert(r);
    let apart = match an_eliminator || !all_new {
    let cap = ts.shared().capacity();
    let copy_of = |t: TmId| {
    let counted = (args.met, fields.met);
    let form = |node| with_its_parts(node, &|t| t, (|_| none.0, |_| none.1, |r| r));
    let fs = |r: Fields| {
    let full = |need: [usize; 4]| {
    let kept_place = |t: TmId| {
    let moved = |t: TmId| {
    let mut before = Vec::with_capacity(kept.len());
    let mut bodies = crate::hash::Set::default();
    let mut children = Vec::new();
    let mut firsts: Vec<(u32, Tm)> = Vec::new();
    let mut kept = vec![0u64; ts.nodes_written().div_ceil(64)];
    let mut need = [olds.len(), fields.met, levels.met, args.met];
    let mut news: Vec<TmId> = Vec::with_capacity(olds.len());
    let mut spines: Map<TmId, (usize, usize)> = Map::default();
    let mut stays = vec![false; olds.len()];
    let mut table = vec![0u32; (2 * olds.len()).next_power_of_two()];
    let mut to_write: Vec<(u32, Tm)> = Vec::with_capacity(firsts.len());
    let mut trees = Vec::new();
    let mut walk = Walk::over(globals.terms(), &names, &unrenamed);
    let names = ByNumber(globals);
    let none = (ts.args(&[]), ts.fields(&[]));
    let place_of_row = |k: usize| {
    let refuse_if_full = |need| {
    let row = |t: TmId| {
    let start = ts.final_lengths();
    let tables = [
    let tm = |t: TmId| news.get(&t).copied().unwrap_or(t);
    let trees_before = audit.then(|| root_trees(globals, held));
    let ts = globals.terms();
    let ts = globals.terms();
    let turn = ts.one_turn();
    lets,
    level,
    level,
    level,
    level_names,
    level_names,
    level_names,
    level_names,
    level_names,
    lines,
    lines,
    lines,
    met: usize,
    Name,
    name,
    name,
    name,
    name,
    named,
    named,
    names,
    names,
    names,
    names,
    names,
    names_a_held_form,
    news: &Map<TmId, TmId>,
    news: &mut Map<TmId, TmId>,
    news: &mut Map<TmId, TmId>,
    NoNormalForm
    NormalForm,
    NormalFormButForProofs,
    of,
    of_a_later_refusal,
    of_hovers
    olds
    olds.sort_unstable_by_key(|t| t.index());
    olds: &[TmId],
    only_long,
    open,
    open,
    opened,
    other_instances,
    over
    over,
    params,
    params,
    part_of_the_goal,
    parts
    paths,
    place
    place,
    place,
    plain,
    Prf
    Projection,
    pub(super) fn spoiled(new: Tm) -> Tm {
    quoted,
    reason = "how many parameters and sorts an eliminator's declaration has: the term that names it has read that"
    record,
    records,
    refuse_if_full([met.len(), 0, 0, 0]);
    reprint,
    roots: &[TmId],
    roots: &[TmId],
    roots: &[TmId],
    row,
    run
    scratch.seal();
    scratch: ScratchRegion<'_>,
    shown
    side,
    site,
    solution,
    sort,
    sorts,
    span,
    spec,
    spent,
    std::borrow::Cow<'static, str>,
    std::sync::Arc<str>,
    String,
    struct Fickle([TmId; 2], bool);
    struct Keyed(Vec<TmId>, Map<TmId, u32>);
    stuck_on,
    Synthesized,
    t.index() >= antt_terms::syntax::SCRATCH
    target_indices,
    telescope,
    telescopes,
    Term,
    term,
    term,
    terms,
    thread_local! {
    to_read
    told_beside,
    too_large,
    trees
    ts.add(with_its_parts(ts.get(old), &tm, (a, fs, |r| r)))
    ts: &Terms,
    ts: &Terms,
    ts: &Terms,
    ty,
    ty,
    ty,
    Type,
    types,
    u32,
    u64,
    under_a_face,
    Underscore,
    unnameable,
    unnamed
    unwritable,
    use antt_terms::level::Level;
    use antt_terms::syntax::{ConRef, DefId, Ix, LevelArgs, RecordId, SortRef, Terms, Tm};
    use crate::hash::Map;
    use super::*;
    usize,
    value,
    value,
    variables,
    what,
    while let Some(t) = todo.pop() {
    whole,
    wholes,
    wide,
    wide_values,
    with_its_parts(node, &|t| t, (a, |r| *fields.insert(r), |r| r));
    written,
    written,
    written_elsewhere,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    });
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
#[cfg(test)]
#[expect(
#[inline(always)]
) -> Vec<TmId> {
) -> Vec<TmId> {
) -> Vec<TmId> {
) {
);
)]
// arena; and types of five files whose type definitions a test below holds to naming no other.
// Copyright 2026 Anthropic PBC
// Each pair is a level and a name, so the list holds no term.
// Plain data; the kernel's level expressions and metavariable numbers, which are not places in the
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//! (as measured).
//! A task writes far more nodes than its result keeps
//! arena is refused in words, in every build. In another thread's arena it may name another term.
//! front door. Against mistakes every build holds each copy to its
//! No item can be admitted while a task runs:
//! original, form and children (the end of `copy_out`), and an AUDITED build ([`AUDITED`]: what `cargo test`
//! outlives the task is in the value it returned. [`keep_only`] seals the region, adds copies of what
//! region. Equal nodes of one term get one copy. A handle that some [`Handles`] forgot names nothing afterward, and every use of it in the same
//! runs) also compares every kept root as a tree before and after.
//! So a task builds in the arena's scratch region (`Terms::scratch`).
//! the task borrows the kernel's tables and a front door needs them exclusively. So every handle that
//! This uses the kernel's public interface only. What it keeps is what a telling shows, and goes to no
//! those handles reach to the session's final tables, and rewrites them; the rest goes with the
//! What a task leaves in the session's term arena, cut down to what its result reaches.
///
///
/// # Panics
/// (`crate::elab::shown_calls`), so it is not made one with its equals.
/// (Written out, so that a variant that is added, or one that comes to carry something else, does not compile until someone has
/// [`copied_in`], given [`to_copy_in`].
/// [`keep_only`]; with `audit`, the roots are compared as trees before and after.
/// `Handles` for a struct: every field is asked. The pattern names all of them, so a field added
/// `Handles` for an enum whose variants carry nothing: one that comes to carry something does not
/// `Handles` for types that hold none.
/// A copy of the node `old`, over the copies of its parts that `news` has.
/// A task calls it as the last thing it does.
/// A telescope holds no handle. Each field is named with its type, so that one which comes to hold a handle does not compile here.
/// A value that holds term handles. An implementation names every field of its type (no `..`), so
/// an earlier equal one, or itself.
/// compile here.
/// Copies of the nodes that `roots` reach among the final nodes from `first` on, added now. So a task builds on what an earlier one kept as on nodes of its own.
/// first, and rewrite `held`.
/// handle.
/// Keep, of what was written in `scratch`, what `held`'s handles reach, and rewrite `held`. Equal
/// later does not compile until it is listed, and then its own type answers for it.
/// looked at whether it holds a term. `Told` is a set of positions of the telescope: plain data, and it must stay so.)
/// No step is counted. `news`: the copies that have been made, by their nodes; those are not made again.
/// nodes that the same handle is the first to reach become one, but for [`bodies_of_motives`]. Those
/// not commit more of a table's reservation half-way, the copies made by then stay.)
/// Of the terms `olds`, children first: the body of each λ that an eliminator takes as a motive. A print tells a function's eliminators apart by that node
/// of two handles stay two. No table outlives the call, and a node older than the task counts by its
/// References hashed by number and not by name: a task's result may refer to what is not admitted
/// Seal `scratch`, add copies of what `held`'s handles reach in it to `ts`'s final tables, oldest
/// that a field added later has to be looked at here.
/// The most entries that copies of `olds` can take in the tables of nodes, fields, level arguments, arguments.
/// The nodes that [`copied_in`] copies, oldest first.
/// The run of terms or of fields that `node` holds, if it holds one.
/// The runs of one kind in [`copy_out`]. Those that hold the same become one. Until the copies are written, each old node or run has a STAND-IN:
/// The tree of every handle of `held`, in its order.
/// Whether `t` is a scratch handle.
/// Whether the pass checks its own work as it runs. The check gives no memory back and costs time.
/// With the arena's resource-limit payload if a table has no room for the copies, before any is
/// written, which the task's own catch turns into the task's refusal. (If the operating system will
/// yet, a data declaration's signature to its own sorts.
const AUDITED: bool = cfg!(debug_assertions);
each_field!(antt_terms::data::ConSig {
each_field!(antt_terms::data::DataSig {
each_field!(antt_terms::data::SortSig { name, indices });
each_field!(antt_terms::record::RecordSig {
each_field!(crate::ast::ImplicitBinder { name, instance });
each_field!(crate::elab::Bound {
each_field!(crate::elab::ByALine {
each_field!(crate::elab::ContextNames {
each_field!(crate::elab::FaceTerms { at, value });
each_field!(crate::elab::Filled {
each_field!(crate::elab::Info {
each_field!(crate::elab::LineAnew {
each_field!(crate::elab::LineTerms {
each_field!(crate::elab::NfJob {
each_field!(crate::elab::NfSide {
each_field!(crate::elab::NfSpec {
each_field!(crate::elab::read_again::Around {
each_field!(crate::elab::RecordTerms {
each_field!(crate::elab::Reprint {
each_field!(crate::elab::Run {
each_field!(crate::elab::shown_helpers::Helper {
each_field!(crate::elab::TermNoted { info, filled_in });
each_field!(crate::elab::WideValue { of, value, against });
each_field!(crate::scope::FieldOpened {
each_part!(A.0, B.1);
each_part!(A.0, B.1, C.2);
each_part!(A.0, B.1, C.2, D.3, E.4, F.5, G.6);
each_plain_variant!(crate::elab::Blank {
each_plain_variant!(crate::elab::InfoKind {
each_plain_variant!(crate::elab::LevelKind {
each_plain_variant!(crate::report::CutBy {
fn bodies_of_motives(globals: &Globals, olds: &[TmId]) -> crate::hash::Set<TmId> {
fn copy_of(ts: &Terms, old: TmId, news: &Map<TmId, TmId>) -> TmId {
fn copy_out(globals: &Globals, scratch: &ScratchRegion<'_>, held: &mut dyn Handles) {
fn is_scratch(t: TmId) -> bool {
fn keep_only_audited(
fn room_for_copies(ts: &Terms, olds: &[TmId]) -> [usize; 4] {
fn root_trees(globals: &Globals, held: &mut dyn Handles) -> Vec<TreeDigest> {
fn runs_of(node: Tm) -> (Option<Args>, Option<Fields>) {
hold_no_handle!(
hold_no_handle!(crate::ast::Fixity);
hold_no_handle!(crate::elab::Few<(u32, antt_text::copy::PartOf)>);
hold_no_handle!(crate::elab::Few<(u32, String, bool)>);
hold_no_handle!(crate::elab::Few<u32>);
hold_no_handle!(crate::elab::read_again::Ambient);
hold_no_handle!(crate::elab::ValueOf);
hold_no_handle!(std::sync::Arc<[antt_text::copy::Found]>);
impl antt_text::digest::RefNames for ByNumber<'_> {
impl Handles for antt_terms::data::FieldSig {
impl Handles for antt_text::copy::TypeHead {
impl Handles for crate::elab::determined::How {
impl Handles for std::sync::Arc<[antt_text::copy::Position]> {
impl Handles for TmId {
impl<T: Copy + Eq + Hash, R: Copy + Eq + Hash> Runs<T, R> {
impl<T: Handles, E: Handles> Handles for Result<T, E> {
impl<T: Handles> Handles for Option<T> {
impl<T: Handles> Handles for Vec<T> {
macro_rules! each_field {
macro_rules! each_part {
macro_rules! each_plain_variant {
macro_rules! hold_no_handle {
mod tests {
pub(crate) fn copied_in(
pub(crate) fn copies_of(
pub(crate) fn keep_only(globals: &Globals, scratch: ScratchRegion<'_>, held: &mut dyn Handles) {
pub(crate) fn to_copy_in(
pub(crate) trait Handles {
pub(crate) use each_field;
struct ByNumber<'g>(&'g Globals);
struct Runs<T, R> {
use antt_terms::Globals;
use antt_terms::store::{Resource, ResourceLimitExceeded};
use antt_terms::syntax::{
use crate::fillings::tree::{TreeDigest, Walk, unrenamed};
use crate::hash::{Map, Set};
use std::hash::{Hash, Hasher};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
});
});
});
});
});
});
});
});
});
});
});
});
});
});
});
});
});
});
});
});
});
});
};
