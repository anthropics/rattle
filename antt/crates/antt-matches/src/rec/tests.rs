





























































































































                                false => xs[1],
                                true => p.m.apply(h, xs[0]).unwrap_or_else(|_| panic!("a stop")),
                            .collect::<Vec<_>>()
                            .unwrap_or_else(|_| panic!("a stop"));
                            2 * id + 1,
                            false => xs[1],
                            let t = match spelled_by_h {
                            p.m.data_value(d, vec![xs[0], t], vec![])
                            panic!("another refusal")
                            true => p.m.apply(h, xs[0]).unwrap_or_else(|_| panic!("a stop")),
                            vec![call_of(other, id, vec![rv(0), rv(1), rv(2)])],
                            vec![v(0), v(1), c(ds, vec![v(2)])],
                            };
                        "y",
                        (all.iter().map(|place| (place.column, place.path.len())))
                        ),
                        1,
                        1,
                        Box::new(move |p, xs| {
                        clause(
                        clause(2 * id, vec![v(0), v(1), c(d0, vec![])], vec![]),
                        let args = [name(leaf, 0), name(leaf, 1), name(leaf, 2)];
                        let served = serve_in(m, leaf, &call, &args)?;
                        let t = match spelled_by_h {
                        let Why::CallDiffers { place, blank, .. } = failed.into_parts().0 else {
                        Ok(m.con_tm(suc, &[], vec![], vec![served]))
                        Ok(m.con_tm(zero, &[], vec![], vec![]))
                        Ok(tm)
                        p.m.apply(f_value, xs[0])
                        p.m.data_value(d, vec![xs[0]], vec![t])
                        panic!("another refusal")
                        panic!("the call is served")
                        seen.borrow_mut().push(None);
                        seen.borrow_mut().push(Some((place.column, blank)));
                        vec![rv(0), rv(1), rc(fs, vec![rv(2), rv(3)])],
                        }),
                        };
                        };
                    "an emitted term names a binder that nothing above it binds"
                    "i",
                    "t",
                    "t",
                    "v",
                    "v",
                    "v",
                    "y",
                    "y",
                    &[name(leaf, 0), name(leaf, 1), name(leaf, 2)],
                    &[name(leaf, 1), name(leaf, 3), typed(suc_k, nat)],
                    &[typed(suc_k, nat), name(leaf, 0), name(leaf, 2)],
                    &call,
                    &call,
                    &call,
                    (
                    ("g", Box::new(move |p, xs| to_top(p, xs[0]))),
                    ("n", Box::new(move |_, _| nat)),
                    ),
                    )],
                    0,
                    1,
                    1,
                    1,
                    1,
                    1,
                    2,
                    2,
                    3,
                    3,
                    4,
                    4,
                    5,
                    ],
                    all.iter().map(|place| place.column).collect()
                    Box::new(move |p, xs| p.m.data_value(fin, vec![], vec![xs[0]])),
                    Box::new(move |p, xs| p.m.data_value(list, vec![xs[0]], vec![])),
                    Box::new(move |p, xs| p.m.data_value(list, vec![xs[0]], vec![])),
                    Box::new(move |p, xs| p.m.data_value(list, vec![xs[1]], vec![])),
                    Box::new(move |p, xs| p.m.data_value(t_sort, vec![xs[0]], vec![])),
                    Box::new(move |p, xs| p.m.data_value(w, vec![f_value], vec![xs[0]])),
                    Box::new(move |p, xs| p.m.data_value(wq, vec![top, qf, xs[0], xs[1]], vec![])),
                    Box::new(move |p, xs| {
                    c(cons, vec![v(1), v(2), c(cons, vec![v(3), v(4), v(5)])]),
                    c(cons, vec![v(1), v(2), c(nil, vec![])]),
                    c(ff, vec![]),
                    c(ff, vec![]),
                    call(1, vec![rv(0), rc(suc, vec![rv(1)])]),
                    call(2, vec![rc(suc, vec![rv(0)]), rv(1)]),
                    crate::judge::type_head_or_none(m, xs.ty).map(|h| h.0)?
                    else {
                    Err(failed) => {
                    f.clauses[0].id,
                    f.clauses[1].id,
                    fin_at(m, n.value),
                    first + 1,
                    first + 1,
                    first + 1,
                    id,
                    leaf,
                    leaf,
                    leaf,
                    let (dom, cod) = (p.m.data_value(fin, vec![], vec![xs[0]]), p.m.pretype());
                    let args = [name(leaf, 0), name(leaf, 1), typed(flag, bool_ty)];
                    let args = [typed(nat, type0), name(leaf, 2)];
                    let at_a =
                    let Err(failed) = m.aside(|m| serve(m, &leaf.nodes, &call, &args, &[])).0?
                    let flag = m.con_value(flag, vec![]);
                    let index = p.suc_value(xs[0]);
                    let places = places.map(|all| {
                    let places = takes(&leaf.nodes, CallId(call));
                    let Why::CallDiffers { place, .. } = failed.into_parts().0 else {
                    m,
                    m,
                    m,
                    m.con_value(fz, vec![name(leaf, 2).value]),
                    m.con_value(suc, vec![a.value]),
                    m.con_value(suc, vec![b.value]),
                    name(leaf, 0),
                    name(leaf, 1),
                    name(leaf, 2),
                    Ok(m.con_tm(zero, &[], vec![], vec![]))
                    Ok(tm) => {
                    p.m.arrow(dom, cod)
                    p.m.data_value(d, vec![], vec![index])
                    p.m.data_value(list, vec![at_a], vec![])
                    p.m.unbound(tm).is_empty(),
                    panic!("xs's type is a data type")
                    Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
                    Rc::new(move |m, leaf| {
                    seen.borrow_mut().push(place.column);
                    seen.borrow_mut().push(places);
                    serve_in(m, leaf, &call, &args)
                    takes(&leaf.nodes, CallId(0)).map(columns),
                    takes_by_the_calls_choice(&leaf.nodes, CallId(0)).map(columns),
                    ty,
                    typed(suc_n, nat),
                    v(0),
                    v(0),
                    vec![
                    vec![c(suc, vec![c(suc, vec![v(0)])]), v(1)],
                    vec![c(suc, vec![v(0)])],
                    vec![c(suc, vec![v(0)])],
                    vec![c(suc, vec![v(0)])],
                    vec![call(0, vec![rv(0), CallArg::Blank, rv(3), rv(6)])],
                    vec![call(0, vec![rv(0), rv(1), rc(tt, vec![])])],
                    vec![call(1, vec![rv(0), rv(1), rc(ff, vec![])])],
                    vec![call_of(
                    vec![call_of(0, 1, vec![rv(0)])],
                    vec![call_of(0, 1, vec![rv(1), rv(0)])],
                    vec![call_of(0, 1, vec![rv(1), rv(3), rc(suc, vec![rv(0)])])],
                    vec![call_of(0, 2, vec![rv(0), rv(1), rv(2)])],
                    vec![call_of(1, 0, vec![rc(suc, vec![rv(3)]), rv(0), rv(2)])],
                    vec![call_of(1, 0, vec![rv(0), rv(1), rc(fz, vec![rv(2)])])],
                    vec![call_of(1, 0, vec![rv(0)])],
                    vec![call_of(1, 0, vec![rv(1), rc(suc, vec![rv(0)])])],
                    vec![call_of(of, first, vec![arg])],
                    vec![call_of(of, first, vec![CallArg::Other, rv(2)])],
                    vec![call_of(of, first, vec![rv(0), rv(1), rv(2), last])],
                    vec![CallArg::Other, rc(dd3, vec![CallArg::Other]), rv(1)],
                    vec![E; 3],
                    vec![two(0), v(1), c(tt, vec![])],
                    vec![v(0), c(lc, vec![v(1), v(2)]), v(3)],
                    vec![v(0), c(lc, vec![v(1), v(2)])],
                    vec![v(0), c(suc, vec![v(1)])],
                    vec![v(0), c(ts, vec![v(1)]), c(fs, vec![v(2), v(3)])],
                    vec![v(0), c(ts, vec![v(1)]), c(fz, vec![v(2)])],
                    vec![v(0), c(ts, vec![v(1)]), v(2)],
                    vec![v(0), two(1), c(ff, vec![])],
                    vec![v(0), v(1), c(lc, vec![v(2), v(3)])],
                    vec![v(0), v(1), c(qs, vec![v(2)]), v(3)],
                    vec![v(0), v(1), third(), c(cons, vec![v(4), v(5), v(6)])],
                    }
                    }
                    }),
                    }),
                    });
                    };
                    };
                "d",
                "e",
                "v",
                "y",
                "y",
                "y",
                "y",
                && passed.candidate.var == key(&st, 1)
                &mut p,
                (
                (
                (
                (
                (
                (
                (
                (
                ("a", Box::new(move |_, _| nat)),
                ("A", Box::new(move |_, _| type0)),
                ("A", Box::new(move |_, _| type0)),
                ("A", Box::new(move |_, _| type0)),
                ("b", Box::new(move |_, _| nat)),
                ("g", Box::new(move |p, xs| to_top(p, xs[0]))),
                ("k", Box::new(move |_, _| nat)),
                ("k", Box::new(move |_, _| nat)),
                ("k", Box::new(move |_, _| nat)),
                ("n", Box::new(move |_, _| nat)),
                ("n", Box::new(move |_, _| nat)),
                ("t", Box::new(move |_, _| bool_ty)),
                ("u", Box::new(move |_, _| top)),
                ("v", Box::new(move |p, xs| p.vec_ty(nat, xs[1]))),
                ("v", Box::new(move |p, xs| qf_at(p, xs[0]))),
                ("x", Box::new(move |_, _| f_value)),
                ("x", Box::new(move |_, _| nat)),
                ("y", Box::new(move |_, _| nat)),
                ("z", Box::new(move |_, _| nat)),
                (p.m.bodies).push((
                (p.m.bodies).push((
                )
                )
                )
                )
                ));
                ));
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                ),
                );
                );
                );
                )],
                .map(|h| h.0)
                .unwrap_or_else(|_| panic!("a stop"))
                .unwrap_or_else(|_| panic!("a stop"));
                .unwrap_or_else(|_| panic!("a stop"));
                .unwrap_or_else(|_| panic!("a stop"));
                .unwrap_or_else(|_| panic!("a stop"));
                // the blanks at their values: A from xs's type, n the field m
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                0,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                1,
                2,
                2,
                2,
                2,
                2,
                2,
                3,
                3,
                3,
                ]);
                ],
                ],
                ],
                ],
                ];
                after: 0,
                applied: 0,
                assert!(
                at(&mut p, f, &[suc_k, ts_t, later]),
                at(&mut p, g, &[suc_k, t, later]),
                b,
                barred,
                Box::new(move |p, xs| p.m.data_value(d, vec![xs[0]], vec![])),
                Box::new(move |p, xs| p.m.data_value(d, vec![xs[0]], vec![xs[0]])),
                Box::new(move |p, xs| p.m.data_value(fin, vec![], vec![xs[0]])),
                Box::new(move |p, xs| p.m.data_value(w, vec![f_value], vec![xs[0]])),
                Box::new(move |p, xs| {
                Box::new(move |p, xs| {
                Box::new(move |p, xs| {
                c(cons, vec![v(4), v(5), v(6)]),
                c(w1, vec![v(2), v(3)]),
                call(0, vec![rc(cons, vec![blank(), rv(3), rv(4)])]),
                call(1, vec![rc(cons, vec![blank(), blank(), blank()])]),
                call(2, vec![rc(cons, vec![rv(2), rv(3), rv(4)])]),
                call: CallId(0),
                called: false,
                calls: false,
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(
                clause(0, vec![c(zero, vec![])], vec![]),
                clause(0, vec![c(zero, vec![])], vec![]),
                clause(0, vec![v(0), c(ln, vec![]), v(1)], vec![]),
                clause(0, vec![v(0), c(t0, vec![]), v(1)], vec![]),
                clause(0, vec![v(0), c(zero, vec![])], vec![]),
                clause(0, vec![v(0), v(1), third(), c(nil, vec![])], vec![]),
                clause(0, vec![z(), v(0), c(tt, vec![])], vec![]),
                clause(1, vec![c(suc, vec![v(0)])], vec![]),
                clause(1, vec![one(), v(0), c(tt, vec![])], vec![]),
                clause(2, vec![c(zero, vec![]), v(0)], vec![]),
                clause(2, vec![c(zero, vec![])], vec![]),
                clause(2, vec![v(0), v(1), c(ln, vec![])], vec![]),
                clause(3, vec![c(suc, vec![c(zero, vec![])]), v(0)], vec![]),
                clause(3, vec![v(0), c(t0, vec![]), v(1)], vec![]),
                clause(3, vec![v(0), z(), c(ff, vec![])], vec![]),
                clause(4, vec![v(0), one(), c(ff, vec![])], vec![]),
                clause(first, vec![c(zero, vec![])], vec![]),
                clause(first, vec![v(0), c(ln, vec![])], vec![]),
                clause(first, vec![v(0), v(1), c(qz, vec![]), v(2)], vec![]),
                ClauseId(id),
                ClauseId(id),
                ClauseId(id),
                ClauseId(id),
                ClauseId(id),
                ClauseId(id),
                ClauseId(k),
                ClauseId(k),
                ClauseId(k),
                ClauseId(k),
                else {
                for call in [1, 2, 9] {
                let (a, b) = (name(leaf, 0), name(leaf, 1));
                let (a, n) = (name(leaf, 0), name(leaf, 1));
                let (i, ty) = (
                let (suc_a, suc_b) = (
                let args = [
                let args = [name(leaf, 0), name(leaf, 1), name(leaf, 2), name(leaf, 3)];
                let args = [name(leaf, 0), name(leaf, 4), name(leaf, 3), name(leaf, 6)];
                let args = [name(leaf, 3), name(leaf, 5), typed(no, bool_ty)];
                let args = [name(leaf, 3), name(leaf, 5), typed(no, bool_ty)];
                let args = [typed(ps[0].value, type0), name(leaf, 0), xs];
                let call = f.clauses[1].calls[0].clone();
                let columns = |all: Vec<&PatPlace<M>>| -> Vec<usize> {
                let crate::sem::TypeHead::Data { ps, .. } =
                let first = serve_in(m, leaf, &calls[0], &[a, typed(suc_b, nat)])?;
                let i = m.con_value(fs, vec![name(leaf, 2).value, name(leaf, 3).value]);
                let n = name(leaf, 0);
                let n = name(leaf, 0);
                let no = m.con_value(ff, vec![]);
                let no = m.con_value(ff, vec![]);
                let plus = m.quote(plus)?;
                let second = serve_in(m, leaf, &calls[1], &[typed(suc_a, nat), b])?;
                let served = m.aside(|m| serve(m, &leaf.nodes, &text, &args, &[])).0?;
                let served = serve_in(m, leaf, &call, &args)?;
                let served = serve_in(m, leaf, &call, &args)?;
                let served = serve_in(m, leaf, &call, &args)?;
                let suc_a = m.con_value(suc, vec![a.value]);
                let suc_k = m.con_value(suc, vec![name(leaf, 0).value]);
                let suc_k = m.con_value(suc, vec![name(leaf, 3).value]);
                let suc_n = m.con_value(suc, vec![name(leaf, 3).value]);
                let ty = fin_at(m, n.value);
                let xs = name(leaf, 2);
                let z = m.con_value(zero, vec![]);
                match served {
                member(
                member: FunctionId(1),
                n,
                name_at: Span(0),
                nat,
                of: 0,
                Ok(m.con_tm(suc, &[], vec![], vec![served]))
                Ok(m.con_tm(suc, &[], vec![], vec![served]))
                Ok(m.con_tm(suc, &[], vec![], vec![served]))
                Ok(Rc::new(Term::Body(leaf.clause)))
                Ok(Rc::new(Term::Body(leaf.clause)))
                Ok(Sem::app(m, plus, vec![first, second]))
                p.m.eval(tm).unwrap_or_else(|_| panic!("a stop"))
                Part::After,
                Part::InHand,
                Part::InHand,
                Part::InHand,
                Part::Reach,
                Part::Reach,
                passed_over: false,
                pat: v(9),
                positions: vec![Some(0)],
                Rc::new(move |m, _| Ok(m.con_tm(value, &[], vec![], vec![]))),
                Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
                Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
                Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
                Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
                Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
                Rc::new(move |m, leaf| m.quote(name(leaf, n).value)),
                Rc::new(move |m, leaf| serve_in(m, leaf, &call, &[name(leaf, 0)])),
                Rc::new(move |m, leaf| {
                Rc::new(move |m, leaf| {
                repeats: Vec::new(),
                seen.borrow_mut().extend([
                serve_in(
                serve_in(
                serve_in(
                serve_in(m, leaf, &call, &[n, name(leaf, 1), typed(i, ty)])
                serve_in(m, leaf, &call, &[n, name(leaf, 1), typed(i, ty)])
                serve_in(m, leaf, &call, &[n, typed(suc_a, nat)])
                serve_in(m, leaf, &call, &[typed(z, nat), name(leaf, 0)])
                serve_in(m, leaf, &call, &args)
                serve_in(m, leaf, &call, &args)
                Some(PatPlace::column(0)),
                Some(PatPlace::column(0)),
                Some(PatPlace::column(0)),
                Some(PatPlace::column(1)),
                Some(PatPlace::column(1)),
                Some(PatPlace::column(2)),
                steps: vec![down, down],
                ty: Some(nat),
                typed(ff, bool_ty),
                typed(outer, outer_ty),
                typed(suc_m, nat),
                typed(suc_m, nat),
                typed(suc_n, nat),
                typed(suc_suc_k, nat),
                v(0),
                v(1),
                v,
                value: suc_n,
                vec![
                vec![
                vec![
                vec![
                vec![],
                vec![],
                vec![],
                vec![],
                vec![],
                vec![c(cons, vec![v(0), v(1), v(2)])],
                vec![c(merid, vec![c(suc, vec![v(0)])]), v(1)],
                vec![c(merid, vec![v(0)]), c(w, vec![c(suc, vec![v(1)])])],
                vec![c(north, vec![]), c(suc, vec![v(0)]), v(1)],
                vec![c(north, vec![]), c(suc, vec![v(0)])],
                vec![c(north, vec![]), c(suc, vec![v(0)])],
                vec![c(north, vec![]), c(w, vec![c(suc, vec![v(0)])])],
                vec![c(north, vec![]), overloaded(vec![v(0), v(1)])],
                vec![c(south, vec![]), c(cons, vec![v(0), v(1), v(2)])],
                vec![c(south, vec![]), overloaded(vec![v(0), v(1)])],
                vec![c(suc, vec![c(suc, vec![v(0)])])],
                vec![c(suc, vec![v(0)]), c(dz, vec![])],
                vec![c(suc, vec![v(0)]), c(suc, vec![v(1)])],
                vec![c(suc, vec![v(0)]), c(suc, vec![v(1)])],
                vec![c(suc, vec![v(0)]), c(suc, vec![v(1)])],
                vec![c(suc, vec![v(0)]), c(suc, vec![v(1)])],
                vec![c(vcons, vec![v(0), inner])],
                vec![c(zero, vec![]), c(suc, vec![v(0)])],
                vec![c(zero, vec![]), c(suc, vec![v(0)])],
                vec![call(
                vec![call(0, vec![arg])],
                vec![call(0, vec![CallArg::Blank, CallArg::Blank, rv(2)])],
                vec![call(0, vec![CallArg::Local, rv(1)])],
                vec![call(0, vec![CallArg::Other, rv(1)])],
                vec![call(0, vec![rc(merid, vec![rv(0)]), rc(suc, vec![rv(1)])])],
                vec![call(0, vec![rc(north, vec![]), rc(w, vec![rv(0)])])],
                vec![call(0, vec![rc(north, vec![]), rv(0), rv(1)])],
                vec![call(0, vec![rc(north, vec![]), rv(0)])],
                vec![call(0, vec![rc(north, vec![]), rv(1)])],
                vec![call(0, vec![rc(suc, vec![rv(0)]), rv(1)])],
                vec![call(0, vec![rc(vcons, vec![rv(1), rv(2)])])],
                vec![call(0, vec![rc(zero, vec![]), rv(0)])],
                vec![call(0, vec![rc(zero, vec![]), rv(0)])],
                vec![call(0, vec![rv(0), CallArg::Blank, rv(4)])],
                vec![call(0, vec![rv(0), rv(0), rv(3)])],
                vec![call(0, vec![rv(0), rv(1)])],
                vec![call(0, vec![rv(3), rv(5), rc(ff, vec![])])],
                vec![call(1, vec![rc(merid, vec![rv(0)]), rc(w, vec![rv(1)])])],
                vec![call(1, vec![rc(north, vec![]), rv(0)])],
                vec![call(1, vec![rc(south, vec![]), rv(0)])],
                vec![call(1, vec![rc(south, vec![]), rv(2)])],
                vec![call(1, vec![rv(0), rc(dz, vec![])])],
                vec![rc(north, vec![]), rc(suc, vec![rv(0)]), rv(1)],
                vec![v(0), c(dd2, vec![blank()]), c(suc, vec![v(1)])],
                vec![v(0), c(dd2, vec![blank()]), c(zero, vec![])],
                vec![v(0), c(dd3, vec![blank()]), c(suc, vec![v(1)])],
                vec![v(0), c(dd3, vec![blank()]), c(zero, vec![])],
                vec![v(0), c(ds, vec![v(1)])],
                vec![v(0), second(), c(suc, vec![c(suc, vec![v(3)])])],
                vec![v(0), second(), c(suc, vec![c(zero, vec![])])],
                vec![v(0), v(1), c(d1, vec![v(2), v(3), v(4)])],
                x,
                x1,
                x2,
                }
                }
                }),
                }),
                }),
                }),
                }),
                };
                };
            "v",
            &mut p,
            &mut p,
            &mut p,
            &mut p,
            &mut p,
            &mut p,
            &mut p,
            &mut p,
            &mut p,
            (
            (
            (
            (
            (
            (
            (
            ("a", Box::new(move |_, _| nat)),
            ("a", Box::new(move |_, _| nat)),
            ("a", Box::new(move |_, _| nat)),
            ("a", Box::new(move |_, _| nat)),
            ("a", Box::new(move |_, _| nat)),
            ("A", Box::new(move |_, _| type0)),
            ("b", Box::new(move |_, _| bool_ty)),
            ("b", Box::new(move |_, _| bool_ty)),
            ("b", Box::new(move |_, _| nat)),
            ("b", Box::new(move |_, _| nat)),
            ("b", Box::new(move |_, _| nat)),
            ("b", Box::new(move |_, _| nat)),
            ("e", Box::new(|p, _| p.m.pretype())),
            ("k", Box::new(move |_, _| nat)),
            ("m", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
            ("n", Box::new(move |_, _| nat)),
            ("q", Box::new(move |_, _| pair_ty)),
            ("r", Box::new(move |_, _| pair_ty)),
            ("v", Box::new(move |_, _| nat)),
            ("v", Box::new(move |_, _| wrap_ty)),
            ("v", Box::new(move |p, xs| p.vec_ty(a, xs[0]))),
            ("v", Box::new(move |p, xs| p.vec_ty(nat, xs[1]))),
            ("v", Box::new(move |p, xs| p.vec_ty(xs[0], xs[1]))),
            ("x", Box::new(move |_, _| f_value)),
            ("x", Box::new(move |_, _| nat)),
            ("x", Box::new(move |_, _| nat)),
            ("x", Box::new(move |_, _| susp_ty)),
            ("x", Box::new(move |_, _| two_ty)),
            ("x", Box::new(move |_, _| ty_x)),
            ("x", Box::new(move |_, _| ty_x)),
            ("x", Box::new(move |_, _| ty_x)),
            ("x", Box::new(move |_, _| ty_x)),
            ("x₁", Box::new(move |_, _| nat)),
            ("x₂", Box::new(move |_, _| nat)),
            ("y", Box::new(move |_, _| l_ty)),
            ("y", Box::new(move |_, _| nat)),
            ("y", Box::new(move |_, _| nat)),
            ("y", Box::new(move |_, _| nat)),
            ("y", Box::new(move |p, xs| t_at(p, xs[0]))),
            ("z", Box::new(move |_, _| nat)),
            (1, None, reach, serves)
            (2, st.position(*y), reach, serves)
            (at(&mut p, f, &[a, z]), a),
            (at(&mut p, g, &[one, a]), a),
            (at(&mut p, g, &[z, a]), a),
            (p.m.bodies).push((
            (p.m.bodies).push((
            (p.m.bodies).push((
            (p.m.bodies).push((
            (p.m.bodies).push((
            (p.m.bodies).push((
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ));
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            ),
            );
            );
            )],
            )],
            )],
            ..
            ..
            ..call(id, args)
            ..function(ty, binders, clauses)
            .clauses
            .collect()
            .collect()
            .collect(),
            .collect();
            .expect("the clause binds the name");
            .expect("the clause binds the name");
            .filter(|a| ids.contains(&a.clause.0))
            .find(|row| row.name == PatVar(n))
            .flat_map(|c| c.calls.iter().map(|call| call.id))
            .is_ok()
            .iter()
            .iter()
            .iter()
            .map(|h| h.0)
            .map(|h| h.0)
            .map(|tm| {
            .map(|x| (x.call.0, x.steps.len()))
            .names
            .serves
            .unwrap_or_else(|_| panic!("a stop"))
            .unwrap_or_else(|_| panic!("a stop"))
            .unwrap_or_else(|_| panic!("a stop"))
            .unwrap_or_else(|_| panic!("a stop"));
            .unwrap_or_else(|_| panic!("a stop"));
            .unwrap_or_else(|_| panic!("a stop"));
            .unwrap_or_else(|_| panic!("a stop"));
            .unwrap_or_else(|_| panic!("a stop"));
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            0,
            1,
            1,
            1,
            1,
            ]
            ]
            ]
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            ],
            after: 0,
            alive
            alive.constrain(column_1, pattern, PatPlace::column(0));
            applied: 0,
            assert!(holds(&mut p, left, right, nat));
            assert!(holds(&mut p, left, right, nat));
            assert!(holds(&mut p, left, zero, nat));
            at(&mut p, by_h[0], &[n, g, ds_r]),
            at(&mut p, by_h[1], &[n, g, r]),
            at(&mut p, f, &[suc_k, t, i]),
            at(&mut p, f, &[u, v_, at_qs, n]),
            at(&mut p, f, &[u, v_, t, n]),
            at(&mut p, g, &[suc_k, ts_t, i]),
            at(&mut p, g, &[u, v_, at_qs, n]),
            at(&mut p, g, &[u, v_, t, suc_n]),
            at(&mut p, on, &[k, a, cons]),
            at(&mut p, on, &[suc_k, a, t]),
            at(&mut p, up, &[a, cons, k]),
            at(&mut p, up, &[a, t, suc_k]),
            at(&mut p, value, &[a, b, no]),
            at(&mut p, value, &[a, b, yes]),
            at(&mut p, value, &[a, two_b, no]),
            at(&mut p, value, &[m, suc_n]),
            at(&mut p, value, &[suc_m, n]),
            at(&mut p, value, &[two_a, b, yes]),
            at: Span(0),
            block: None,
            block: None,
            block: None,
            bound_by_a_local_elim,
            Box::new(move |p, _| p.m.data_value(vec, vec![a_ty], vec![k])),
            call: CallId(0),
            calls: all(f).own,
            calls: vec![CallId(0), CallId(1)],
            calls: vec![CallId(0)],
            calls: vec![CallId(0)],
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(
            clause(0, vec![c(nil, vec![])], vec![]),
            clause(0, vec![c(zero, vec![]), c(suc, vec![v(0)])], vec![]),
            clause(0, vec![c(zero, vec![]), c(zero, vec![])], vec![]),
            clause(0, vec![c(zero, vec![]), v(0)], vec![]),
            clause(0, vec![c(zero, vec![])], vec![]),
            clause(0, vec![v(0), c(zero, vec![])], vec![]),
            clause(0, vec![v(0), second(), c(zero, vec![])], vec![]),
            clause(0, vec![v(0), v(1), c(tt, vec![])], vec![]),
            clause(0, vec![z(), z()], vec![]),
            clause(1, vec![c(south, vec![]), v(0), c(tt, vec![])], vec![]),
            clause(1, vec![c(suc, vec![c(zero, vec![])])], vec![]),
            clause(1, vec![c(zero, vec![]), c(dz, vec![])], vec![]),
            clause(1, vec![v(0), c(nil, vec![]), c(ff, vec![])], vec![]),
            clause(1, vec![z(), c(suc, vec![v(0)])], vec![]),
            clause(2, vec![c(south, vec![]), v(0), c(ff, vec![])], vec![]),
            clause(2, vec![c(suc, vec![v(0)]), v(1)], vec![]),
            clause(2, vec![c(suc, vec![v(0)]), z()], vec![]),
            ClauseId(0),
            ClauseId(0),
            ClauseId(0),
            ClauseId(1),
            ClauseId(1),
            ClauseId(1),
            ClauseId(1),
            ClauseId(1),
            ClauseId(1),
            ClauseId(1),
            ClauseId(1),
            ClauseId(2),
            ClauseId(2),
            ClauseId(2),
            ClauseId(2),
            ClauseId(3),
            ClauseId(3),
            ClauseId(3),
            ClauseId(3),
            ClauseId(4),
            ClauseId(4),
            ColumnThen {
            cons: vec![vcons],
            crate::judge::type_head_or_none(&mut p.m, vec_k)
            dom: crate::sem::Dom::Term(vec_k),
            Err(_) => panic!("the block is refused"),
            Err(_) => panic!("the call is refused"),
            Err(_) => panic!("the call is refused"),
            Err(_) => panic!("the function is refused"),
            explicit: vec![v(1), v(2)].into(),
            failed.into_parts().0,
            failed.into_parts().0,
            for f in &block {
            goal: p.nat,
            goal: p.nat,
            goal: p.nat,
            id: FunctionId(id),
            indices: vec![n.typed()],
            indices: Vec::new(),
            indices: Vec::new(),
            let (call, seen) = (f.clauses[1].calls[0].clone(), seen.clone());
            let (left, right) = (
            let (reach, serves) = positions(at);
            let (reach, serves) = positions(at);
            let block = [one(0, 1), one(1, 0)];
            let call = f.clauses[1].calls[0].clone();
            let call = f.clauses[k as usize].calls[0].clone();
            let fin_n = p.m.data_value(fin, vec![], vec![n]);
            let left = at(&mut p, value, &args);
            let mut alive = Alive::new(ClauseId(k));
            let one = |id: u32, other: u32| {
            let pattern = f.clauses[k as usize].explicit[0].clone();
            let t = index(p, xs);
            let ty = pi(
            made.push((compiled(&mut p, &block), ty));
            move |p: &mut Prelude, u: Val| p.m.apply(qf, u).unwrap_or_else(|_| panic!("a stop"));
            name_at: Span(0),
            named: named.into(),
            nat,
            nat,
            nat,
            nat,
            nat,
            nat,
            nat,
            nat,
            nat,
            node: 0,
            node: 0,
            node: 0,
            node: 0,
            of: 0,
            of: FunctionId(of),
            Ok(Placed::Nothing)
            Ok(terms) => terms,
            Ok(tm) => Ok(tm),
            Ok(tm) => Ok(tm),
            Ok(tm) => tm,
            on_ty,
            p.m.apply(f, *a).unwrap_or_else(|_| panic!("a stop"))
            p.m.apply(f, *a).unwrap_or_else(|_| panic!("a stop"))
            p.m.apply(q_value, u_value)
            p.m.arrow(fin_n, top)
            p.m.bodies.clear();
            p.m.bodies.push((
            p.m.bodies.push((
            p.m.bodies.push((
            p.m.bodies.push((
            p.m.con_value(ff, vec![]),
            p.m.con_value(fs, vec![k, j]),
            p.m.con_value(fz, vec![k]),
            p.m.con_value(lc, vec![x, t]),
            p.m.con_value(ln, vec![]),
            p.m.con_value(p.ff, vec![]),
            p.m.con_value(p.tt, vec![]),
            p.m.con_value(qs, vec![t]),
            p.m.con_value(qz, vec![]),
            p.m.con_value(ts, vec![t]),
            p.m.con_value(tt, vec![]),
            p.m.data_value(fin, vec![], vec![t])
            p.m.data_value(wq, vec![f_value, q_value, u_value, v_value], vec![]);
            p.m.declare_con(list, "lc", vec![(x, false), (t, false)], vec![]);
            p.m.declare_con(w, "w1", vec![(t, false), (r, false)], vec![t_value]);
            p.m.declare_data("Wq", 0, vec![f_param, q_param, u_param, v_param], vec![]);
            p.m.instance(base, &sigma)
            p.m.instance(f.ty, &[(f_var, p.top)])
            p.m.instance(f.ty, &sigma)
            p.suc_value(k),
            p.suc_value(n),
            p.zero_value(),
            p.zero_value(),
            p.zero_value(),
            panic!("11.3, 6")
            panic!("11.3, 6: a call left at a leaf is not structural")
            panic!("11.9.2")
            panic!("11.9.2, 3")
            panic!("g's type at k is a Π over a term")
            panic!("g's type is a Π")
            panic!("ind v")
            panic!("ind y")
            panic!("v's type is a data type")
            passed,
            passed.why == crate::why::PassedWhy::NoBelow(ClosedBy::PathConstructor)
            passed_over: false,
            pat: v(0),
            pinned: Vec::new(),
            pinned: Vec::new(),
            pinned: Vec::new(),
            place(&mut p.m, &f, &st, own_variable, &[], &pooled),
            place: PatPlace::column(0),
            place: PatPlace::column(1),
            place: PatPlace::column(1),
            positions: vec![None, Some(0)],
            present(
            present(
            present(
            present(
            present(
            present(
            present(h, Part::Before, None, h.typed()),
            present(h, Part::Below, None, h.typed()),
            present(h, Part::Hypothesis(0), None, h.typed()),
            present(k, Part::Hypothesis(0), None, k.typed()),
            present(m, Part::Field(0), Some(at_m), m.typed()),
            present(n, Part::Before, Some(at_n), n.typed()),
            present(n, Part::Field(0), Some(at_n.clone()), n.typed()),
            Rc::new(move |_, leaf| {
            Rc::new(move |_, leaf| {
            Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
            Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
            Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
            Rc::new(move |m, _| Ok(m.con_tm(zero, &[], vec![], vec![]))),
            Rc::new(move |m, leaf| serve_in(m, leaf, &call, &[name(leaf, 1), name(leaf, 0)])),
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            Rc::new(move |m, leaf| {
            repeats: Vec::new(),
            serves: vec![Served {
            serves: vec![serves(0), serves(2)],
            serves: vec![serves(1)],
            solved: Vec::new(),
            solved: Vec::new(),
            solved: Vec::new(),
            sort: p.nat_sort,
            sort: p.nat_sort,
            sort: p.vec,
            steps: Vec::new(),
            then(x),
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            ty,
            up_ty,
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![
            vec![c(north, vec![]), c(suc, vec![v(0)]), c(suc, vec![v(1)])],
            vec![call(
            vec![call(0, vec![CallArg::Blank, rv(2), CallArg::Other])],
            vec![call(0, vec![CallArg::Blank, rv(2)])],
            vec![call(0, vec![rv(0), CallArg::Blank, rv(3), rv(6)])],
            vec![call(0, vec![rv(0), rc(suc, vec![rv(1)]), rv(3)])],
            vec![call(0, vec![rv(0)]), call(1, vec![rv(2)])],
            vec![clause(
            vec![clause(
            vec![E, E],
            vec![E, E],
            vec![E; 3],
            vec![E; 3],
            vec![E; 3],
            vec![E; 3],
            vec![E; 3],
            vec![E; 3],
            vec![E; 4],
            vec![E],
            vec![E],
            vec![E],
            vec![E],
            vec![Named {
            vec![pattern()],
            vec![pattern],
            vec![v(0), c(d1, vec![v(1), v(2)])],
            vec![v(0), c(fs, vec![v(1), v(2)]), v(3)],
            vec![v(0), v(1), c(lc, vec![v(2), v(3)])],
            Vec::new()
            Why::NoRecursionVariable {
            Why::NotStructural { call, .. } if call.id == CallId(0)
            }
            } if barred.is_empty()
            })
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            }),
            },
            };
            }]
            }],
        "x, on which ps depends, is not generalized"
        "y",
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        &mut p,
        (args.iter()).fold(f, |f, a| {
        (at_the_root(&st, &f).into_iter())
        (judge::converts(&mut p.m, a, b, ty).unwrap_or_else(|_| panic!("a stop"))).is_ok()
        (list, ln, lc)
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((
        (p.m.bodies).push((ClauseId(0), Rc::new(|m, leaf| m.quote(name(leaf, 1).value))));
        (p.m.bodies).push((ClauseId(0), Rc::new(|m, leaf| m.quote(name(leaf, 2).value))));
        (p.m.bodies).push((ClauseId(2), Rc::new(|m, leaf| m.quote(name(leaf, 0).value))));
        (reach, serves)
        (terms.iter())
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        ));
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        );
        )],
        )],
        )],
        )],
        )],
        )],
        )],
        )],
        .collect()
        .collect();
        .collect();
        .collect();
        .collect();
        .filter(|a| a.clause.0 == 0)
        .filter(|a| a.clause.0 == 0)
        .filter(|a| a.clause.0 == 1)
        .fold(result, |cod, x| p.m.pi_value(x, cod))
        .into(),
        .iter()
        .iter()
        .map(|&k| {
        .map(|d| (d.con, d.field, d.nth))
        .map(|h| h.0)
        .rev()
        .steps
        .unwrap_or_else(|_| panic!("a stop"))
        //                                 g (suc (suc n)) a = f a n
        // (b). p for v is bound at Φ's `Q u` at the WITNESS of u, `QF (record {})`: at u as spelled it would name f's own u,
        // `suc` stands for another type's constructor of the same name
        // again at the same node, and rec on column 2, beneath it, serves the second (11.3, 5).
        // and a false control
        // and a false control
        // at (x : F) (z : ℕ) (y : W F x) (v : Vec ℕ z) → ℕ. At an open F the blank takes the value m; at
        // D (n : ℕ) (g : Fin n → ⊤) : Type 0 ; d0 : D n g ; ds : D n g → D n g.   Γ = h : (n : ℕ) → Fin n → ⊤
        // even (suc n) = odd (suc n)
        // even zero = true ; even (suc n) = odd n ; odd zero = false ; odd (suc n) = even n
        // f (suc m) (suc n) = plus (f m (suc n)) (f (suc m) n)
        // f , g : (u : ⊤) (v : QF u) → Wq ⊤ QF u v → ℕ → ℕ
        // f : (a : ℕ) → ℕ → ℕ            g : ℕ → (a : ℕ) → ℕ      (the columns in another order)
        // F := ⊤ the reach is empty, and 11.8's step 3 asks m ≡ suc m.
        // f a (suc n) = g n (suc a)       g (suc zero) a = a
        // f a zero = a                    g zero a = a
        // f n t0 i = zero ; f n (ts t) (fz k) = g n t (fz k) ; f n (ts t) (fs k i) = g n t (fs k i)
        // f u v qz n = n ; f u v (qs t) n = g u v t (suc n) ; g u v qz n = zero ; g u v (qs t) n = f u v t n
        // f x z (w1 t r) nil = zero ; f x z (w1 t r) (cons m a u) = f x _ r u
        // f x zero = zero
        // f zero (suc n) = f zero n
        // f zero = zero ; f (suc n) = zero ; g x = zero.   g writes no constructor, so it has no recursion variable.
        // f1 , f2 : (n : ℕ) (g : Fin n → ⊤) (y : D n t) → ℕ, t being g, or h n
        // f1 n g d0 = zero ; f1 n g (ds r) = suc (f2 n g r) ; and f2 likewise, calling f1
        // g (suc (suc k)) (cons (suc k) a (cons k b u)) false = suc (g k u false)
        // g (suc zero) (cons zero a nil) false = zero
        // g n t0 i = zero ; g n (ts t) i = f n t i
        // g n v true = zero
        // g zero nil false = zero
        // h a zero false = zero ; h a (suc zero) false = zero ; h a (suc (suc b)) false = h a b false
        // h zero b true = zero ; h (suc zero) b true = zero ; h (suc (suc a)) b true = h a b true
        // Law 1: the two spellings' members convert, at the signature that the two share up to conversion.
        // n is a parameter column. Beneath the step f splits i : Fin p, and 'suc k ≃ p' is Binder's, p being live.
        // name would be another type, so the arguments are made at the signature's own domain
        // position is fixed, by its witness, and g is generalized with the member's other arguments (11.9.3, 3 (a')).
        // T (n : ℕ) : Type 0 ; t0 ; ts : T n → T n.      f , g : (n : ℕ) → T n → Fin n → ℕ
        // the A of e4l's signature is the first outer variable that it made; a second of the same
        // The second clause, by conversion, at open arguments.
        // The second parameter's TYPE names n, so (a) says no; it has one element, so the two signatures convert: the
        // The tree splits column 3 first. There rec on column 1 serves the first call; the search is made
        // u : ⊤ lives before u, so its position is of kind (a), and u is generalized; v's stays
        // up : (A : Type 0) → L A → ℕ → ℕ             on : ℕ → (A : Type 0) → L A → ℕ
        // up A (lc x t) = on ℕ t : 11.9.7, 3 asks r ≡ p at the parameter column
        // up A (lc x t) k = on (suc k) A t            on k A (lc x t) = up A t (suc k)
        // up A ln k = k                               on k A ln = k
        // which nothing above the shared term binds.
        // Wq (F : Type 0) (Q : F → Type 0) (u : F) (v : Q u) ; qz ; qs : Wq F Q u v → Wq F Q u v.   Γ = QF : ⊤ → Type 0
        ] {
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        applied: 0,
        args,
        args.iter().fold(f, |f, a| {
        args: &[Typed<Val>],
        args: &[Typed<Val>],
        assert!(!holds(&mut p, left, right, bool_ty));
        assert!(!holds(&mut p, left, right, nat));
        assert!(at.reach.is_empty());
        assert!(bound_by_a_local_elim);
        assert!(holds(&mut p, by_g[0], by_h[0], *ty));
        assert!(holds(&mut p, by_g[1], by_h[1], *ty));
        assert!(holds(&mut p, instance, base_at_sigma, f.ty));
        assert!(holds(&mut p, left, k, nat));
        assert!(holds(&mut p, left, k, nat));
        assert!(holds(&mut p, left, n, nat));
        assert!(holds(&mut p, left, no, bool_ty));
        assert!(holds(&mut p, left, right, bool_ty));
        assert!(holds(&mut p, left, right, bool_ty));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, right, nat));
        assert!(holds(&mut p, left, yes, bool_ty));
        assert!(holds(&mut p, left, z, nat));
        assert!(holds(&mut p, left, z, nat));
        assert!(holds(&mut p, left, z, nat));
        assert!(holds(&mut p, left, z, nat));
        assert!(holds(&mut p, left, z, nat));
        assert!(holds(&mut p, left, z, nat));
        assert!(matches!(
        assert!(matches!(
        assert!(matches!(
        assert!(matches!(crate::rec::together(&mut p.m, &[]), Ok(none) if none.is_empty()));
        assert!(passed.iter().all(|passed| {
        assert_eq!(*refusals.borrow(), vec![None, Some((1, true))]);
        assert_eq!(*seen.borrow(), vec![0, 0]);
        assert_eq!(*told.borrow(), vec![Some(vec![1]), Some(vec![])]);
        assert_eq!(*told.borrow(), vec![Some(vec![]), Some(vec![(0, 0)]), None]);
        assert_eq!(matches!(found, Ok(Placed::Ind(_))), is_there);
        assert_eq!(passed.len(), usize::from(second_run));
        assert_eq!(steps_of(&at.serves[0]), vec![(vcons, 2, 0)]);
        at.reach.is_empty(),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(0),
        at: Span(100 + id),
        at: Span(n),
        binders,
        block: None,
        body: Body::Term,
        bound: b,
        Box::new(move |p, _| p.m.apply(k, a).unwrap_or_else(|_| panic!("a stop"))),
        Box::new(move |p, xs| p.m.apply(k, xs[0]).unwrap_or_else(|_| panic!("a stop"))),
        Box::new(move |p, xs| p.m.apply(k, xs[0]).unwrap_or_else(|_| panic!("a stop"))),
        Box::new(move |p, xs| {
        Box::new(|_, xs| xs[0]),
        Box::new(|p, xs| p.suc_value(xs[1])),
        Call {
        call: &Call<M>,
        call: &Call<M>,
        call: CallId(id),
        calls,
        clauses,
        columns: st.columns_now(),
        columns: st.columns_now(),
        columns: st.columns_now(),
        columns: st.columns_now(),
        columns: st.columns_now(),
        columns: vec![
        columns: vec![then(n), then(v), then(b)],
        columns: vec![then(x1), then(x2)],
        columns[0].does
        compiled(&mut p, &[up, on]);
        compiled(&mut p, &f);
        compiled(&mut p, &f);
        compiled(&mut p, &f);
        compiled(&mut p, &f);
        con: p.cons,
        con: p.suc,
        cons: vec![con],
        cons: vec![con],
        cons: vec![cons_l, cons_m],
        cons: vec![p.suc, node],
        cube: None,
        depth, closed_by, ..
        e4l_bodies(&mut p, &f);
        else {
        else {
        else {
        else {
        entry(a, Role::Argument, Some(at_a)),
        entry(h, Role::Hypothesis { node, field: 0 }, None),
        entry(n, Role::Argument, Some(at_n)),
        entry(n, Role::Argument, Some(at_n.clone())),
        entry(x, Role::Copy { node }, Some(PatPlace::column(0))),
        Err(_) => panic!("a judgment stopped"),
        Err(_) => panic!("the root is refused"),
        Err(Ended::Refused(failed)) => Err(failed.into_parts().0),
        Err(Ended::Stopped(_)) => panic!("a judgment stopped"),
        explicit,
        explicit: binders.iter().filter(|b| **b == Plicity::Explicit).count(),
        explicit: explicit.into(),
        explicit: explicit.into(),
        explicit: fields.into(),
        explicit: vec![v(1), v(2)].into(),
        f.ty =
        f.ty =
        failed.into_parts().0,
        field: 0,
        field: 2,
        for (id, f) in [(1, &even), (3, &odd)] {
        for (id, f) in [(1, &up), (3, &on)] {
        for (id, n) in [(0, 0), (2, 0), (3, 0)] {
        for (id, value) in [(0, tt), (2, ff)] {
        for (k, flag) in [(2, tt), (5, ff)] {
        for (left, right) in [
        for args in [[zero, b, yes], [one, b, yes], [a, zero, no], [a, one, no]] {
        for id in [0, 2] {
        for id in [0, 3] {
        for k in 0..3 {
        for k in 0..3 {
        for k in [0, 1, 3, 4] {
        for later in [at_fz, at_fs] {
        for spelled_by_h in [false, true] {
        Function {
        goal: p.nat,
        held: Carried::new(b.value, Some(b.ty), &Vec::new()),
        held: Carried::new(now.value, Some(now.ty), &Vec::new()),
        held: st.label.held_from_now(suc_n, Some(p.nat)),
        id: CallId(id),
        id: ClauseId(id),
        id: FunctionId(0),
        implicit: false,
        implicit: false,
        indices: Vec::new(),
        judge::converts(&mut p.m, a, b, ty)
        kind: NodeKind::Ind(Recursion {
        kind: NodeKind::Ind(Recursion {
        kind: NodeKind::Rec(Recursion {
        kind: NodeKind::Split,
        kind: NodeKind::Split,
        kind: NodeKind::Split,
        kind: NodeKind::Split,
        kind: NodeKind::Split,
        label: crate::state::Label::empty(Form::Clauses),
        label: crate::state::Label::empty(Form::Clauses),
        leaf: &Leaf<M>,
        leaf: &Leaf<M>,
        let ((by_g, ty), (by_h, _)) = (&made[0], &made[1]);
        let (_, a) = p.m.outer("a", a_ty);
        let (_, a) = p.m.outer("a", nat);
        let (_, a) = p.m.outer("a", nat);
        let (_, a) = p.m.outer("A", type0);
        let (_, a_ty) = p.m.outer("A", type0);
        let (_, b) = p.m.outer("b", a_ty);
        let (_, b) = p.m.outer("b", nat);
        let (_, g) = p.m.outer("g", at_n);
        let (_, h) = p.m.outer("h", h_ty);
        let (_, i) = p.m.outer("i", fin_suc_k);
        let (_, j) = p.m.outer("j", fin_k);
        let (_, k) = p.m.outer("k", nat);
        let (_, k) = p.m.outer("k", nat);
        let (_, k) = p.m.outer("k", nat);
        let (_, m) = p.m.outer("m", nat);
        let (_, m) = p.m.outer("m", nat);
        let (_, n) = p.m.outer("n", nat);
        let (_, n) = p.m.outer("n", nat);
        let (_, n) = p.m.outer("n", nat);
        let (_, n) = p.m.outer("n", nat);
        let (_, n) = p.m.outer("n", nat);
        let (_, n) = p.m.outer("n", nat);
        let (_, plus) = p.m.outer("plus", binary);
        let (_, qf) = p.m.outer("QF", family);
        let (_, r) = p.m.outer("r", d_n_g);
        let (_, t) = p.m.outer("t", l_a);
        let (_, t) = p.m.outer("t", t_ty);
        let (_, t) = p.m.outer("t", t_ty);
        let (_, u) = p.m.outer("u", top);
        let (_, u) = p.m.outer("u", vec_k);
        let (_, v) = p.m.outer("v", vec_n);
        let (_, v_) = p.m.outer("v", v_ty);
        let (_, x) = p.m.outer("x", a);
        let (_, x) = p.m.outer("x", a_ty);
        let (_, x) = p.m.outer("x", nat);
        let (_, xs) = p.m.outer("xs", vec_m);
        let (at_qz, at_qs, suc_n, z) = (
        let (bool_ty, zero, suc, ff) = (p.bool_ty, p.zero, p.suc, p.ff);
        let (even, odd) = (made[0], made[1]);
        let (f, g) = (made[0], made[1]);
        let (f, g) = (made[0], made[1]);
        let (f, g) = (made[0], made[1]);
        let (f_param, f_value) = p.m.generic("F", type0);
        let (f_var, f_value) = p.m.outer("F", p.type0);
        let (g_param, g) = p.m.generic("g", at_n);
        let (hn, hn_value) = p.m.generic("n", nat);
        let (index, _) = p.m.generic("i", param_value);
        let (left, inner) = (
        let (left, right) = (
        let (left, right) = (
        let (left, right) = (
        let (left, right) = (
        let (left, right) = (
        let (left, right) = (
        let (left, right) = (
        let (left, right) = (at(&mut p, even, &[suc_n]), at(&mut p, even, &[n]));
        let (left, right) = (at(&mut p, even, &[suc_n]), at(&mut p, odd, &[n]));
        let (left, right) = (at(&mut p, f, &[a, suc_n]), at(&mut p, g, &[n, suc_a]));
        let (left, right) = (at(&mut p, g, &[two_n, a]), at(&mut p, f, &[a, n]));
        let (left, right) = (at(&mut p, odd, &[suc_n]), at(&mut p, even, &[n]));
        let (left, right) = (at(&mut p, up, &[a, cons, k]), at(&mut p, on, &[k, a, t]));
        let (left, right) = (at(&mut p, value, &[z, suc_n]), at(&mut p, value, &[z, n]));
        let (list, ln, lc) = list(&mut p);
        let (list, ln, lc) = list(&mut p);
        let (mut f, a) = e4l_over(&mut p);
        let (n_param, n) = p.m.generic("n", nat);
        let (nat, bool_ty, zero, suc) = (p.nat, p.bool_ty, p.zero, p.suc);
        let (nat, bool_ty, zero, suc, ff) = (p.nat, p.bool_ty, p.zero, p.suc, p.ff);
        let (nat, bool_ty, zero, suc, tt, ff) = (p.nat, p.bool_ty, p.zero, p.suc, p.tt, p.ff);
        let (nat, bool_ty, zero, suc, tt, ff) = (p.nat, p.bool_ty, p.zero, p.suc, p.tt, p.ff);
        let (nat, fin, fz, fs, zero) = (p.nat, p.fin, p.fz, p.fs, p.zero);
        let (nat, nil, cons, zero) = (p.nat, p.nil, p.cons, p.zero);
        let (nat, top, fin, zero, suc) = (p.nat, p.top, p.fin, p.zero, p.suc);
        let (nat, type0, suc) = (p.nat, p.type0, p.suc);
        let (nat, type0, top, zero, suc) = (p.nat, p.type0, p.top, p.zero, p.suc);
        let (nat, type0, zero) = (p.nat, p.type0, p.zero);
        let (nat, zero, suc) = (p.nat, p.zero, p.suc);
        let (nat, zero, suc) = (p.nat, p.zero, p.suc);
        let (nat, zero, suc) = (p.nat, p.zero, p.suc);
        let (nat, zero, suc, type0) = (p.nat, p.zero, p.suc, p.type0);
        let (nil, cons, suc_k) = (
        let (one, single) = (p.suc_value(z), p.m.con_value(p.cons, vec![z, a, nil]));
        let (one, two) = (
        let (param, param_value) = p.m.generic("A", p.type0);
        let (param, param_value) = p.m.generic("F", p.type0);
        let (param, param_value) = p.m.generic("n", p.nat);
        let (q_param, q_value) = p.m.generic("Q", q_ty);
        let (r, _) = p.m.generic("r", d_n_g);
        let (r, _) = p.m.generic("r", itself);
        let (r, _) = p.m.generic("r", t_n);
        let (r, _) = p.m.generic("r", w_t);
        let (suc_a, suc_b) = (p.suc_value(a), p.suc_value(b));
        let (suc_a, suc_n, one) = (p.suc_value(a), p.suc_value(n), p.suc_value(z));
        let (suc_m, suc_n) = (p.suc_value(m), p.suc_value(n));
        let (t, _) = p.m.generic("t", l_a);
        let (t, t_value) = p.m.generic("t", param_value);
        let (ts_t, at_fz, at_fs) = (
        let (two_a, two_b) = (p.suc_value(suc_a), p.suc_value(suc_b));
        let (u_param, u_value) = p.m.generic("u", f_value);
        let (up, on) = (made[0], made[1]);
        let (v_param, v_value) = p.m.generic("v", q_u);
        let (why, ..) = left_at_a_leaf(&mut p.m, &f, &st, &all(&f)).into_parts();
        let (why, ..) = left_at_a_leaf(&mut p.m, &f, &st, &only(&[id])).into_parts();
        let (x, _) = p.m.generic("x", param_value);
        let (x, value) = p.m.generic(name, ty);
        let (yes, no) = (p.m.con_value(tt, vec![]), p.m.con_value(ff, vec![]));
        let (z, suc_m) = (p.zero_value(), p.suc_value(m));
        let (z, suc_n) = (p.zero_value(), p.suc_value(n));
        let (z, yes, no) = (
        let (zero, yes, no) = (
        let a_ty = ps[0].value;
        let at_k = p.m.inst(cod, k).unwrap_or_else(|_| panic!("a stop"));
        let at_n = to_top(&mut p, n);
        let at_n = to_top(&mut p, n);
        let base = compiled(&mut p, &f);
        let base_at_sigma =
        let binary = p.m.arrow(nat, to_nat);
        let call = f.clauses[1].calls[0].clone();
        let call = f.clauses[1].calls[0].clone();
        let call = f.clauses[1].calls[0].clone();
        let call = f.clauses[1].calls[0].clone();
        let call = f.clauses[1].calls[0].clone();
        let call = f.clauses[2].calls[0].clone();
        let call = f.clauses[3].calls[0].clone();
        let call = f.clauses[3].calls[0].clone();
        let call = g.clauses[1].calls[0].clone();
        let call = g.clauses[1].calls[0].clone();
        let call = g.clauses[2].calls[0].clone();
        let call = on.clauses[1].calls[0].clone();
        let call = up.clauses[1].calls[0].clone();
        let calls = f.clauses[2].calls.clone();
        let clauses = |first: u32, of: u32, arg: CallArg<M>| {
        let clauses = |first: u32, of: u32, last: CallArg<M>| {
        let clauses = |first: u32, of: u32| {
        let cod = to_top(&mut p, hn_value);
        let cons = p.m.con_value(p.cons, vec![m, x, xs]);
        let crate::sem::TypeHead::Data { ps, .. } =
        let crate::sem::TypeHead::Pi {
        let crate::sem::TypeHead::Pi { cod, .. } = crate::judge::type_head_or_none(&mut p.m, f.ty)
        let d = p.m.declare_data("D", 0, vec![n_param, g_param], vec![]);
        let d0 = p.m.declare_con(d, "d0", vec![], vec![]);
        let d_n_g = p.m.data_value(d, vec![n, g], vec![]);
        let d_n_g = p.m.data_value(d, vec![n, g], vec![]);
        let ds = p.m.declare_con(d, "ds", vec![(r, false)], vec![]);
        let ds_r = p.m.con_value(ds, vec![r]);
        let Err(Ended::Refused(failed)) = crate::rec::together(&mut p.m, &[f, g]) else {
        let Err(Ended::Refused(failed)) = tree::compile_block(&mut p.m, &[even, odd]) else {
        let even = member(
        let even = member(0, ty, vec![E], clauses(0, 1, rc(suc, vec![rv(0)])));
        let f = e4l(&mut p);
        let f = function(
        let f = function(
        let f = function(
        let f = length(&mut p);
        let f = length(&mut p);
        let f = member(
        let f = member(
        let f = member(
        let f = member(0, ty, vec![E; 4], clauses(0, 1, rc(suc, vec![rv(3)])));
        let f = n2l(&mut p);
        let f = n2l(&mut p);
        let family = p.m.arrow(top, type0);
        let fin_at = move |m: &mut Model, n: Val| m.data_value(fin, vec![], vec![n]);
        let fin_k = p.m.data_value(fin, vec![], vec![k]);
        let fin_k = p.m.data_value(fin, vec![], vec![k]);
        let fin_suc_k = p.m.data_value(fin, vec![], vec![suc_k]);
        let found = placed(&mut p, &f, &st, 0, &pooled);
        let g = member(
        let g = member(
        let g = member(1, ty, vec![E; 4], clauses(2, 0, rv(3)));
        let g = member(1, ty, vec![E], vec![clause(2, vec![v(0)], vec![])]);
        let h_ty = p.m.pi_value(hn, cod);
        let inner = p.m.con_value(p.cons, vec![k, b, u]);
        let inner = Pat::Con {
        let instance = compiled(&mut p, &f);
        let itself =
        let l_a = p.m.data_value(list, vec![a], vec![]);
        let l_a = p.m.data_value(list, vec![param_value], vec![]);
        let lc =
        let left = at(&mut p, even, &[z]);
        let left = at(&mut p, f, &[u, v_, at_qz, n]);
        let left = at(&mut p, g, &[u, v_, at_qz, n]);
        let left = at(&mut p, odd, &[z]);
        let left = at(&mut p, on, &[k, a, nil]);
        let left = at(&mut p, up, &[a, nil, k]);
        let left = at(&mut p, value, &[a_ty, suc_m, cons]);
        let left = at(&mut p, value, &[a_ty, z, nil]);
        let left = at(&mut p, value, &[n, v, yes]);
        let left = at(&mut p, value, &[one, single, no]);
        let left = at(&mut p, value, &[suc_m, suc_n]);
        let left = at(&mut p, value, &[suc_suc_k, outer, no]);
        let left = at(&mut p, value, &[x, z]);
        let left = at(&mut p, value, &[z, nil, no]);
        let list = p.m.declare_data("L", 0, vec![param], vec![]);
        let ln = p.m.declare_con(list, "ln", vec![], vec![]);
        let made = compiled(&mut p, &[even, odd]);
        let made = compiled(&mut p, &[f, g]);
        let made = compiled(&mut p, &[f, g]);
        let made = compiled(&mut p, &[f, g]);
        let made = compiled(&mut p, &[up, on]);
        let mut f = function(
        let mut made = Vec::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut p = Prelude::new();
        let mut st = st.clone();
        let named = if named {
        let nil = p.m.con_value(p.nil, vec![]);
        let nil = p.m.con_value(p.nil, vec![]);
        let odd = member(
        let odd = member(1, ty, vec![E], clauses(2, 0, rv(0)));
        let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 0, &all(&f)) else {
        let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
        let on = member(
        let on = member(1, ty, vec![E; 2], clauses(2, 0));
        let on_ty = pi(
        let one = p.suc_value(zero);
        let one = || c(suc, vec![c(zero, vec![])]);
        let outer = p.m.con_value(p.cons, vec![suc_k, a, inner]);
        let q_ty = p.m.arrow(f_value, type0);
        let q_u =
        let qf_at =
        let qs = p.m.declare_con(wq, "qs", vec![(r, false)], vec![]);
        let qz = p.m.declare_con(wq, "qz", vec![], vec![]);
        let reach = at.reach.iter().filter_map(|x| st.position(*x)).collect();
        let refusals = Rc::new(std::cell::RefCell::new(Vec::new()));
        let right = at(&mut p, plus, &[one, two]);
        let right = at(&mut p, value, &[a_ty, m, xs]);
        let right = at(&mut p, value, &[k, u, no]);
        let right = p.suc_value(inner);
        let right = p.suc_value(right);
        let right = p.suc_value(right);
        let row = (leaf.names.iter().find(|row| row.name == PatVar(n)))
        let row = leaf
        let seen = Rc::new(std::cell::RefCell::new(Vec::new()));
        let seen = refusals.clone();
        let seen = told.clone();
        let seen = told.clone();
        let serves = at
        let sigma = [(a, p.nat)];
        let slot = st.label.columns[1];
        let split_of_m = record(&st, 0);
        let st = root(&mut p, &f);
        let st = root(&mut p, &f);
        let suc_k = p.suc_value(k);
        let suc_k = p.suc_value(k);
        let suc_suc_k = p.suc_value(suc_k);
        let t0 = p.m.declare_con(t_sort, "t0", vec![], vec![]);
        let t_n = p.m.data_value(t_sort, vec![param_value], vec![]);
        let t_sort = p.m.declare_data("T", 0, vec![param], vec![]);
        let t_ty = p.m.data_value(t_sort, vec![suc_k], vec![]);
        let t_ty = p.m.data_value(wq, vec![top, qf, u, v_], vec![]);
        let terms = match tree::compile_block(&mut p.m, block) {
        let text = f.clauses[1].calls[0].clone();
        let third = || c(w1, vec![v(2), v(3)]);
        let tm = match tree::compile(&mut p.m, f) {
        let to_nat = p.m.arrow(nat, nat);
        let to_top = move |p: &mut Prelude, n: Val| {
        let told = Rc::new(std::cell::RefCell::new(Vec::new()));
        let told = Rc::new(std::cell::RefCell::new(Vec::new()));
        let ts = p.m.declare_con(t_sort, "ts", vec![(r, false)], vec![]);
        let two = |n: u32| c(suc, vec![c(suc, vec![v(n)])]);
        let two_n = p.suc_value(suc_n);
        let ty = pi(
        let ty = pi(
        let ty = pi(
        let ty = pi(
        let ty = pi(
        let ty = pi(
        let ty = pi(
        let ty = pi(&mut p, vec![("n", Box::new(move |_, _| nat))], bool_ty);
        let ty = pi(&mut p, vec![("n", Box::new(move |_, _| nat))], bool_ty);
        let ty = pi(&mut p, vec![("x", Box::new(move |_, _| nat))], nat);
        let ty = ty(p, &values);
        let up = member(
        let up = member(0, ty, vec![E; 2], clauses(0, 1));
        let up_ty = pi(
        let v_ty = qf_at(&mut p, u);
        let value = compiled(&mut p, &f);
        let value = compiled(&mut p, &f);
        let value = compiled(&mut p, &f);
        let value = compiled(&mut p, &f);
        let vec_m = p.vec_ty(a_ty, m);
        let vec_n = p.vec_ty(a_ty, n);
        let w = p.m.declare_data("W", 0, vec![param], vec![index]);
        let w1 =
        let w_t = p.m.data_value(w, vec![param_value], vec![t_value]);
        let Why::NotStructural {
        let Why::NotStructural { columns, .. } = why else {
        let wq =
        let z = p.zero_value();
        let z = p.zero_value();
        let z = || c(zero, vec![]);
        levels: Vec::new(),
        list: vec![Rc::new(outer), Rc::new(inner)],
        list: vec![Rc::new(record)],
        m: &mut Model,
        m: &mut Model,
        match m.aside(|m| serve(m, &leaf.nodes, call, args, &[])).0? {
        match m.aside(|m| serve(m, &leaf.nodes, call, args, &[])).0? {
        motive: p.m.lam(x, universe),
        motive_level: 1,
        name: PatVar(n),
        named: vec![Named {
        named: Vec::new(),
        named: Vec::new().into(),
        named: Vec::new().into(),
        named: Vec::new().into(),
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nat,
        nth: 0,
        nth: 0,
        of: 0,
        of: FunctionId(0),
        Ok(Err(failed)) => Err(failed.into_parts().0),
        Ok(Ok(tm)) => Ok(p.m.show_term(&tm)),
        Ok(placed) => Ok(placed),
        Ok(Placed::Ind(_))
        Ok(Placed::Ind(_))
        Ok(Placed::Ind(_))
        Ok(Placed::Nothing)
        Ok(Placed::Nothing)
        Ok(Placed::Nothing)
        Ok(Placed::Nothing)
        Ok(Placed::Nothing)
        Ok(Placed::Rec { .. })
        Ok(st) => st,
        own: f
        own: ids.iter().map(|id| CallId(*id)).collect(),
        own: None,
        own: Some(b.var),
        own: vec![CallId(1)],
        own: Vec::new(),
        own: Vec::new(),
        own: Vec::new(),
        p,
        p,
        p,
        p.m.arrow(fin_k, top)
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.bodies.push((
        p.m.declare_con(d, "d1", vec![(k, false), (r, false)], vec![suc_k]);
        p.m.declare_con(l, "cons", vec![(a, false), (t, false)], vec![]);
        p.m.declare_con(list, "lc", vec![(x, false), (t, false)], vec![]);
        p.m.declare_con(m_sort, "cons", vec![(t, false), (a, false)], vec![]);
        p.m.declare_con(pair, "pr", vec![(m, false), (b, false)], vec![]);
        p.m.declare_con(t, "node", vec![(l, true), (k, false), (r, false)], vec![]);
        p.m.declare_con(w, "w1", vec![(t, false), (r, false)], vec![t_value]);
        p.m.eval(&tm).unwrap_or_else(|_| panic!("a stop"))
        p.m.instance(f.ty, &[(a, p.nat)])
        p.m.instance(f.ty, &[(f_var, constant)])
        p.m.instance(f.ty, &[(f_var, p.top)])
        p.m.instance(open, &[(k_var, constant)])
        p.m.instance(open, &[(k_var, identity)])
        p.m.second_run = second_run;
        panic!("11.3, 3")
        panic!("11.4")
        panic!("11.5, 1")
        panic!("11.5, 2")
        panic!("11.5, 3")
        panic!("11.5, the indices, 5")
        panic!("11.8, 2")
        panic!("11.8, 3")
        panic!("11.8, 5")
        panic!("a Π has a Π for its head form")
        panic!("ind n in north")
        panic!("ind n")
        panic!("ind n")
        panic!("ind t")
        panic!("ind v")
        panic!("ind v, as in the neighbor's case")
        panic!("ind x°")
        panic!("ind x₂")
        panic!("ind y in north")
        panic!("ind y in north")
        panic!("ind y")
        panic!("ind y")
        panic!("ind y")
        panic!("ind y")
        panic!("ind y")
        panic!("ind y")
        panic!("ind y")
        panic!("rec v")
        part,
        parts: Parts::Con(p.suc, vec![inner]),
        parts: Parts::Whole,
        pinned: Vec::new(),
        place(&mut p.m, &f, &st, Some(b), &in_case(&[1, 2]), &pooled),
        place(&mut p.m, &f, &st, Some(y), &in_case(&[0]), &pooled),
        place,
        place,
        place: PatPlace::column(2),
        placed(&mut p, &f, &st, 0, &all(&f)),
        placed(&mut p, &f, &st, 0, &all(&f)),
        placed(&mut p, &f, &st, 0, &all(&f)),
        placed(&mut p, &f, &st, 0, &alone),
        placed(&mut p, &f, &st, 1, &only(&[])),
        placed(&mut p, &f, &st, 1, &pooled),
        placed(&mut p, &f, &st, 1, &pooled),
        Placed::Ind(at) => {
        Placed::InsideACube(..) => panic!("no test has such a cube"),
        Placed::Nothing => (0, None, Vec::new(), Vec::new()),
        Placed::Rec { y, at } => {
        pools: vec![crate::text::Pool {
        pools: vec![crate::text::Pool {
        pools: vec![crate::text::Pool {
        pools: vec![crate::text::Pool {
        pools: Vec::new(),
        pools: Vec::new(),
        ps: Vec::new(),
        rc(suc, vec![rv(0)])
        repeats: Vec::new(),
        role,
        rv(0)
        served(&mut p, &nodes, &calls[0], &args).ok(),
        served(&mut p, &nodes, &calls[1], &args).ok(),
        served(&mut p, &nodes, &text, &args).ok(),
        serves: vec![Served {
        siblings: Vec::new(),
        solved: Vec::new(),
        Some("(h (suc m))".to_owned())
        Some("(H.1.0 k refl false)".to_owned())
        Some("k".to_owned())
        sort: p.nat_sort,
        sort: p.nat_sort,
        sort: SortOf::Kan(0),
        st.label.row_mut(slot).parts = Parts::Con(taken, Vec::new());
        st.record_node(split_of_m);
        st.take_out(key(&st, 0));
        steps: vec![down],
        steps_of(&at.serves[0]),
        telescope,
        telescope,
        telescope,
        telescope,
        telescope: crate::split::telescope(st, in_hand, &[]),
        telescope: vec![
        telescope: vec![
        telescope: vec![
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty,
        ty: Some(b.ty),
        typed(row.value, row.ty.expect("no dimension"))
        typed(row.value, row.ty.expect("no dimension"))
        value: b.value,
        values.push(value);
        vars.push(x);
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![
        vec![(
        vec![("v", Box::new(move |p, _| p.vec_ty(a, n)))],
        vec![("x", Box::new(move |_, _| nat))],
        vec![("x", Box::new(move |_, _| nat))],
        vec![("x", Box::new(move |_, _| nat))],
        vec![(p.cons, 2, 0), (p.cons, 2, 0)]
        vec![clause(
        vec![clause(
        vec![clause(
        vec![clause(
        vec![clause(
        vec![clause(
        vec![clause(
        vec![clause(0, patterns, vec![call(0, args)])],
        vec![E, E, E],
        vec![E, E],
        vec![E, E],
        vec![E, E],
        vec![E, E],
        vec![E, E],
        vec![E; 2],
        vec![E; 2],
        vec![E; 2],
        vec![E; 2],
        vec![E; 2],
        vec![E; 2],
        vec![E; 3],
        vec![E; 3],
        vec![E; 3],
        vec![E; 3],
        vec![E; 3],
        vec![E; 3],
        vec![E; 4],
        vec![E; n as usize + 1],
        vec![E],
        vec![E],
        vec![E],
        vec![I, I, E],
        was: was.var,
        was_ty: Some(was.ty),
        Why::NotData { x: Some(x), .. } if x.var == y
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } = crate::judge::type_head_or_none(&mut p.m, at_k)
        } = why
        } else {
        })
        })
        })
        }));
        }),
        }),
        }),
        }),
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
        }]
        }],
        }],
        }],
        }],
        }],
     {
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
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (f, a_var)
    (nodes, [k, a, b1, u, h])
    (st, pooled)
    (ty, north, south, merid)
    )
    )
    )
    )
    ) -> Ask<Rc<Term>> {
    ) -> Ask<Rc<Term>> {
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    ));
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    );
    // "All of Δ₁ that ps allows" would be b at an open F, and a , b at F := λ _. ℕ.
    // (11.8, 5's `refl` holds what a call has at n to the part's own index)
    // 11.3, 3.  f : (b : ℕ) → T b → ℕ ; f zero zero = … ; f zero (suc n) = f zero n ; f (suc b) y = …
    // `f m (suc n)` is left, stands beneath suc's hypothesis, and does not repeat at column 1
    // a binder of Δ whose print is `name`
    // a later node above has served it
    // and the refusal at a leaf tells it, in the second run
    // as E4l, with n before the reach: the call's k is held against n's present value, suc (suc k)
    // as E4l, with the reach's entry at the place column 1 · suc.0: the call's value there must be a suc
    // At a tree node on the case's own field a, an earlier entry, the later n is not taken, though
    // at an open F the index x starts the reach, and z is inside it
    // at column 1, of Σ, the first call writes the pattern again, and so does the third
    // at F := ⊤ the reach is empty: the one exception (1.4)
    // At the root N splits b; y is a candidate by the call, and `T b` has no head form.
    // at the split of k, with m not yet split: the call is in S⁺(N)
    // beneath `merid`, so it is not defined there. Were it read there, a would be named, and with the cube
    // between a and n the node would be refused (ReachNotMovable).
    // by the pool it is a candidate; nor at a leaf or an opening.
    // D (k : ℕ) : (Fin k → ⊤) → Type 0 ; d1 : (g' g'' : Fin k → ⊤) → D k g' → D k g''.   Γ = h : (k : ℕ) → Fin k → ⊤
    // D (p : ℕ) : ℕ → Type ; d1 : (k : ℕ) → D p k → D p (suc k) ; f a (d1 k r) = f _ r at D a a
    // D (x : ℕ) : Type ; dz : D x ; ds : D x → D x
    // D : ℕ → Type 0 ; dd2 dd3 : (k : ℕ) → D k.   f : (y : ℕ) → D (suc y) → ℕ → ℕ
    // E4l at A := ℕ
    // f (cons m a (cons k b u)) = f (cons _ b u) : descends ; = f (cons _ _ _) : repeats
    // f (vcons a (vcons b u)) = f (vcons b u)   and   f (vcons a (vcons {m} b u)) = f (vcons b u)
    // f : (n : ℕ) (e : Pre) (y : Fin n) → ℕ ; the index names n, so e stands from e₀ to y
    // f : (n : ℕ) (y : Fin n) (e : Fin n → Pre) → ℕ ;  f n (fs k i) e = f _ i …
    // f k g (d1 g' g'' r) = f k _ r   at (k : ℕ) (g : Fin k → ⊤) (y : D k t) → ℕ,   t being g, or h k
    // f m (suc n) ↝ k ;  f (suc m) n ↝ h (suc m)
    // f north (cons a l) = f north l ; f south (cons l a) = f south l.
    // f north (suc m) (suc k) = f north (suc m) k, the one clause, over x , m , k. In a case of the split of x
    // f north (suc n) = f north n ; f south (cons m a l) = f south l.
    // f north (suc n) b = f north n b ; f south y true = zero ; f south y false = zero.
    // f north (w (suc n)) = f north (w n) ; f (merid a) (w (suc n)) = f (merid a) (w n)
    // f x (ds v) = f x v ; f zero dz = zero ; f (suc m) dz = f m dz
    // f x z (w1 t r) (cons m a u) = f x _ r u   at (x : F) (z : ℕ) (y : W F x) (v : Vec ℕ z) → ℕ
    // f y (dd2 _) (suc m) = … f ‹other› (dd3 ‹other›) m …
    // f zero (suc n) = zero ; f (suc m) (suc n) = f (suc m) n, in the case `zero` of a split of x that
    // field, does neither. Read so, it would bar y in north.
    // g : (x : ℕ) → Fin (k x) → ℕ, k in Γ
    // g q (pr m b) (suc (suc n)) = g q q n.
    // In merid's case, at the split of n: a , n. The neighbor's call writes `north` where a's place lies
    // in north's own case, at the split of y, it is taken
    // In south's case N splits b, which is later; by the pool y is a candidate; south's own clauses never
    // instance, against Law 2. So it is not taken, whatever y's type is.
    // is not in S⁺(N); beneath `suc` it is. Once a later node above has served it, it is out of the pool.
    // is taken to stand at a higher inductive type: v stands after x's place.
    // k := λ _. zero: the index lives before all of Δ, and nothing is generalized
    // k := λ z. z: the index IS x
    // L (A : Type 0) : Type 0 ; lc : A → L A → L A.   f : (a b : ℕ) → L (F a) → ℕ ; f a b (lc x t) = f a (suc b) t
    // L = nil | cons A (L A) ; M = nil | cons (M A) A, the names overloaded.
    // late (suc n) (suc m) = … late ‹other› m …
    // late's shape: the tree splits column 1, the call descends at column 2
    // n , h , x° ⊢ ℕ
    // one yes for each parameter of Vec (11.5, premise 1)
    // P = pr : ℕ → Bool → P.  g q (pr m b) zero = … ; g q (pr m b) (suc zero) = … ;
    // S = north | merid ℕ (standing for Susp ℕ; the model has no dimension) ; W = e | w ℕ.
    // signatures convert: the value is not read (11.5, 1a; 2.3), and the reach is empty at both.
    // South's clause writes `cons`, which may be L's; by L's declaration its call, at the first
    // t (merid (suc m)) n = t (merid m) (suc n) ; t north (suc n) = t north n.
    // T : Type ; leaf : T ; node : {l : T} (k : ℕ) (r : T) → T.   f (node {l = x} k r) = f x + f r
    // the call gives `suc k` for n, and u : Vec A k
    // the call is pooled. Beneath a split of m that has taken `zero`, the call, whose clause writes `suc` there,
    // The first is for a node on merid's own field. It does neither at n; in the pool it would bar n in north.
    // The index's TYPE names k, so step 1 says no. The type has one element, so g ≡ h k, and the two
    // the inner node: ind x° at n , h , x° ; in suc: m , k.
    // The node is rec on column 2, with column 1 for its reach.
    // The node is rec on column 3, two steps down, with column 2 for its reach; column 1 repeats.
    // The node is rec on column 3, with y and d for its reach.
    // the outer node: ind x₂ at x₁ , x₂, reach x₁ ; in suc: n , h , x°.
    // the path splits m, and takes `zero` or `suc`
    // the record of N₀, the split of x, at the root; then merid's case after the split of v: a , n
    // touch y. Taken there, a type of y's that is blocked on Γ would pass it over at the base and not at an
    // V (A : Type 0) : ℕ → Type 0 ; vcons : {n : ℕ} → A → V A n → V A (suc n)
    // W (F : Type 0) : F → Type 0 ; w1 : (t : F) → W F t → W F t
    // y's type is given as it stands in north's case, ℕ; south's clause writes `cons` at y's place.
    // y's type is given as it stands in north's case: y : L.
    /// 11.8, 2 and 4, as [`takes`] tells it. `f (suc m) n` is served by the root's node on the second column, whose reach is the first: what the call has there goes into the
    /// `length {A} {n} (cons m x xs) = suc (length xs)`: n stands in the reach, and its value goes into the served term; but it stands there as the index of the vector's type, and 11.8, 5's
    /// `refl` holds what the call has there to the part's own index. So it is taken, and not by the call's choice.
    /// A call in a body: served aside, as the elaborator does it.
    /// A call of member `of`.
    /// L (A : Type 0) : Type 0 ; ln ; lc : A → L A → L A
    /// term. `f m (suc n)` is served by the node beneath, on the reach's copy, which binds nothing again: both its arguments are compared, and dropped.
    /// The bodies of E4l.
    /// The model tells a clause's body by its ClauseId alone, so a block's clauses are numbered through.
    ];
    ];
    alive.constrain(slot, c(suc, vec![v(1)]), at_n);
    args.push(rv(n + 1));
    args: &[Typed<Val>],
    assert!(
    assert!(at.reach.is_empty());
    assert!(at.reach.is_empty());
    assert!(at.reach.is_empty());
    assert!(at.reach.is_empty());
    assert!(at.reach.is_empty(), "as by the case's own call");
    assert!(at.reach.is_empty(), "the case's own call repeats at a");
    assert!(at.serves[0].repeats.is_empty());
    assert!(depth == 2 && closed_by == ClosedBy::PathConstructor);
    assert!(entry.var == key(&st, 1));
    assert!(entry.var == key(&st, 2));
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(matches!(
    assert!(path.index == 0 && path.path.is_empty());
    assert!(place.column == 0 && blank);
    assert!(place.column == 1 && steps.len() == 2 && applied == 0);
    assert!(serve(&mut p.m, &nodes, &text, &args, &[]).is_err());
    assert!(wanted == suc && path.column == 0 && path.path.is_empty());
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(
    assert_eq!(at.parameters.len(), 1);
    assert_eq!(at.pinned, vec![key(&st, 1)]);
    assert_eq!(at.reach, vec![key(&st, 0), key(&st, 1)]);
    assert_eq!(at.reach, vec![key(&st, 0)]);
    assert_eq!(at.reach, vec![key(&st, 0)]);
    assert_eq!(at.reach, vec![key(&st, 0)]);
    assert_eq!(at.reach, vec![key(&st, 1)]);
    assert_eq!(at.reach, vec![key(&st, 1)], "n, and not A");
    assert_eq!(at.serves[0].repeats, vec![0]);
    assert_eq!(at.serves[0].repeats, vec![1]);
    assert_eq!(at.serves[1].repeats, vec![0]);
    assert_eq!(base, (2, Some(1), vec![0], vec![(0, 2)]));
    assert_eq!(base, shape(&instance, &st));
    assert_eq!(base, shape(&instance, &st));
    assert_eq!(base.2, vec![1], "b alone, at both");
    assert_eq!(calls_of(&at.serves), vec![0, 1]);
    assert_eq!(calls_of(&at.serves), vec![0, 2]);
    assert_eq!(calls_of(&at.serves), vec![0]);
    assert_eq!(calls_of(&at.serves), vec![0]);
    assert_eq!(calls_of(&at.serves), vec![0]);
    assert_eq!(calls_of(&at.serves), vec![0]);
    assert_eq!(calls_of(&at.serves), vec![0]);
    assert_eq!(calls_of(&at.serves), vec![1]);
    assert_eq!(calls_of(&at.serves), vec![1]);
    assert_eq!(does(&mut p, 0), Descent::Descends);
    assert_eq!(does(&mut p, 1), Descent::Repeats);
    assert_eq!(does(&mut p, 2), Descent::Descends);
    assert_eq!(parameter, 0);
    assert_eq!(position, 0);
    assert_eq!(shape(&found, &st), (2, Some(1), vec![0], vec![(0, 1)]));
    assert_eq!(shape(&found, &st), (2, Some(2), vec![0, 1], vec![(0, 1)]));
    assert_eq!(shape(&found, &st), (2, Some(2), vec![1], vec![(0, 2)]));
    assert_eq!(steps_of(&at.serves[0]), vec![(node, 0, 0)]);
    assert_eq!(steps_of(&at.serves[0]), vec![(p.suc, 0, 0)]);
    assert_eq!(steps_of(&at.serves[1]), vec![(node, 2, 1)]);
    assert_eq!(y, key(&st, 1));
    before: Vec<(&str, Box<dyn Fn(&mut Prelude, &[Val]) -> Val>)>,
    binders.push((
    binders: Vec<(&str, Box<dyn Fn(&mut Prelude, &[Val]) -> Val>)>,
    Body, Call, CallArg, CallId, Clause, ClauseId, Form, Function, FunctionId, Named, Pat,
    Bound::fresh(&mut p.m, ty, Hint::Binder(cod))
    Call {
    call: &Call<M>,
    CallArg::Con {
    CallArg::Variable(PatVar(n), 0)
    Carried, ColumnThen, Down, Entry, NodeKind, NodeRecord, Nodes, Part, Parts, Present, Recursion,
    Clause {
    column: usize,
    ColumnThen {
    e4l_over(p).0
    else {
    else {
    else {
    Entry::Variable(Variable {
    f.ty =
    f.ty =
    f.ty =
    f.ty =
    f.ty =
    f: &Function<M>,
    fn a_block_with_no_call_and_a_member_with_no_eligible_column_is_refused_and_an_empty_block_is_empty()
    fn a_call_that_hands_another_type_to_a_parameter_column_is_refused() {
    fn a_parameter_at_a_type_with_one_element_is_fixed_however_it_is_spelled() {
    fn a_parameter_column_at_two_positions_and_a_reach_four_clauses_by_refl() {
    fn a_parameter_column_that_a_later_arguments_index_names_is_solved_beneath_the_step() {
    fn a_parameter_column_whose_declared_type_names_a_position_of_kind_a_stands_at_its_witness() {
    fn a_siblings_call_that_descends_nowhere_refuses_the_block() {
    fn an_argument_that_is_handed_on_is_generalized_the_smallest_pair() {
    fn at(p: &mut Prelude, f: Val, args: &[Val]) -> Val {
    fn at(p: &mut Prelude, f: Val, args: &[Val]) -> Val {
    fn call_of(of: u32, id: u32, args: Vec<CallArg<M>>) -> Call<M> {
    fn compiled(p: &mut Prelude, block: &[Function<M>]) -> Vec<Val> {
    fn compiled(p: &mut Prelude, f: &Function<M>) -> Val {
    fn e4l_bodies(p: &mut Prelude, f: &Function<M>) {
    fn e4l_four_clauses_by_refl() {
    fn even_and_odd_four_clauses_by_refl() {
    fn holds(p: &mut Prelude, a: Val, b: Val, ty: Val) -> bool {
    fn holds(p: &mut Prelude, a: Val, b: Val, ty: Val) -> bool {
    fn law_2_e4l_at_an_instance_the_term_is_the_bases_at_the_instance() {
    fn length_two_clauses_by_refl() {
    fn list(p: &mut Prelude) -> (crate::model::SortId, ConId, ConId) {
    fn member(id: u32, ty: Val, binders: Vec<Plicity>, clauses: Vec<Clause<M>>) -> Function<M> {
    fn n2l_three_clauses_by_refl() {
    fn name(leaf: &Leaf<M>, n: u32) -> Typed<Val> {
    fn name(leaf: &Leaf<M>, n: u32) -> Typed<Val> {
    fn serve_in(
    fn serve_in(
    fn the_one_exception_the_verdict_falls_at_a_call_that_leaves_a_varying_argument_unwritten() {
    fn two_rec_nodes_at_one_tree_node_six_clauses_by_refl() {
    fn what_a_served_term_takes_of_the_calls_own_arguments() {
    fn what_the_indices_name_is_not_taken_by_the_calls_choice() {
    for (name, ty) in binders {
    for (taken, is_there) in [(zero, false), (suc, true)] {
    for named in [false, true] {
    for own_variable in [Some(a.var), None] {
    for second_run in [false, true] {
    for spelled_by_h in [false, true] {
    Function {
    function(
    function(
    function(
    function(
    index: Box<dyn Fn(&mut Prelude, &[Val]) -> Val>,
    let (_, a) = p.m.outer("a", nat);
    let (_, a) = p.m.outer("A", p.type0);
    let (_, a_ty) = p.m.outer("A", p.type0);
    let (_, a_ty) = p.m.outer("A", p.type0);
    let (_, h) = p.m.outer("h", h_ty);
    let (_, k) = p.m.outer("k", endo);
    let (_, k) = p.m.outer("k", endo);
    let (_, k) = p.m.outer("k", p.nat);
    let (_, n) = p.m.outer("n", nat);
    let (a, _) = p.m.generic("a", nat);
    let (a, _) = p.m.generic("a", nat);
    let (a, _) = p.m.generic("a", p.nat);
    let (a, _) = p.m.generic("a", p.nat);
    let (a_var, a) = p.m.outer("A", p.type0);
    let (b, _) = p.m.generic("b", p.bool_ty);
    let (b, y) = (key(&st, 0), key(&st, 1));
    let (cons, nat) = (p.cons, p.nat);
    let (cons, nil, nat, type0) = (p.cons, p.nil, p.nat, p.type0);
    let (constant, identity) = (p.m.lam_value(z, zero), p.m.lam_value(z, z_value));
    let (f_var, f_value) = p.m.outer("F", family);
    let (f_var, f_value) = p.m.outer("F", p.type0);
    let (fin, fs, nat) = (p.fin, p.fs, p.nat);
    let (g1, g1_value) = p.m.generic("g'", at_k);
    let (g2, g2_value) = p.m.generic("g''", at_k);
    let (h, _) = p.m.generic("h", p.type0);
    let (hk, hk_value) = p.m.generic("k", nat);
    let (index, _) = p.m.generic("i", at_k);
    let (index, _) = p.m.generic("i", p.nat);
    let (index, _) = p.m.generic("i", p.nat);
    let (index, _) = p.m.generic("i", p.nat);
    let (index, _) = p.m.generic("i", param_value);
    let (k, _) = p.m.generic("k", p.nat);
    let (k, _) = p.m.generic("k", p.nat);
    let (k, _) = p.m.generic("k", p.nat);
    let (k, k_value) = p.m.generic("k", p.nat);
    let (k, k_value) = p.m.generic("k", p.nat);
    let (k, k_value) = p.m.generic("k", p.nat);
    let (k_var, k) = p.m.outer("k", endo);
    let (l, _) = p.m.generic("l", t_ty);
    let (m, _) = p.m.generic("m", p.nat);
    let (mut f, a) = e4l_over(&mut p);
    let (mut nodes, [k, _, _, u, _]) = e4l_leaf(&mut p);
    let (mut nodes, [k, _, _, u, _]) = e4l_leaf(&mut p);
    let (mut vars, mut values) = (Vec::new(), Vec::new());
    let (n, n_value) = p.m.generic("n", p.nat);
    let (nat, bool_ty) = (p.nat, p.bool_ty);
    let (nat, bool_ty, suc, tt, ff) = (p.nat, p.bool_ty, p.suc, p.tt, p.ff);
    let (nat, cons) = (p.nat, p.cons);
    let (nat, fin, fs) = (p.nat, p.fin, p.fs);
    let (nat, suc) = (p.nat, p.suc);
    let (nat, suc) = (p.nat, p.suc);
    let (nat, suc) = (p.nat, p.suc);
    let (nat, suc, cons) = (p.nat, p.suc, p.cons);
    let (nat, top, fin) = (p.nat, p.top, p.fin);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let (nat, zero, suc) = (p.nat, p.zero, p.suc);
    let (nil, cons, tt, ff, nat, bool_ty) = (p.nil, p.cons, p.tt, p.ff, p.nat, p.bool_ty);
    let (nodes, [_, _, _, u, _]) = e4l_leaf(&mut p);
    let (nodes, [k, _, _, u, _]) = e4l_leaf(&mut p);
    let (nodes, [k, _, _, u, _]) = e4l_leaf(&mut p);
    let (param, k) = p.m.generic("k", nat);
    let (param, param_value) = p.m.generic("A", p.type0);
    let (param, param_value) = p.m.generic("A", p.type0);
    let (param, param_value) = p.m.generic("F", p.type0);
    let (param, param_value) = p.m.generic("p", p.nat);
    let (place, steps, applied) = descends_at(&nodes, CallId(0)).unwrap();
    let (r, _) = p.m.generic("r", d_g1);
    let (r, _) = p.m.generic("r", d_k);
    let (r, _) = p.m.generic("r", d_x);
    let (r, _) = p.m.generic("r", t_ty);
    let (r, _) = p.m.generic("r", w_t);
    let (st, mut pooled) = beneath_a_split_of_column_1(&mut p, &f);
    let (st, mut pooled) = beneath_a_split_of_column_1(&mut p, &f);
    let (st, mut pooled) = beneath_a_split_of_column_1(&mut p, &f);
    let (st, pooled) = beneath_a_split_of_column_1(&mut p, &f);
    let (suc_n, suc_m) = (p.suc_value(n.value), p.suc_value(m.value));
    let (t, _) = p.m.generic("t", l_a);
    let (t, _) = p.m.generic("t", l_ty);
    let (t, _) = p.m.generic("t", m_ty);
    let (t, t_value) = p.m.generic("t", param_value);
    let (ty_x, north, _, merid) = three_cases(&mut p);
    let (ty_x, north, south, _) = three_cases(&mut p);
    let (ty_x, north, south, _) = three_cases(&mut p);
    let (ty_x, north, south, _) = three_cases(&mut p);
    let (x, _) = p.m.generic("x", p.nat);
    let (x, _) = p.m.generic("x", param_value);
    let (x, _) = p.m.generic("x", param_value);
    let (x, _) = p.m.generic(name, ty);
    let (x, x_value) = p.m.generic("x", p.nat);
    let (xs, _) = p.m.generic("xs", tail);
    let (z, _) = p.m.generic("z", nat);
    let (z, z_value) = p.m.generic("z", nat);
    let (zero, suc, nat) = (p.zero, p.suc, p.nat);
    let (zero, suc, nat) = (p.zero, p.suc, p.nat);
    let (zero, suc, nat) = (p.zero, p.suc, p.nat);
    let a = Bound::fresh(&mut p.m, nat, Hint::Nothing);
    let a = fresh(p, "a", a_ty);
    let alive = at_the_root(&st, &f);
    let alive = at_the_root(st, f);
    let alive: Vec<Alive<M>> = (at_the_root(&st, &f).into_iter())
    let alive: Vec<Alive<M>> = (at_the_root(&st, &f).into_iter())
    let alive: Vec<Alive<M>> = (at_the_root(&st, &f).into_iter())
    let alive: Vec<Alive<M>> = [1, 2]
    let alone = only(&[]);
    let arg = if one_deep {
    let args = [k.typed(), u.typed(), typed(ff, p.bool_ty)];
    let args = [k.typed(), u.typed(), typed(ff, p.bool_ty)];
    let args = [k.typed(), u.typed(), typed(ff, p.bool_ty)];
    let args = [m.typed(), typed(suc_n, nat)];
    let args = [typed(meta, p.nat), u.typed(), typed(ff, p.bool_ty)];
    let args = [typed(suc_k, p.nat), u.typed(), typed(ff, p.bool_ty)];
    let args = [typed(suc_m, nat), n.typed()];
    let at_a = PatPlace::column(0).then(PatStep::Con(merid, 0));
    let at_k = to_top(&mut p, k);
    let at_m = PatPlace::column(0).then(PatStep::Con(p.suc, 0));
    let at_n = PatPlace::column(1).then(PatStep::Con(p.suc, 0));
    let at_n = PatPlace::column(1).then(PatStep::Con(p.suc, 0));
    let at_n = PatPlace::column(1).then(PatStep::Con(w, 0));
    let at_suc = p.m.lam(h, nat.clone());
    let at_suc = p.m.lam(k, at_suc);
    let b = fresh(p, "b", bool_ty);
    let b = key(&st, 1);
    let b1 = fresh(p, "b'", a_ty);
    let base = placed(&mut p, &f, &st, 2, &all(&f)).ok().unwrap();
    let base = placed(&mut p, &f, &st, 2, &all(&f)).ok().unwrap();
    let base = shape(&base, &st);
    let base = shape(&base, &st);
    let blank = || CallArg::Blank;
    let blank = || Pat::blank(Span(0));
    let calls = &f.clauses[2].calls;
    let cod = p.nat;
    let cod = to_top(&mut p, hk_value);
    let column_1 = st.label.add(row(x));
    let column_2 = st.label.add(SlotRow {
    let cons_l =
    let cons_m =
    let constant = p.m.lam_value(z, nat);
    let crate::sem::TypeHead::Pi { cod, .. } = crate::judge::type_head_or_none(&mut p.m, pi)
    let d = p.m.declare_data("D", 0, vec![], vec![index]);
    let d = p.m.declare_data("D", 0, vec![param], vec![index]);
    let d = p.m.declare_data("D", 0, vec![param], vec![index]);
    let d = p.m.declare_data("D", 0, vec![x], vec![]);
    let d1 =
    let d1 = p.m.declare_con(d, "d1", fields, vec![g2_value]);
    let d_g1 = p.m.data_value(d, vec![k], vec![g1_value]);
    let d_k = p.m.data_value(d, vec![param_value], vec![k_value]);
    let d_x = p.m.data_value(d, vec![x_value], vec![]);
    let dd2 = p.m.declare_con(d, "dd2", vec![(k, false)], vec![k_value]);
    let dd3 = p.m.declare_con(d, "dd3", vec![(k, false)], vec![k_value]);
    let does = |p: &mut Prelude, id: u32| {
    let down = Down {
    let down = Down {
    let ds = p.m.declare_con(d, "ds", vec![(r, false)], vec![]);
    let dz = p.m.declare_con(d, "dz", vec![], vec![]);
    let endo = p.m.arrow(nat, nat);
    let endo = p.m.arrow(nat, nat);
    let endo = p.m.arrow(nat, nat);
    let Err(Ended::Refused(failed)) = place(&mut p.m, &f, &st, Some(b), &alive, &all(&f)) else {
    let Err(Why::CallDiffers { place, blank, .. }) = served(&mut p, &nodes, &text, &args) else {
    let Err(Why::CallHasNoHead { wanted, path, .. }) = served(&mut p, &nodes, &text, &args) else {
    let Err(Why::CallsEquationFails { position, .. }) = served(&mut p, &nodes, &text, &args) else {
    let Err(Why::IndexLeaf { path, .. }) = placed(&mut p, &f, &st, 1, &all(&f)) else {
    let Err(Why::NoBelow {
    let Err(Why::ParametersInTheReach { parameter, .. }) = placed(&mut p, &f, &st, 1, &all(&f))
    let Err(Why::ReachNotMovable { entry, .. }) = placed(&mut p, &f, &st, 2, &all(&f)) else {
    let Err(Why::StaysOver { entry, .. }) = placed(&mut p, &f, &st, 1, &all(&f)) else {
    let f = e4l(&mut p);
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = function(
    let f = length(&mut p);
    let f = n2l(&mut p);
    let f = n2l(&mut p);
    let f = n2l(&mut p);
    let f = n2l(&mut p);
    let f = on_fin(
    let f = on_fin(
    let f = on_fin(
    let f = on_fin(
    let f = two_deep(&mut p, false);
    let f = two_deep(&mut p, true);
    let family = p.m.arrow(nat, p.type0);
    let ff = p.m.con_value(p.ff, vec![]);
    let ff = p.m.con_value(p.ff, vec![]);
    let ff = p.m.con_value(p.ff, vec![]);
    let ff = p.m.con_value(p.ff, vec![]);
    let ff = p.m.con_value(p.ff, vec![]);
    let ff = p.m.con_value(p.ff, vec![]);
    let fields = vec![(g1, false), (g2, false), (r, false)];
    let fields = vec![(n, true), (x, false), (xs, false)];
    let found = placed(&mut p, &f, &st, 0, &all(&f)).ok().unwrap();
    let found = placed(&mut p, &f, &st, 1, &all(&f)).ok().unwrap();
    let found = placed(&mut p, &f, &st, 1, &all(&f)).ok().unwrap();
    let h = Bound::fresh(&mut p.m, to_nat, Hint::Nothing);
    let h = fresh(&mut p, "h", to_nat);
    let h = fresh(p, "H", top);
    let h_ty = p.m.pi_value(hk, cod);
    let head = crate::sem::ElimHead {
    let in_case = |ids: &[u32]| -> Vec<Alive<M>> {
    let inner = NodeRecord {
    let inner = p.m.con_value(p.cons, vec![k.value, b1.value, u.value]);
    let inner = st.label.add(row(n));
    let instance = placed(&mut p, &f, &st, 2, &all(&f)).ok().unwrap();
    let instance = placed(&mut p, &f, &st, 2, &all(&f)).ok().unwrap();
    let k = fresh(&mut p, "k", nat);
    let k = fresh(p, "k", nat);
    let l = p.m.declare_data("L", 0, vec![], vec![]);
    let l_a = p.m.data_value(list, vec![param_value], vec![]);
    let l_ty = p.m.data_value(l, vec![], vec![]);
    let lc =
    let list = p.m.declare_data("L", 0, vec![param], vec![]);
    let m = fresh(&mut p, "m", nat);
    let m_sort = p.m.declare_data("M", 0, vec![], vec![]);
    let m_ty = p.m.data_value(m_sort, vec![], vec![]);
    let merid = p.m.declare_con(sort, "merid", vec![(a, false)], vec![]);
    let merid = p.m.declare_con(susp, "merid", vec![(a, false)], vec![]);
    let meta = p.m.meta(crate::model::MetaId(0));
    let mut alive = Alive::new(ClauseId(1));
    let mut args = vec![CallArg::Blank; n as usize];
    let mut binders = before;
    let mut f = function(
    let mut f = function(
    let mut f = on_fin(
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut p = Prelude::new();
    let mut patterns: Vec<Pat<M>> = (0..n).map(v).collect();
    let mut served_above = record(&st, 1);
    let mut st = root(&mut p, &f);
    let mut st = root(&mut p, &f);
    let mut st = root(&mut p, &f);
    let mut st = root(&mut p, &f);
    let mut st = root(p, f);
    let mut st = State::empty(Form::Clauses, p.nat);
    let n = before.len() as u32;
    let n = Bound::fresh(&mut p.m, nat, Hint::Nothing);
    let n = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
    let n = fresh(&mut p, "n", nat);
    let n = fresh(p, "n", nat);
    let n = key(&st, 0);
    let n0 = record(&st, 0);
    let nat = p.m.quote(p.nat).unwrap_or_else(|_| panic!("a stop"));
    let nat = p.nat;
    let nat = p.nat;
    let nat = p.nat;
    let nat = p.nat;
    let nat = p.nat;
    let nat = p.nat;
    let nat = p.nat;
    let nat = p.nat;
    let nat = p.nat;
    let nat = p.nat;
    let node =
    let node = crate::state::NodeId(0);
    let nodes = Nodes {
    let nodes = Nodes {
    let north = p.m.declare_con(sort, "north", vec![], vec![]);
    let north = p.m.declare_con(susp, "north", vec![], vec![]);
    let north = p.m.declare_con(two, "north", vec![], vec![]);
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(n), &alive, &pooled) else {
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(n.var), &[alive.clone()], &own) else {
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(n.var), &[alive], &pooled) else {
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(x.var), &alive, &only(&[1])) else {
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(y), &alive, &pooled) else {
    let Ok(Placed::Ind(at)) = place(&mut p.m, &f, &st, Some(y), &alive, &pooled) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 0, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 0, &pooled) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 1, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 1, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 1, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 1, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 1, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
    let Ok(Placed::Ind(at)) = placed(&mut p, &f, &st, 2, &all(&f)) else {
    let Ok(Placed::Rec { y, at }) = placed(&mut p, &f, &st, 2, &all(&f)) else {
    let open = f.ty;
    let outer = NodeRecord {
    let outer = p.m.con_value(p.cons, vec![suc_k, a.value, inner]);
    let outer_ty = p.vec_ty(a_ty, suc_suc_k);
    let overloaded = |fields: Vec<Pat<M>>| Pat::Con {
    let own = only(&[1]);
    let pair = p.m.declare_data("P", 0, vec![], vec![]);
    let pair_ty = p.m.data_value(pair, vec![], vec![]);
    let pattern = Pat::Con {
    let pattern = || c(cons, vec![v(0), v(1), c(cons, vec![v(2), v(3), v(4)])]);
    let pi = p.m.pi_value(x, cod);
    let place = PatPlace::column(0).then(PatStep::Con(p.suc, 0));
    let pooled = Unserved {
    let pooled = Unserved {
    let pooled = Unserved {
    let pooled = Unserved {
    let positions = |at: &crate::deriv::NodeAt<M>| {
    let pr =
    let record = NodeRecord {
    let record = |st: &State<M>, in_hand: usize| NodeRecord {
    let scrutinee = p.m.quote(b).unwrap_or_else(|_| panic!("a stop"));
    let second = || c(pr, vec![v(1), v(2)]);
    let serves = |id: u32| Served {
    let slot = st.label.add(row(n));
    let sort = p.m.declare_data("S", 0, vec![], vec![]);
    let south = p.m.declare_con(sort, "south", vec![], vec![]);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let st = root(&mut p, &f);
    let suc = p.suc;
    let suc_k = p.suc_value(k.value);
    let suc_k = p.suc_value(k.value);
    let suc_k = p.suc_value(k_value);
    let suc_n = p.suc_value(n.value);
    let suc_n = p.suc_value(n_value);
    let suc_suc_k = p.suc_value(suc_k);
    let susp = p.m.declare_data("S", 0, vec![], vec![]);
    let susp_ty = p.m.data_value(susp, vec![], vec![]);
    let t = p.m.declare_data("T", 0, vec![], vec![]);
    let t_ty = p.m.data_value(t, vec![], vec![]);
    let tail = p.m.data_value(vec, vec![param_value], vec![n_value]);
    let telescope = crate::split::telescope(&st, 0, &[]);
    let telescope = crate::split::telescope(&st, 0, &[]);
    let telescope = crate::split::telescope(&st, 0, &[]);
    let telescope = crate::split::telescope(&st, 0, &[]);
    let term = p.m.elim(&head, vec![nat, at_suc], Vec::new(), scrutinee);
    let text = call(0, vec![CallArg::Blank, rv(5), rc(p.ff, vec![])]);
    let text = call(0, vec![CallArg::Other, rv(5), rc(p.ff, vec![])]);
    let text = call(0, vec![CallArg::Other, rv(5), rc(p.ff, vec![])]);
    let text = call(0, vec![CallArg::Other, rv(5), rc(p.ff, vec![])]);
    let text = call(0, vec![rv(3), rv(5), rc(p.ff, vec![])]);
    let to_nat = p.m.arrow(nat, nat);
    let to_nat = p.m.arrow(p.nat, p.nat);
    let to_top = move |p: &mut Prelude, k: Val| {
    let top = p.top;
    let two = p.m.declare_data("S", 0, vec![], vec![]);
    let two_ty = p.m.data_value(two, vec![], vec![]);
    let ty = p.m.data_value(sort, vec![], vec![]);
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(
    let ty = pi(&mut p, vec![("t", Box::new(move |_, _| t_ty))], nat);
    let ty = pi(p, binders, nat);
    let ty = pi(p, vec![("x", Box::new(move |_, _| nat))], nat);
    let u = fresh(p, "u", vec_k);
    let universe = p.m.quote(p.type0).unwrap_or_else(|_| panic!("a stop"));
    let v = fresh(p, "v", vec_n);
    let vcons = p.m.declare_con(vec, "vcons", fields, vec![suc_n]);
    let vec = p.m.declare_data("V", 0, vec![param], vec![index]);
    let vec_k = p.vec_ty(a_ty, k.value);
    let vec_n = p.vec_ty(a_ty, n.value);
    let w = p.m.declare_con(wrap, "w", vec![(k, false)], vec![]);
    let w = p.m.declare_data("W", 0, vec![param], vec![index]);
    let w1 =
    let w_t = p.m.data_value(w, vec![param_value], vec![t_value]);
    let wrap = p.m.declare_data("W", 0, vec![], vec![]);
    let wrap_ty = p.m.data_value(wrap, vec![], vec![]);
    let x = Bound::fresh(&mut p.m, p.nat, Hint::Nothing);
    let x = fresh(&mut p, "x°", nat);
    let x1 = fresh(&mut p, "x₁", nat);
    let x2 = fresh(&mut p, "x₂", nat);
    let y = key(&st, 0);
    let y = key(&st, 0);
    let y = key(&st, 0);
    let z = || c(zero, vec![]);
    let zero = p.zero_value();
    match place(&mut p.m, f, st, Some(key(st, column)), &alive, s) {
    match placed {
    match serve(&mut p.m, nodes, call, args, &[]) {
    match State::initial(&mut p.m, Form::Clauses, f) {
    nodes: &Nodes<M>,
    p.m.close_below(p.nat_sort, ClosedBy::PathConstructor);
    p.m.close_below(p.nat_sort, ClosedBy::PathConstructor);
    p.m.declare_con(t, "leaf", vec![], vec![]);
    p.m.eval(&term).unwrap_or_else(|_| panic!("a stop"))
    p: &mut Prelude,
    p: &mut Prelude,
    p: &mut Prelude,
    p: &mut Prelude,
    Pat::Con {
    Pat::Variable {
    PatPlace, PatStep, PatVar, Plicity, Unserved,
    patterns.push(c(fs, vec![v(n), v(n + 1)]));
    pooled.own = vec![CallId(0)];
    pooled.own = vec![CallId(0)];
    pooled.own = vec![CallId(1)];
    Present {
    Rc::make_mut(&mut nodes.list[0]).telescope[0].part = Part::Before;
    Rc::make_mut(&mut nodes.list[0]).telescope[0].place = Some(place);
    result: Val,
    Role, Served, SlotRow, State, Variable,
    s: &Unserved,
    served
    served_above.kind = NodeKind::Rec(Recursion {
    serves.iter().map(|served| served.call.0).collect()
    SlotRow {
    st.delta = vec![
    st.delta = vec![
    st.delta[i].key()
    st.label.columns = vec![column_1, column_2];
    st.record_node(n0);
    st.record_node(NodeRecord {
    st.record_node(NodeRecord {
    st.record_node(NodeRecord {
    st.record_node(NodeRecord {
    st.record_node(served_above);
    st.take_out(key(&st, 0));
    st.take_out(key(&st, 0));
    st.take_out(key(&st, 0));
    st: &State<M>,
    Typed { value, ty }
    Unserved {
    Unserved {
    use crate::judge;
    use crate::judge;
    use crate::model::{Model, Term};
    use crate::model::{Model, Term};
    use crate::sem::ClosedBy;
    use crate::sem::ClosedBy;
    use crate::sem::{Ask, Leaf};
    use crate::sem::{Ask, Leaf};
    use crate::tree;
    use crate::tree;
    use std::rc::Rc;
    use std::rc::Rc;
    use super::*;
    use super::*;
    vars.into_iter()
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    }) = placed(&mut p, &f, &st, 0, &all(&f))
    });
    });
    });
    });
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
#[test]
#[test]
#[test]
) -> Function<M> {
) -> Result<Placed<M>, Why<M>> {
) -> Result<String, Why<M>> {
) -> Val {
// ---- 11.1, 11.2
// ---- 11.3, 3 and 11.4 at a type with no `Below`
// ---- 11.3: the pool
// ---- 11.5's premises 2 and 3
// ---- 11.5, "Why each part is as it is"
// ---- 11.8
// ---- 11.9: functions declared together
// ---- instance, the base is refused, and so no law is owed
// ---- Law 2, and its one exception (11, "Stability")
// ---- some further functions: the node and the reach at the root
// ---- texts that tell 11.5's reach from rival rules: where a dependence could lapse or begin at an
// ---- the text, written shortly
// ---- whole functions, through the tree: each clause holds by refl of the emitted term
// ---- worked example 1 (N2l)
// ---- worked example 2 (E4l)
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! as it is", what the reading of the indices refuses, the pool (11.3), 11.8's steps, whole functions
//! Prose and test names count columns from 1; the code counts them from 0.
//! Section 11 on the model: the two worked examples (N2l, E4l), the texts of 11.5's "Why each part is
//! through the tree, and functions declared together (11.9).
/// `(x₁ : A₁) … → result`, each type given over the values of the earlier binders.
/// `f : Θ → ℕ` with the one clause `f … (fs k i) = f _ … i` on a last column at `Fin t`.
/// `f x zero = zero ; f zero (suc n) = f zero n ; f (suc m) (suc n) = plus (f m (suc n)) (f (suc m) n)`
/// `f zero = zero ; f (suc zero) = zero ; f (suc (suc n)) = f n`, or with `f (suc n)` for the call.
/// `g n v true = zero ; g n nil false = zero ; g n (cons m a nil) false = zero ;
/// `length {A} {n} (cons m x xs) = suc (length xs)`
/// `T b`, with `T zero = ℕ ; T (suc _) = ℕ`: an eliminator on b.
/// A variable of Δ at a place.
/// E4l's leaf: the node `rec v` at `n , v , b`, and beneath it `k , a , b' , u , H` with
/// E4l, with its A.
/// g n (cons m a (cons k b u)) false = suc (g k u false)`, A in Γ.
/// It gives the state in a case of N₀, the split of x, with x gone and N₀ recorded, and the pool.
/// v = cons (suc k) a (cons k b' u).
/// What `place` says, in positions: the form, y, the reach, and each served call with its steps.
/// x : S (north | south | merid ℕ, standing for a type with a path constructor), then the later columns.
const E: Plicity = Plicity::Explicit;
const I: Plicity = Plicity::Implicit;
fn a_blank_inside_a_constructor_is_whatever_the_pattern_writes_there() {
fn a_call_that_descends_at_its_own_cases_field_is_left_out_of_the_pool() {
fn a_call_that_is_left_beneath_a_case_with_no_hypothesis_is_not_counted() {
fn a_call_that_waits_on_a_metavariable_stops_and_is_not_refused() {
fn a_call_whose_value_lacks_the_paths_constructor_is_refused() {
fn a_call_with_another_constructor_at_a_kept_argument() {
fn a_candidate_that_is_not_the_split_variable_is_passed_over_where_its_type_has_no_below() {
fn a_candidate_whose_type_has_no_head_form_is_refused() {
fn a_column_that_the_node_left_in_place_is_compared() {
fn a_difference_seen_late() {
fn a_later_candidate_wants_a_clause_alive_that_writes_a_constructor_there() {
fn a_neutral_index_over_the_functions_own_argument_is_refused() {
fn a_pooled_call_at_a_constructor_of_another_data_type_is_not_read() {
fn a_pooled_call_at_an_overloaded_name_is_not_read_where_by_ys_type_it_does_neither() {
fn a_refl_that_fails_refuses_the_call() {
fn a_variable_at_an_index_whose_type_gets_one_element_no_longer_counts() {
fn all(f: &Function<M>) -> Unserved {
fn an_entry_after_y_that_stays_and_is_typed_over_the_reach_is_refused() {
fn an_entry_at_a_pretype_in_the_reach_is_refused() {
fn an_implicit_that_the_call_leaves_out_matches_whether_or_not_the_pattern_names_it() {
fn an_index_at_a_type_with_one_element_names_nothing_however_it_is_spelled() {
fn an_index_is_read_down_through_a_constructor() {
fn an_index_over_gamma_names_nothing() {
fn an_index_variable_on_which_ps_depends_too_is_refused_at_premise_1() {
fn an_overloaded_name_is_picked_by_the_type_and_an_implicit_field_goes_by_its_name() {
fn at_a_cases_own_field_the_cases_own_calls_alone_are_read() {
fn at_an_instance_of_gamma_the_search_says_the_same() {
fn at_its_instances_the_neutral_index_is_fixed_or_a_variable() {
fn at_the_split_variable_of_a_type_with_no_below_the_node_is_ind_and_a_deeper_call_is_refused() {
fn beneath_a_pool_a_case_places_the_node_that_its_neighbors_calls_ask_for() {
fn beneath_a_split_of_column_1(p: &mut Prelude, f: &Function<M>) -> (State<M>, Unserved) {
fn c(con: ConId, explicit: Vec<Pat<M>>) -> Pat<M> {
fn call(id: u32, args: Vec<CallArg<M>>) -> Call<M> {
fn calls_of(serves: &[Served<M>]) -> Vec<u32> {
fn clause(id: u32, explicit: Vec<Pat<M>>, calls: Vec<Call<M>>) -> Clause<M> {
fn course_of_values_sibling_neutral() {
fn e4l(p: &mut Prelude) -> Function<M> {
fn e4l_leaf(p: &mut Prelude) -> (Nodes<M>, [Bound<M>; 5]) {
fn e4l_over(p: &mut Prelude) -> (Function<M>, VarId) {
fn e4l_rec_on_a_variable_that_is_not_the_split_variable_with_a_reach() {
fn e4l_the_call_is_h_1_0_k_refl_false() {
fn entry(b: Bound<M>, role: Role<M>, place: Option<PatPlace<M>>) -> Entry<M> {
fn fresh(p: &mut Prelude, name: &str, ty: Val) -> Bound<M> {
fn function(ty: Val, binders: Vec<Plicity>, clauses: Vec<Clause<M>>) -> Function<M> {
fn key(st: &State<M>, i: usize) -> VarId {
fn length(p: &mut Prelude) -> Function<M> {
fn length_the_index_and_not_the_text_tells_the_two_blanks_apart() {
fn n2l(p: &mut Prelude) -> Function<M> {
fn n2l_in_suc_the_inner_node_is_ind_on_the_copy_and_binds_nothing_again() {
fn n2l_the_root_is_ind_on_column_2_and_the_call_that_is_left_starts_the_reach() {
fn n2l_the_three_calls() {
fn on_fin(
fn only(ids: &[u32]) -> Unserved {
fn pi(
fn placed(
fn present(was: Bound<M>, part: Part, place: Option<PatPlace<M>>, now: Typed<Val>) -> Present<M> {
fn rc(con: ConId, explicit: Vec<CallArg<M>>) -> CallArg<M> {
fn root(p: &mut Prelude, f: &Function<M>) -> State<M> {
fn row(b: Bound<M>) -> SlotRow<M> {
fn rv(n: u32) -> CallArg<M> {
fn served(
fn shape(placed: &Placed<M>, st: &State<M>) -> (u8, Option<usize>, Vec<usize>, Vec<(u32, usize)>) {
fn steps_of(served: &Served<M>) -> Vec<(ConId, usize, usize)> {
fn t_at(p: &mut Prelude, b: Val) -> Val {
fn the_later_part_of_the_path_restricts_the_pool_and_a_later_node_takes_out_of_it() {
fn the_reach_does_not_hang_on_what_ps_depends_on() {
fn then(b: Bound<M>) -> ColumnThen<M> {
fn three_cases(p: &mut Prelude) -> (Val, ConId, ConId, ConId) {
fn two_deep(p: &mut Prelude, one_deep: bool) -> Function<M> {
fn typed(value: Val, ty: Val) -> Typed<Val> {
fn v(n: u32) -> Pat<M> {
fn with_no_call_nothing_is_placed() {
mod block {
mod whole {
use crate::model::prelude::Prelude;
use crate::model::{ConId, M, Span, Val, VarId};
use crate::sem::{Bound, Hint, Sem, SortOf, Typed};
use crate::state::{
use crate::text::{
use crate::tree::{Alive, at_the_root};
use crate::why::{Descent, Ended, Why};
use std::rc::Rc;
use super::{Placed, descends_at, left_at_a_leaf, place, serve, takes, takes_by_the_calls_choice};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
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
