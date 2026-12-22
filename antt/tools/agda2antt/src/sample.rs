





























                        "a metavariable that Agda had not solved when it evaluated the term",
                        .to_string()
                        applied = true;
                        format!(" ({a})")
                        format!(" {a}")
                        out.push(' ');
                        out.push_str(&go(&a.value, true, types)?);
                    "agda2antt: sample: the rest of {} is left out: a constructor of one of its argument types is not in the dumps",
                    "Cubical.Data.Sum.Base.inl (Agda.Builtin.Nat.suc Agda.Builtin.Nat.zero)"
                    '_'
                    .collect()
                    .filter_map(|m| m.as_str().map(str::to_string))
                    _ => "something that is neither a constructor nor a numeral",
                    c
                    domain.push(d);
                    format!("({out})")
                    if a.info.visibility == Visibility::Visible {
                    let a = plain_value(d, *v, name)?;
                    let Some(d) = plain(&a.value) else { break None };
                    out
                    q.text
                    t = b;
                    Term::Lam(..) | Term::PatLam(..) => "a λ (the term is a function)",
                    Term::Lit(_) => "a literal that is not a natural number",
                    Term::Meta(..) =>
                    Term::Pi(..) | Term::Sort(_) => "a type",
                    Term::Var(..) => "a variable (the term is not closed)",
                    text.push_str(&if a.contains(' ') {
                    }
                    } else {
                    });
                "(con [\"Agda.Builtin.Nat.Nat.suc\" 2 13537827747504913145] {})",
                "(ctor [\"Cubical.Data.Int.Base.ℤ.negsuc\" 3 9] [\"Cubical.Data.Int.Base.ℤ\" 1 9])"
                "--library {} is itself a copy that 'sample' made under --work {}: give the library it was copied from",
                "--work {} lies inside the library's directory {}: give a work directory outside it",
                "agda": agda,
                "agda2antt: sample: {} is left out: it or its result type has no antt name",
                "agda_imports": agda_imports,
                "antt": antt,
                "antt_imports": antt_imports,
                "antt_type": type_antt,
                "Cubical.Data.Int.Base.ℤ".to_string()
                "Cubical.Data.Int.Base.ℤ.negsuc".to_string(),
                "fun": &*q.text,
                "group": "functions",
                "id": format!("s{index:03}_{k}"),
                "its normal form holds {}, which is not a constructor: a definition that did not reduce (a postulate, a primitive that is stuck) or a type",
                "its normal form is not a tree of constructors: it holds {}",
                "note": format!("{} at ({at}{})", q.text, if tuple.len() == 1 { "," } else { "" }),
                "paths": table[&*q.text].tags,
                (apply(&q.text, &agda_name), apply(&fun_antt, &antt_name))
                )
                );
                *slot = pool[rest % pool.len()];
                .as_str()
                .collect::<Vec<_>>()
                .iter()
                .join(", ");
                .map(str::to_string)
                .map(|v| v.to_string())
                .ok_or_else(|| format!("{}: entry {k} has no \"{key}\"", path.display()).into())
                .wrapping_add(*k)
                .wrapping_add(ch)
                .wrapping_add(s0)
                .wrapping_add(s1)
                .wrapping_add(s1);
                .wrapping_add(w[i - 7])
                .wrapping_add(word);
                0,
                0x5be0cd19,
                0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a, 0x510e527f, 0x9b05688c, 0x1f83d9ab,
                2,
                agda_imports.insert(m.to_string());
                arg("(con [\"Agda.Builtin.Nat.Nat.zero\" 1 13537827747504913145])")
                b"abcdbcdecdefdefgefghfghighijhijkijkl".to_vec(),
                b"jklmklmnlmnomnopnopq".to_vec()
                break;
                copy_dir(&src, &dst)?;
                dir.display()
                eprintln!(
                Err("its normal form holds M.postulated, which is not a constructor: a definition that did not reduce (a postulate, a primitive that is stuck) or a type".to_string())
                errors += 1;
                f.text
                for (d, v) in domain.iter().zip(&tuple) {
                for a in args {
                format!("{suc} ({t})")
                format!("{suc} {t}")
                format!("{}: the id {id} is used twice or is _meta", path.display()).into(),
                fs::copy(&src, &dst)?;
                h.update(&p);
                identifier: cols[2].to_string(),
                if c.is_alphanumeric() || "-_".contains(c) {
                let chunk = std::mem::take(&mut self.block);
                let mut applied = false;
                let mut out = scope_name(&c.text, types.get(&*c.text).map(String::as_str));
                let mut text = head.to_string();
                lib.file.display(),
                match other {
                module: cols[1].to_string(),
                ms.iter()
                ok += 1;
                Ok(
                Ok(if applied && nested {
                other => break plain(other),
                q.text
                rest /= pool.len();
                self.compress(&chunk);
                serde_json::json!({"status": "error", "error": e, "term": ask.agda})
                serde_json::json!({"status": "not evaluated", "error": e, "term": ask.agda})
                serde_json::json!({"status": "ok", "value": v, "term": ask.agda})
                skipped += 1;
                Some(text)
                tags: tags.map(str::to_string).collect(),
                Term::Pi(a, _, b) if a.info.visibility == Visibility::Visible => {
                walk(&entry.path(), dirs)?;
                work.display()
                work.display(),
                }
                }
                }
                }
                }
                } else {
                } else {
                })
            "(value 0 (con [\"Cubical.Data.Sum.Base.inl\" 4 9] {} {}))",
            "(value 2 (con [\"Agda.Builtin.Nat.Nat.suc\" 2 13537827747504913145] {}))",
            "(value 7 (con [\"Cubical.Data.Int.Base.ℤ.negsuc\" 3 9] {}))",
            "248d6a61d20638b8e5c026930c3e6039a33ce45964ff2167f6ecedd419db06c1"
            "agda": version,
            "Agda.Builtin.Bool.Bool.false"
            "Agda.Builtin.Bool.Bool.true"
            "Agda/Builtin/Bool",
            "Agda/Builtin/Nat",
            "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
            "cf5b16a778af8380036ce59e7b0492370b249b11e8f07a51afac45037afee9d1"
            "Cubical/Data/Int/Base",
            "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
            "library": library.map(|l| l.name.clone()).unwrap_or_default(),
            "library_sources": sources,
            "library_sources_sha256": sources_hash,
            "list_sha256": short_hash([list_bytes.to_vec()]),
            "M",
            "M.f Agda.Builtin.Bool.false (Agda.Builtin.Nat.suc Agda.Builtin.Nat.zero)"
            "M.f Agda.Builtin.Bool.true (Agda.Builtin.Nat.suc (Agda.Builtin.Nat.suc (Agda.Builtin.Nat.suc (Agda.Builtin.Nat.suc (Agda.Builtin.Nat.suc Agda.Builtin.Nat.zero)))))"
            "M.f" => "M.f\tM\tf\tfunction\twhole\tsplit\t-\n".to_string(),
            "M.N.g (Cubical.Data.Int.Base.negsuc (Agda.Builtin.Nat.suc (Agda.Builtin.Nat.suc Agda.Builtin.Nat.zero)))"
            "M.N.g (Cubical.Data.Int.Base.pos Agda.Builtin.Nat.zero)"
            "M.N.g" => "M.N.g\tM.N\tg'\tfunction\twhole\t-\t-\n".to_string(),
            "mode": "reflection normalise",
            "M⋅.f Agda⋅Builtin⋅Bool.false (Agda⋅Builtin⋅Nat.suc Agda⋅Builtin⋅Nat.zero)"
            "M⋅N.g' (Cubical⋅Data⋅Int⋅Base.pos Agda⋅Builtin⋅Nat.zero)"
            "seconds_allowed_per_term": cap.as_secs(),
            "{terms:?}"
            && w.starts_with(&d)
            ("Agda.Builtin.Nat.Nat.suc", "Agda.Builtin.Nat.Nat"),
            ("Agda.Builtin.Nat.Nat.zero", "Agda.Builtin.Nat.Nat"),
            ("Cubical.Data.Int.Base.ℤ.negsuc", "Cubical.Data.Int.Base.ℤ"),
            (cols[0].to_string(), emitted)
            (h, g, f, e, d, c, b, a) = (g, f, e, d.wrapping_add(t1), c, b, a, t1.wrapping_add(t2));
            )
            )
            ))
            ))
            ))
            ))
            )),
            )),
            ),
            );
            );
            *s = s.wrapping_add(v);
            .and_then(|r| r.strip_prefix('.'))
            .as_array()
            .chain([codomain, &q.text, "Agda.Builtin.Nat.Nat"])
            .chars()
            .collect();
            .collect();
            .collect();
            .collect();
            .filter(|e| e.file_type().is_ok_and(|t| t.is_file()))
            .filter(|n| n.ends_with(".agda") || n.ends_with(".agda-lib"))
            .filter_map(|agda| Some(&table.get(agda)?.module))
            .filter_map(|e| e.ok())
            .into());
            .into());
            .iter()
            .map(|c| {
            .map(|d| PLAIN.iter().find(|(n, _)| n == d).unwrap().1)
            .map(|e| e.file_name().to_string_lossy().into_owned())
            .map(|ms| {
            .map_err(|e| format!("copying {} to {}: {e}", dir.display(), to.display()))?;
            .name
            .strip_prefix(ty)
            .unwrap_or_default();
            // (the table has the last word on where a name stands and how it is spelled)
            ]),
            ],
            _ => None,
            agda => format!("{agda}\t{}\t{}\tdata\twhole\t-\t-\n", n.module, n.local),
            agda: text("agda")?,
            arg("(def [\"M.postulated\" 5 9])")
            arg("(lit (nat 2))")
            arg(&format!(
            block: Vec::with_capacity(64),
            continue;
            continue;
            continue;
            continue;
            count += 1;
            data = &data[take..];
            dir.canonicalize(),
            else {
            eprintln!(
            for (slot, pool) in tuple.iter_mut().zip(&pools).rev() {
            for p in parts {
            format!("{head} ({arg})")
            format!("{head} {arg}")
            g[0]["agda"],
            g[0]["antt"],
            g[4]["agda"],
            h.finish().iter().map(|b| format!("{b:02x}")).collect()
            h.update(&fs::read(&file)?);
            h.update(relative.to_string_lossy().as_bytes());
            hex(vec![
            hex(vec![]),
            hex(vec![b"abc".to_vec()]),
            hex(vec![long[..50].to_vec(), long[50..].to_vec()]),
            hidden("(def [\"Agda.Builtin.Nat.Nat\" 1 13537827747504913145])"),
            id,
            if entry.file_type()?.is_dir() {
            if entry.file_type()?.is_dir() {
            if let Some((m, _)) = d.rsplit_once('.') {
            if self.block.len() == 64 {
            imports,
            item[key]
            length: 0,
            let (Some(agda), Some(antt)) =
            let (src, dst) = (entry.path(), to.join(entry.file_name()));
            let apply = |head: &str, name: &dyn Fn(&str) -> Option<String>| -> Option<String> {
            let at = tuple
            let ch = (e & f) ^ (!e & g);
            let emitted = Emitted {
            let entry = entry?;
            let entry = entry?;
            let file = dir.join(&name);
            let file = root.join(format!("{module}.agda"));
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let mut h = Sha256::new();
            let mut rest = k;
            let mut tuple = vec![0i64; pools.len()];
            let relative = file.strip_prefix(root).unwrap_or(&file);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            let t1 = h
            let t2 = s0.wrapping_add(maj);
            let tags = cols[5].split(',').filter(|tag| *tag != "-");
            let take = (64 - self.block.len()).min(data.len());
            match t {
            name("Agda.Builtin.Nat.Nat.suc")?,
            name("Agda.Builtin.Nat.Nat.zero")?,
            of("M.f").len() + of("M.N.g").len(),
            other => Err(format!(
            out.push(serde_json::json!({
            out[4 * i..4 * i + 4].copy_from_slice(&s.to_be_bytes());
            Outcome::Error(e) => {
            Outcome::NotEvaluated(e) => {
            Outcome::Value(v) => {
            r#"(entry ["Agda.Builtin.Nat.Nat" 1 13537827747504913145] (type (sort (slit 0))) (data 0 ["Agda.Builtin.Nat.Nat.zero" 2 13537827747504913145] ["Agda.Builtin.Nat.Nat.suc" 3 13537827747504913145]) {fixity})
            read_ctor_record(
            read_value_record(&inl, &types),
            read_value_record(&neg, &types),
            read_value_record(&stuck, &types),
            return Err(
            return Err(format!(
            return Err(format!(
            return None;
            self.block.extend_from_slice(&data[..take]);
            self.compress(chunk);
            sexp::Sexp::Atom(tag),
            sexp::Sexp::Name(c, _, _),
            sexp::Sexp::Name(d, _, _),
            Some((
            Some((
            Some((
            Some((7, Ok("Cubical.Data.Int.Base.negsuc 2".to_string())))
            state: [
            std::fs::create_dir_all(file.parent().unwrap()).unwrap();
            std::fs::write(file, "").unwrap();
            syntax::Defn::DataCons { data, .. } => Some(&*data.text),
            t = if k == 0 {
            tail.push(0);
            Term::Con(c, args) => {
            Term::Def(f, _) => Err(format!(
            Term::Lit(Literal::Nat(n)) => Ok(n.to_string()),
            terms.iter().filter(|t| t["fun"] == fun).collect()
            terms.len(),
            terms[1]["agda"],
            terms[1]["antt"],
            terms[7]["agda"],
            w[i] = u32::from_be_bytes([word[0], word[1], word[2], word[3]]);
            w[i] = w[i - 16]
            work.join("libraries-copied").canonicalize(),
            wrap(name("Cubical.Data.Int.Base.ℤ.negsuc")?, nat(-v - 1)?)
            wrap(name("Cubical.Data.Int.Base.ℤ.pos")?, nat(v)?)
            || last.contains("-rewrite")
            || last.starts_with("with-")
            || q.text.contains("..")
            || q.text.contains("._.")
            }
            }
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
            } else {
            })
            })
            }));
            };
            };
            };
            };
        "_meta".into(),
        "Agda.Builtin.Bool.Bool" => name(if v == 0 {
        "Agda.Builtin.Nat.Nat" => nat(v),
        "Cubical.Data.Int.Base.ℤ" => Some(if v >= 0 {
        && let Some((module, _)) = ty.rsplit_once('.')
        && let Some(own) = constructor
        ) && d.starts_with(&c)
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
        .as_array()
        .collect()
        .collect()
        .collect();
        .collect();
        .filter(|q| q.is(&q.text))
        .iter()
        .iter()
        .iter()
        .map(|(c, d)| (c.to_string(), d.to_string()))
        .map(|b| format!("{b:02x}"))
        .map(|cols| {
        .map(|q| (&*q.text, q))
        .ok_or_else(|| format!("{}: a list of terms is expected", path.display()))?;
        .order
        .take(8)
        // (a copy of an earlier run given as the library: making the copy begins by removing it)
        // (not nameable from Agda's source: a name of an anonymous module or a where block, a
        // (the copy would copy itself)
        // (the library's name is whatever its file says: only its plain characters go into a path)
        // 112 bytes fed as 50 + 62: the second piece crosses the 64-byte boundary inside update
        // 56 bytes: the padding spills into a second block
        // a constructor is written as Agda's source names it: without its type's name
        // a function is no observation, and neither is a definition that did not reduce
        // a function of a nested module: Agda's text and antt's differ, and the integers are
        // a nested application is parenthesized, a hidden argument is not written
        // every tuple of the pools, the last argument running fastest
        // function of an anonymous module, a function of a type and a with-function are left out
        // only M.f and M.N.g: a postulate has no clauses to compute with; a hidden argument, a
        // pattern-matching λ, a with-function, a function that a rewrite made)
        // the last argument runs fastest; Agda's text names a constructor without its type
        // the modules the terms' names live in, for both sides
        // written by ℤ's two constructors, a negative one by negsuc of one less
        0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4,
        0x4a7484aa, 0x5cb0a9dc, 0x76f988da, 0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7,
        0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85, 0xa2bfe8a1, 0xa81a664b,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7,
        0x9bdc06a7, 0xc19bf174, 0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f,
        0xab1c5ed5, 0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe,
        0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070, 0x19a4c116,
        0xc67178f2,
        0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967, 0x27b70a85, 0x2e1b2138, 0x4d2c6dfc,
        [
        ]
        ] if tag == "ctor" => Some((c.clone(), d.clone())),
        ] {
        _ => None,
        _ => None,
        agda_imports.insert("Agda.Builtin.Nat".to_string());
        asks.push(Ask {
        assert!(matches!(read_value_record(lam, &types), Some((1, Err(_)))));
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(g.len(), 5);
        assert_eq!(g[0]["antt_type"], "Agda⋅Builtin⋅Bool.Bool");
        assert_eq!(g[4]["note"], "M.N.g at (-3,)");
        assert_eq!(of("M.f").len(), 2 * 4);
        assert_eq!(read_value_record("(entry)", &types), None);
        assert_eq!(short_hash([b"abc".to_vec()]), "ba7816bf8f01cfea");
        assert_eq!(terms[1]["antt_type"], "Agda⋅Builtin⋅Nat.Nat");
        assert_eq!(terms[1]["note"], "M.f at (0, 1)");
        assert_eq!(terms[1]["paths"], serde_json::json!(["split"]));
        assert_eq!(terms[7]["id"], "s000_7");
        copy_dir(dir, &to)
        count,
        digest.iter().take(8).map(|b| format!("{b:02x}")).collect(),
        dirs.push(dir.to_path_buf());
        Err(e) => Err(format!("the value record could not be read: {e:?}")),
        for (i, s) in self.state.iter().enumerate() {
        for (i, word) in chunk.as_chunks::<4>().0.iter().enumerate() {
        for (k, word) in Self::K.iter().zip(w) {
        for (s, v) in self.state.iter_mut().zip([a, b, c, d, e, f, g, h]) {
        for chunk in tail.as_chunks::<64>().0 {
        for d in domain.iter().chain([&codomain]) {
        for entry in fs::read_dir(dir)? {
        for entry in fs::read_dir(from)? {
        for i in 16..64 {
        for k in 0..n {
        for k in 0..total.min(TUPLES_PER_FUNCTION) {
        for module in [
        for name in names {
        fs::create_dir_all(dir)?;
        fs::create_dir_all(to)?;
        h.update(&p);
        if !args.is_empty() {
        if !matches!(e.defn, syntax::Defn::Function(_))
        if !seen.insert(id.clone()) || id == "_meta" {
        if arg.contains(' ') {
        if let (Ok(d), Ok(c)) = (
        if let (Ok(d), Ok(w)) = (dir.canonicalize(), work.canonicalize())
        index += 1;
        let (Some(codomain), false) = (codomain, domain.is_empty()) else {
        let (Some(fun_antt), Some(type_antt)) = (antt_name(&q.text), antt_name(codomain)) else {
        let (zero, suc) = (
        let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = self.state;
        let _ = fs::remove_dir_all(&to);
        let _ = std::fs::remove_dir_all(&root);
        let antt_imports: BTreeSet<&String> = (domain.iter().copied())
        let arg = |t: &str| format!("(arg vrw {t})");
        let bits = self.length.wrapping_mul(8);
        let bool_ = r#"(def ["Agda.Builtin.Bool.Bool" 1 4305008439024043551])"#;
        let codomain = loop {
        let dir = lib.file.parent().unwrap_or(Path::new("."));
        let dir = lib.file.parent().unwrap_or(Path::new("."));
        let dump = format!(
        let e = &lib.entries[q];
        let entries: Vec<_> = lib.order.iter().map(|q| lib.entries[q].clone()).collect();
        let file = to.join(lib.file.file_name().unwrap_or_default());
        let fixity = "(fixity non unrelated)";
        let g = of("M.N.g");
        let hex = |parts: Vec<Vec<u8>>| -> String {
        let hidden = |t: &str| format!("(arg hrw {t})");
        let id = text("id")?;
        let imports = item["agda_imports"]
        let inl = format!(
        let int = r#"(def ["Cubical.Data.Int.Base.ℤ" 1 7])"#;
        let lam = "(value 1 (lam v \"x\" (var 0)))";
        let last = q.text.rsplit('.').next().unwrap_or_default();
        let lib = crate::emit::Library::parse(&dump).unwrap();
        let long = b"abcdefghbcdefghicdefghijdefghijkefghijklfghijklmghijklmnhijklmnoijklmnopjklmnopqklmnopqrlmnopqrsmnopqrstnopqrstu";
        let module = crate::emit::alias_of(&n.module);
        let mut agda_imports: BTreeSet<String> = BTreeSet::from([module]);
        let mut domain = Vec::new();
        let mut names = crate::names::Names::new(vec![root.clone()]);
        let mut names: Vec<String> = fs::read_dir(&dir)?
        let mut out = [0u8; 32];
        let mut t = zero;
        let mut t: &Term = &e.ty;
        let mut tail = std::mem::take(&mut self.block);
        let mut w = [0u32; 64];
        let n = table.get(&*by_text.get(agda)?.text)?;
        let nat = r#"(def ["Agda.Builtin.Nat.Nat" 1 13537827747504913145])"#;
        let neg = format!(
        let of = |fun: &str| -> Vec<&serde_json::Value> {
        let plain: String = lib
        let pools: Vec<&[i64]> = domain
        let record = match outcome {
        let root = std::env::temp_dir().join(format!("agda2antt-sample-{}", std::process::id()));
        let row = |(q, n): (&syntax::QName, &crate::names::Named)| match &*q.text {
        let Some(module) = names.get(q).map(|n| n.module.clone()) else {
        let stuck = format!(
        let table = name_table(&names.all().map(row).collect::<String>());
        let Term::Def(q, args) = t else { return None };
        let terms = first_order_terms(&lib, &names, &table);
        let terms: Vec<serde_json::Value> = of("M.f").into_iter().cloned().collect();
        let text = |key: &str| -> R<String> {
        let to = work.join("libraries-copied").join(format!("{k}-{plain}"));
        let total: usize = pools.iter().map(|p| p.len()).product();
        let ty = match &lib.entries.get(*by_text.get(agda)?)?.defn {
        let types: HashMap<String, String> = [
        match t {
        names.assign(&entries);
        names.sort();
        None => (0, String::new()),
        Ok(())
        Ok(())
        Ok(t) => tree(&t, types),
        out
        out.push(AgdaLib::read(&file)?);
        PLAIN.iter().map(|(n, _)| *n).find(|n| q.is(n))
        return format!("{module}.{own}");
        return None;
        return None;
        return None;
        return None;
        self.length += data.len() as u64;
        serde_json::from_slice(&bytes).map_err(|e| format!("{}: not JSON: {e}", path.display()))?;
        serde_json::json!({
        Sha256 {
        Some(format!("{module}.{}", n.identifier))
        Some(lib) => library_sources_hash(lib)?,
        Some(scope_name(agda, ty))
        Some(t)
        tail.extend_from_slice(&bits.to_be_bytes());
        tail.push(0x80);
        values.insert(ask.id.clone(), record);
        while !data.is_empty() {
        while tail.len() % 64 != 56 {
        {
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
        }
        }
        }
        }
        }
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
        } else {
        } else {
        })
        }),
        }),
        }),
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
    #[test]
    #[test]
    #[test]
    ("Agda.Builtin.Bool.Bool", &[0, 1]),
    ("Agda.Builtin.Nat.Nat", &[0, 1, 2, 5]),
    ("Cubical.Data.Int.Base.ℤ", &[0, 1, 3, -1, -3]),
    (rows.filter(|cols| cols.len() == 7))
    ))
    );
    // (a name that reads like a known file's and is of another file is nobody's namesake here)
    // (every library is looked at before any is copied: making a copy begins by removing what
    // (what can fail for reasons of its own is done before Agda is asked anything, so that no
    // an Agda constructor's or type's qualified name, as antt spells it
    // evaluated value is lost to it)
    // stands in its place)
    // … and as Agda's source spells it from outside (a constructor without its type's name)
    /// Agda gave no answer within the time allowed, or ended while it evaluated the term or
    /// Agda refused the term, or its normal form is not a tree of constructors; also what each
    /// before the term was sent (asking for the term again may give its value)
    /// its normal form, as a tree ('tree')
    /// modules the term's qualified names live in ('import M' each, nothing opened)
    /// not load
    /// term not yet evaluated gets when the module that imports all the terms' modules does
    /// the term as Agda text, names fully qualified
    ];
    agda: &Agda,
    asks: &[Ask],
    block: Vec<u8>,
    cap: Duration,
    const K: [u32; 64] = [
    constructor.to_string()
    dirs.sort_by_key(|d| d.to_string_lossy().into_owned());
    Error(String),
    fn a_value_record_becomes_a_tree_of_full_names_and_numerals() {
    fn compress(&mut self, chunk: &[u8]) {
    fn copy_dir(from: &Path, to: &Path) -> std::io::Result<()> {
    fn finish(mut self) -> [u8; 32] {
    fn go(t: &Term, nested: bool, types: &HashMap<String, String>) -> Result<String, String> {
    fn new() -> Sha256 {
    fn sha256_of_the_standard_vectors() {
    fn the_first_order_sample_applies_plain_functions_to_the_pools() {
    fn update(&mut self, mut data: &[u8]) {
    fn walk(dir: &Path, dirs: &mut Vec<PathBuf>) -> std::io::Result<()> {
    for (ask, outcome) in asks.iter().zip(outcomes) {
    for (k, item) in list.iter().enumerate() {
    for (k, lib) in libraries.iter().enumerate() {
    for dir in dirs {
    for lib in libraries {
    for p in parts {
    for q in &lib.order {
    fs::write(out, serde_json::to_string_pretty(&values)? + "\n")?;
    go(t, false, types)
    h.finish()
    if let Some(dir) = out.parent() {
    if let Some(ty) = ty
    if tag != "value" {
    length: u64,
    let (mut ok, mut errors, mut skipped) = (0, 0, 0);
    let (sources, sources_hash) = match library {
    let [sexp::Sexp::Atom(tag), sexp::Sexp::Atom(k), t] = items.as_slice() else {
    let agda_name = |agda: &str| -> Option<String> {
    let antt_name = |agda: &str| -> Option<String> {
    let by_text: std::collections::HashMap<&str, &syntax::QName> = lib
    let bytes = fs::read(path).map_err(|e| format!("{}: {e}", path.display()))?;
    let digest = h.finish();
    let k = k.parse().ok()?;
    let library = agda.libraries.first();
    let list = v
    let mut asks = Vec::new();
    let mut count = 0;
    let mut dirs = Vec::new();
    let mut h = Sha256::new();
    let mut h = Sha256::new();
    let mut index = 0;
    let mut out = Vec::new();
    let mut out = Vec::new();
    let mut seen = BTreeSet::new();
    let mut values = serde_json::Map::new();
    let mut values = serde_json::Value::Object(values);
    let nat = |n: i64| -> Option<String> {
    let outcomes = agda.sample(asks, cap)?;
    let plain = |t: &Term| -> Option<&'static str> {
    let root = lib.file.parent().unwrap_or(Path::new("."));
    let rows = text.lines().map(|l| l.split('\t').collect::<Vec<_>>());
    let s = sexp::parse(line.trim()).ok()?;
    let s = sexp::parse(line.trim()).ok()?;
    let sexp::Sexp::List(items) = &s else {
    let sexp::Sexp::List(items) = &s else {
    let v: serde_json::Value =
    let value = match syntax::term(t) {
    let version = agda.version()?;
    let wrap = |head: String, arg: String| {
    lib: &crate::emit::Library,
    line: &str,
    list_bytes: &[u8],
    match items.as_slice() {
    match ty {
    names: &crate::names::Names,
    NotEvaluated(String),
    Ok((
    Ok((asks, bytes))
    Ok((ok, errors, skipped))
    Ok(out)
    out
    out: &Path,
    pub agda: String,
    pub id: String,
    pub identifier: String,
    pub imports: Vec<String>,
    pub module: String,
    pub tags: Vec<String>,
    Some((k, value))
    state: [u32; 8],
    table: &HashMap<String, Emitted>,
    types: &HashMap<String, String>,
    use super::*;
    Value(String),
    values.insert(
    values.sort_all_objects();
    walk(root, &mut dirs)?;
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
"#
#[cfg(test)]
(entry ["Agda.Builtin.Bool.Bool" 1 4305008439024043551] (type (sort (slit 0))) (data 0 ["Agda.Builtin.Bool.Bool.false" 2 4305008439024043551] ["Agda.Builtin.Bool.Bool.true" 3 4305008439024043551]) {fixity})
(entry ["Agda.Builtin.Bool.Bool.false" 2 4305008439024043551] (type {bool_}) (data-cons ["Agda.Builtin.Bool.Bool" 1 4305008439024043551] w) {fixity})
(entry ["Agda.Builtin.Bool.Bool.true" 3 4305008439024043551] (type {bool_}) (data-cons ["Agda.Builtin.Bool.Bool" 1 4305008439024043551] w) {fixity})
(entry ["Agda.Builtin.Nat.Nat.suc" 3 13537827747504913145] (type (pi vrw "n" {nat} {nat})) (data-cons ["Agda.Builtin.Nat.Nat" 1 13537827747504913145] w) {fixity})
(entry ["Agda.Builtin.Nat.Nat.zero" 2 13537827747504913145] (type {nat}) (data-cons ["Agda.Builtin.Nat.Nat" 1 13537827747504913145] w) {fixity})
(entry ["Cubical.Data.Int.Base.ℤ" 1 7] (type (sort (slit 0))) (data 0 ["Cubical.Data.Int.Base.ℤ.pos" 2 7] ["Cubical.Data.Int.Base.ℤ.negsuc" 3 7]) {fixity})
(entry ["Cubical.Data.Int.Base.ℤ.negsuc" 3 7] (type (pi vrw "n" {nat} {int})) (data-cons ["Cubical.Data.Int.Base.ℤ" 1 7] w) {fixity})
(entry ["Cubical.Data.Int.Base.ℤ.pos" 2 7] (type (pi vrw "n" {nat} {int})) (data-cons ["Cubical.Data.Int.Base.ℤ" 1 7] w) {fixity})
(entry ["M._.local" 4 9] (type (pi vrw "n" {nat} {nat})) (function) {fixity})
(entry ["M.f" 2 9] (type (pi vrw "b" {bool_} (pi vrw "n" {nat} {nat}))) (function) {fixity})
(entry ["M.hidden" 3 9] (type (pi hrw "n" {nat} {nat})) (function) {fixity})
(entry ["M.N.g" 6 9] (type (pi vrw "z" {int} {bool_})) (function) {fixity})
(entry ["M.pick" 1 9] (type (pi vrw "b" {bool_} (pi vrw "n" {nat} {nat}))) (axiom) {fixity})
(entry ["M.poly" 5 9] (type (pi vrw "A" (sort (slit 0)) {nat})) (function) {fixity})
(entry ["M.with-12" 7 9] (type (pi vrw "n" {nat} {nat})) (function) {fixity})
) -> Option<(usize, Result<String, String>)> {
) -> R<(usize, usize, usize)> {
) -> Vec<serde_json::Value> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! 'agda2antt sample': asks Agda for the values of closed terms, for a check that a converted
//! from Agda's own normalizer (reflection's 'normalise', through the driver's Agda module), and
//! library computes what Agda computes (tools/agda2antt/README.md, "The name table and the
//! side of that check must not depend on the converter: the terms are Agda text, the values come
//! they are written as trees of constructors with their fully qualified names.
//! value sampler"). Agda's
/// 'M.c'), which goes where the type 'ty' ('M.D') is known and the name does begin with it (a
/// A constructor's name as Agda's source spells it from outside its module: Agda's internal
/// A value of a plain data type as a term, its constructors spelled by 'name' (which maps an
/// Agda constructor's qualified name to the spelling wanted: itself for Agda, the antt name for
/// Agda's source cannot name from outside (one of an anonymous module or a where block, whose
/// antt; the argument is the constructor's INTERNAL name, with its type's name in it, as the
/// as it stands.
/// At most this many argument tuples of one function are asked (the first ones, in the order
/// checks, and the sampler must not write into a directory it was only given to read. (Agda
/// constructor (a definition that did not reduce, or a type), a λ, another literal, a
/// Copies each library's directory (the one that holds its .agda-lib file) under 'work', and
/// data to plain data ('PLAIN'), all arguments visible, its applications to every tuple of the
/// dumps have it). Numerals are written as successor chains.
/// each {"status": "ok" | "error" | "not evaluated", "value", "term", "error"}, and "_meta".
/// each, each file's path relative to the library's directory and then its bytes.
/// emit-names.tsv, by Agda name.
/// Evaluates 'asks' with 'agda' (see Agda::sample) and writes VALUES.json: an object keyed by id,
/// function a rewrite made, whose name's last part holds '-rewrite', which also leaves out a
/// metavariable, a variable. A constructor applied to fewer arguments than it takes is written
/// name holds '._.'; a pattern-matching λ, whose name holds '..'; a with-function, 'with-N'; a
/// name of a data type's constructor has the type's name before the constructor's ('M.D.c' for
/// not).
/// nothing that has one.
/// numeral. An error where the value holds anything else, saying what: a name that is not a
/// of the pools): a function of four integers would otherwise ask 625.
/// One term to evaluate, as a TERMS.json entry gives it.
/// or .agda-lib, directories in the order of their paths as strings and names sorted within
/// pools, as TERMS.json entries that carry the Agda text ('names' knows each name's file), the antt text, and
/// qualified names with their VISIBLE arguments (hidden and instance arguments are not written:
/// Reads a TERMS.json: a list of objects with "id", "agda_imports" and "agda" (other keys are
/// record's constructor, 'Agda.Builtin.Sigma._,_', does not, and stays as it is).
/// returns the libraries read from the copies: Agda writes interface files beside the sources it
/// SHA-256 (FIPS 180-4), for the two hashes of VALUES.json's "_meta": the crate depends on
/// The first 16 hexadecimal digits of a SHA-256.
/// The first-order sample: for every function in the dumps whose type is a function from plain
/// The hash of a library's sources, with how many files
/// The normal form 't' as prefix application with parentheses: constructors by their fully
/// The plain data types the first-order sample knows, by their Agda names, with the pool of
/// the reader's own business).
/// The record '(ctor C D)' that precedes a value: the constructor C's internal name and its
/// The record '(value K T)' that the driver's Agda module prints for term K, as (K, tree or why
/// trusts a copied interface file by the hash of the source stored in it, not by times.)
/// two values that differ only there read alike), a natural number literal as a decimal
/// type D's.
/// under "paths" the function's tags. The last two come from the name table ('table', by Agda name). Left out: a function that
/// user's own function so named), and one whose antt name is missing (said on stderr).
/// values each argument of that type ranges over.
/// went into it: every file under the directory of the .agda-lib file whose name ends in .agda
/// What became of one term.
/// What emit-names.tsv says of an Agda name.
];
const PLAIN: [(&str, &[i64]); 3] = [
const TUPLES_PER_FUNCTION: usize = 125;
fn plain_value(ty: &str, v: i64, name: &dyn Fn(&str) -> Option<String>) -> Option<String> {
impl Sha256 {
mod tests {
pub enum Outcome {
pub fn copied_libraries(libraries: &[AgdaLib], work: &Path) -> R<Vec<AgdaLib>> {
pub fn first_order_terms(
pub fn library_sources_hash(lib: &AgdaLib) -> R<(usize, String)> {
pub fn name_table(text: &str) -> HashMap<String, Emitted> {
pub fn read_ctor_record(line: &str) -> Option<(String, String)> {
pub fn read_terms(path: &Path) -> R<(Vec<Ask>, Vec<u8>)> {
pub fn read_value_record(
pub fn scope_name(constructor: &str, ty: Option<&str>) -> String {
pub fn short_hash(parts: impl IntoIterator<Item = Vec<u8>>) -> String {
pub fn tree(t: &Term, types: &HashMap<String, String>) -> Result<String, String> {
pub fn write_values(
pub struct Ask {
pub struct Emitted {
struct Sha256 {
type R<T> = Result<T, Box<dyn std::error::Error>>;
use crate::agda::{Agda, AgdaLib};
use crate::sexp;
use crate::syntax::{self, Literal, Term, Visibility};
use std::collections::{BTreeSet, HashMap};
use std::fs;
use std::path::{Path, PathBuf};
use std::time::Duration;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
