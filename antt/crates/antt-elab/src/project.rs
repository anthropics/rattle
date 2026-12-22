


































































































                            "{m:?}"
                            (indexed.resolve(from, &path), plain.resolve(from, &path));
                            indexed.undeclared_hint(&m),
                            library: from,
                            name: path.clone(),
                            plain.undeclared_hint(&m),
                        "libraries \"{}\" ({}) and \"{}\" ({}) have the same or nested source roots — every module must lie in exactly one library",
                        "{path}"
                        );
                        a.name,
                        a_src.display(),
                        assert_eq!(
                        assert_eq!(found, wanted, "{path} from {from}");
                        assert_eq!(indexed.usable_module(&m), plain.usable_module(&m), "{m:?}");
                        b.name,
                        b_src.display()
                        indexed.module_named(&path),
                        let (found, wanted) =
                        let m = ModuleRef {
                        plain.module_named(&path),
                        };
                    "`{head}` is a library of this project that itself depends on `{}`, so `{}` cannot import its modules (dependencies are acyclic), and `{}` has no module `{}` of its own",
                    "a library is no child in its own tree".to_string()
                    "another library stands there under its own name".to_string()
                    "it declares none".to_string()
                    "it is no dependency of that library".to_string()
                    "its file would be reached through {}, a symbolic link: no folder of modules is a link (a module's file stands at its real place under the source root)",
                    "something is mounted there already".to_string()
                    "the path lies in a library that is itself mounted as a child".to_string()
                    && !on_disk.iter().any(|folder| leads_to.starts_with(folder))
                    &format!("l{k}"),
                    (k > 0 && k < 20).then(|| k - 1).into_iter().collect(),
                    )));
                    );
                    .ancestors()
                    .any(|a| a.join(PROJECT_FILE).is_file() && a != dir)
                    // (a module's path as a text must write it; the libraries' names as the project file has them)
                    assert_eq!(
                    continue;
                    crate::names::written(&m.name)
                    deps.into()
                    deps.sort_unstable();
                    folder.display()
                    for from in 0..plain.libraries.len() {
                    format!("it declares: {}", declared.join(", "))
                    let cycle = path[start..].iter().map(|&(i, _)| i).chain([d]);
                    let mut deps = deps.clone();
                    let path = format!("{name}{rest}");
                    let start = path.iter().position(|&(x, _)| x == d).unwrap_or(0);
                    None => top[it.by].push(k),
                    out.push(d);
                    out.push(k);
                    own.name,
                    own.name,
                    own.name,
                    path.pop();
                    path.push((d, 0));
                    placed[k] = true;
                    return Err(bad(format!(
                    return Some(cycle.map(|i| self.libraries[i].name.clone()).collect());
                    Some((k, path.strip_prefix(root).ok()?.to_path_buf()))
                    Some(child) => children.push((child, name(it))),
                    state[d] = 1;
                    state[k] = 2;
                    || (child.as_ref()).is_some_and(|child| !places.insert((it.by, child))) =>
                    }
                !normalize(src).starts_with(folder)
                "",
                "`{head}` is a library of this project that library `{}` does not declare as a dependency ({}), and `{}` has no module `{}` of its own: to import `{head}`'s modules, add \"{head}\", with its folder, to \"mounts\" in {} (antt's docs/packaging.md §2.2: a file imports from its own library and from the libraries which that one mounts, not from what those mount)",
                "`{}`: a file `{ROOT_FILE}.antt` is the file of the module in whose folder it lies, so no module is called `{ROOT_FILE}`, and none stands in a folder of that name{RENAME_OR_MOVE}",
                "`{}`: its first segment `{head}` is the name of its own library ({}) — every whole name of a module of `{head}` begins so, so no module at its top may be called that{RENAME_OR_MOVE}",
                "cycle: a → b → c → a",
                "it has two files, {beside} and {inside}: remove one, or rename the second if it is a module of its own (none is called `{ROOT_FILE}`)"
                "l0", "l3", "l5", "l19", "l25", "l39", "top", "apart", "odd", "nobody", "Lib", "A",
                "libraries \"a\" (s) and \"b\" (s/sub) have the same or nested source roots",
                "library `{name}` cannot be mounted at `{}` for library `{}`: {why}",
                "nested source roots",
                "nested source roots",
                "nested source roots",
                "note: antt ignores {} (mistyped?). It reads only {}",
                "Project::path_of was given an invalid module name: {why}. Make ModuleRefs with Project::resolve, which checks the name."
                "the libraries' dependencies form a cycle: {}",
                "{} is a symbolic link that leads to no file",
                "{} is no regular file (a FIFO, a socket or a device)",
                (library == by || deps[by].contains(&library)) && !mounted.contains(&(by, library))
                )
                ));
                );
                .any(|(dot, _)| all.contains(&it[..dot]))
                .collect(),
                .collect();
                .deps
                .filter_map(|own| it.at.strip_prefix(&**own)?.strip_prefix('.'))
                .iter()
                .map(|&d| self.libraries[d].name.as_str())
                .map(|(k, root)| Library::of_files(format!("l{k}"), *root, Vec::new()))
                .min_by_key(|below| below.len())?;
                _ => 0,
                _ => return None,
                _ if !paths.insert((it.by, &*it.at))
                _ if child.as_ref().is_some_and(in_a_child) => {
                _ if child.is_some() && it.library == it.by => {
                _ if crate::names::Name::atom(name).is_err() => "its name is no name".to_string(),
                _ if in_sight_by_its_name(it.by, &it.at) => {
                _ if it.by != it.library && !deps[it.by].contains(&it.library) => {
                assert_eq!(indexed.library(name), plain.library(name), "{name}");
                children: children.into(),
                Component::Normal(_) => 1,
                Component::ParentDir => -1,
                continue;
                crate::names::written(&m.name),
                cycle.join(" → ")
                Err(why) => why,
                file.display()
                file.display()
                file::KEYS.map(|k| format!("\"{k}\"")).join(", ")
                first.1.take_if(|it| Some(*it) != was);
                first_at.entry(root.clone()).or_insert(k);
                folder.trim_end_matches('.').to_string()
                for rest in ["", ".A", ".l3.B", ".deriving"] {
                for_themselves: own.into(),
                if !placed[k] && self.libraries[k].deps.iter().all(|&d| placed[d]) {
                if !std::mem::replace(&mut listed[d], true) {
                if declared.is_empty() {
                if pa.starts_with(pb) || pb.starts_with(pa) {
                if state[d] == 0 {
                if state[d] == 1 {
                it.at, by.name
                let first = all.entry(path).or_insert((module, was));
                let held = |(k, root): (usize, &&str)| {
                let leads_to = resolved(src);
                let mut sorted = held(&self.declared);
                let Some(&d) = self.libraries[k].deps.get(next) else {
                let sorted = sorted.entry(from).or_insert_with(|| {
                library(
                library,
                library,
                library: 0,
                library: 0,
                library: lib,
                m.name
                m.name,
                match child {
                name: "Data.Nat".into()
                name: "Data.Vec.Base".into()
                name: name.into(),
                name: name.into(),
                name: String::new(),
                None => format!("the key \"{key}\""),
                of(&[("a", "s", &[1]), ("b", "t", &[2]), ("c", "u", &[0])]),
                of(&[("a", "s", &[]), ("b", "./s/", &[])]),
                of(&[("a", "s", &[]), ("b", "s/sub", &[])]),
                of(&[("a", "s", &[]), ("c", "s.x", &[]), ("b", "s/sub", &[])]),
                of(&[("a", "s/x/..", &[]), ("b", "s", &[])]),
                out.extend((0..self.libraries.len()).filter(|&k| !placed[k]));
                out.pop();
                own.name,
                own.name,
                path.last_mut().expect("just read").1 += 1;
                paths.iter().map(|path| one_by_one(path)).collect();
                Project::named_below(roots.iter().enumerate().find_map(held)?)
                Project::resolve_by(import, |head| self.declared_named(by_name, from, head))
                r#"{ "name": "a", "src": "a/src", "mounts": { "b": "b" } }"#,
                return format!(
                return Some(format!(
                self.file_of(&self.libraries[m.library]).display(),
                self.file_of(own).display()
                self.real_folder(within).join(name)
                Some(l) => format!("the key \"{key}\" in the file of library \"{l}\""),
                sorted.binary_search(&lib).is_ok()
                top,
                unread.collect::<Vec<_>>().join(", "),
                {
                || dir
                }
                }
                }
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
                });
                },
                };
                };
            !(candidate.symlink_metadata()).is_err_and(|e| nothing_is_there(&e) || is_closed(&e))
            ".X",
            "/elsewhere/X.antt",
            "/nowhere/a/b",
            "/nowhere/a/b.antt",
            "/nowhere/a/b/c/Y.antt",
            "/nowhere/a/b/X.antt",
            "/nowhere/a/X.antt",
            "/nowhere/ab/X.antt",
            "/tmp/x/Evil",
            "?x",
            "`{name}` is not a module name: the character U+{:04X} cannot stand in a segment (a segment is written like any name, with no white space and none of `( ) {{ }} ; , @ \" « »`, and may not contain `/`, `\\` or `:`): modules are named by dotted path below the library's `src/`, `Data.Vec` for `src/Data/Vec.antt`",
            "`{name}`: `*` cannot be a module name segment (`from a.b use *` brings every name of the module `a.b`)"
            "`{name}`: `deriving` cannot be a module name segment: it is a reserved word"
            "`{name}`: `Prim`, `Prim.Axiom`, `Prim.Derive`, `Prim.Cof` and `Prim.Native.…` are antt's built-in modules; no library module may be named `Prim` or `Prim.…`"
            "`{name}`: `◌` cannot stand in a module name (it marks an operator's argument place)"
            "`{segment}` is not one segment of a module's name: a dot separates two segments"
            "a/src/D/Y.antt",
            "a/src/D/Y.antt",
            "a/src/D/Z.antt",
            "a/src/D/Z.antt",
            "a/src/X.antt",
            "a/src/X.antt",
            "A;B",
            "A\u{1d173}",
            "A\u{200b}B",
            "A\u{2800}B",
            "A\u{378}",
            "A\u{a0}B",
            "A\u{e000}",
            "b/src/X.antt",
            "b/src/X.antt",
            "C:Evil",
            "Data..Nat",
            "Data.My Module",
            "Data/Nat",
            "F.@where",
            "F._",
            "F.deriving",
            "Foo(1)",
            "link/Y.antt",
            "Loose.antt",
            "Loose.antt",
            "My Module",
            "no-such-folder/in/X.antt",
            "no-such-folder/X.antt",
            "Prim",
            "Prim.X",
            "the name \"{shown}\" cannot be read by eye ({what})"
            "the name \"{shown}\" is not UTF-8 (\u{fffd} stands for what is not)"
            "X.",
            && let Some(above) = top.parent().filter(|it| !it.as_os_str().is_empty())
            && let Some(name) = top.file_name()
            && what_is_at(top).is_some_and(|it| it.is_dir())
            &["/nowhere/a", "/nowhere/a/b"][..],
            &["/nowhere/a/b", "/nowhere/a"],
            &["/nowhere/a/b.antt", "/nowhere/a"],
            &["/nowhere/a/b/c", "/nowhere/a", "/nowhere/a/b", "/nowhere/a"],
            &["/nowhere/x", "", "/nowhere/a"],
            &["no-such-folder/in", "no-such-folder", "/nowhere/a/"],
            '"' | '\\' => format!("\\{c}"),
            (
            (
            (
            (
            (
            (
            ("a", "s", &[0, 2]),
            ("a", "s", &[2, 1]),
            ("app", "/w/app/src", &[base]),
            ("b", "t", &[3, 2]),
            ("b", "t", &[]),
            ("b", r#"{ "name": "b" }"#),
            ("base", "/w/base/src", &[]),
            ("c", "u", &[3]),
            ("c", "u", &[]),
            ("d", "v", &[]),
            ("d", "v", &[]),
            ("other", "/w/other/src", &[base]),
            (*was != Some(stood(path, what_is_at(path)))).then(|| (path.clone(), module.clone()))
            (_, Some(name)) => self.real_folder(Path::new(".")).join(name),
            (app, "app", false),
            (app, "Base.Fine", true),
            (app, "base.Shadow", true),
            (app, "Lib", false),
            (app, "Lib.Under", false),
            (app, "other.U", true),
            (base, "app.V", true),
            (base, "base.Own", false),
            (base, "other.W", true),
            (named.range((name, 0)..=(name, usize::MAX))).any(|&(_, library)| {
            (project.libraries.iter().filter_map(|l| Some((l, l.src()?)))).collect();
            (project.libraries.iter().map(|l| l.src().map(Self::real))).collect();
            (Some(within), Some(name)) if !within.as_os_str().is_empty() => {
            )
            )
            )
            ))
            )));
            )),
            )),
            ));
            ));
            ),
            ),
            ),
            ),
            ),
            ),
            );
            .collect()
            .collect()
            .collect()
            .collect()
            .collect();
            .expect("other is a library app does not declare");
            .filter(|&k| listed[k] && outside(&self.libraries[k]))
            .filter(|_| !m.name.is_empty())?;
            .filter_map(|folder| self.first_at.get(folder).copied())
            .fold(src.to_path_buf(), |at, it| at.join(it));
            .map(|k| {
            .map(|path| Project::named_below(roots.holding(path)?))
            .map(|path| Self::named_below(roots.holding(path)?))
            .min()?;
            .split('.')
            .src()
            .try_for_each(|file| file::read_alone(&file, &Project::text(&file)?))
            .undeclared_hint(&own_other)
            .undeclared_hint_by(m, |head| self.library(head))
            // (a mount below the library's own path stands among its modules, so that part of the path is held to the rule for modules' names)
            // (acyclic, checked when the file was read — so every pass places a library; a value
            // (as text `s.x` sorts between the two that are nested)
            // (none of these folders exists, so every root and folder is kept as it is written)
            // a library that (transitively) depends on the importer cannot be declared back
            // built by hand with a cycle gets the rest in file order rather than no answer)
            // the path from `root`: each library, and which of its dependencies comes next
            ];
            _ => name,
            _ => Self::real(path),
            _ => Some(format!(
            assert!(check_module_name(bad).is_err(), "{bad}");
            assert!(e.contains(needle), "{e}");
            assert!(p.resolve(m.library, bad).is_err(), "{bad}");
            assert_eq!(Indexed::new(plain).modules_of(paths), wanted, "{roots:?}");
            assert_eq!(p.name_of(&root), name);
            assert_eq!(p.path_of(&root), Some(src.join("Lib.antt")));
            assert_eq!(p.resolve(app, name), Ok(Some(root.clone())));
            assert_eq!(p.usable_module(&m).is_ok(), usable, "{name} in {lib}");
            assert_eq!(p.usable_module(&root), Ok(()));
            assert_eq!(plain.modules_of(paths), wanted, "{roots:?}");
            axioms: Vec::new(),
            axioms: Vec::new(),
            axioms: Vec::new(),
            below.push((top, name));
            by_name: unlike.then_some(by_name),
            c => c.to_string(),
            c => out.push(c),
            c as u32
            c if hidden(c) => format!("\\u{{{:x}}}", u32::from(c)),
            check_module_name(rest)?;
            children: std::sync::Arc::clone(&grouped.children),
            Component::CurDir => {}
            Component::ParentDir => {
            declared: declared.into(),
            declared: Default::default(),
            deps,
            depth += match c {
            depth >= 0
            dir.join(PROJECT_FILE),
            Err(format!("{} has no real path: {e}", place.display()))
            false => beside,
            false => format!("{}.{}", self.libraries[m.library].name, m.name),
            false => m.name.rsplit_once('.').map_or("", |(folders, _)| folders),
            false => {
            file: PathBuf::from("/nowhere/antt-project.json"),
            file: PathBuf::from("/nowhere/antt-project.json"),
            file: PathBuf::from("p.json"),
            first.1.take_if(|it| Some(*it) != now);
            first_at,
            folder.push(seg);
            folders: Default::default(),
            for &d in &self.libraries[out[i]].deps {
            for ((b, b_src), pb) in rooted().skip(i + 1) {
            for (k, (it, child)) in all.iter().zip(self.mounted_children()).enumerate() {
            for (path, (module, was)) in more {
            for k in 0..self.libraries.len() {
            for name in names {
            for_themselves: std::sync::Arc::clone(&grouped.for_themselves),
            format!(
            format!(
            format!(
            grouped_mounts: Default::default(),
            GroupedMounts {
            i += 1;
            if let Some(root) = root {
            if look(&folder).is_some_and(|it| it.is_symlink()) {
            if out.len() == before {
            if self.reachable(lib).contains(&m.library) {
            if state[root] != 0 {
            it if it.is_dir() => Some(format!("{} is a folder, not a file", file.display())),
            it if it.is_file() || it.is_symlink() && file.is_file() => None,
            it if it.is_symlink() => Some(format!(
            it.match_indices('.')
            l.src().is_some_and(|src| {
            let (beside, inside) = (beside.display(), inside.display());
            let (by, name) = (&self.libraries[it.by], &self.libraries[it.library].name);
            let (mut top, mut children) = (vec![Vec::new(); self.libraries.len()], Vec::new());
            let all = &self.mounts;
            let before = out.len();
            let below = (own[it.by].iter().copied().chain(by_name))
            let below = child.iter().map(|child| &child[by.name.len() + 1..]);
            let by_name = own[it.by].is_empty().then_some(name);
            let declared = self.libraries[from].deps.iter().copied();
            let declared: Vec<&str> = own
            let e = project.held_together().unwrap_err();
            let first = (all.entry(path.into())).or_insert_with(|| (module.into(), now));
            let indexed = Indexed::new(plain.clone());
            let key = written_out(key);
            let m = ModuleRef {
            let more = (more.lock().unwrap_or_else(PoisonError::into_inner)).clone();
            let mut all = all.lock().unwrap_or_else(PoisonError::into_inner);
            let mut all = all.lock().unwrap_or_else(PoisonError::into_inner);
            let mut names = std::iter::once(&*it.at).chain(below);
            let mut own = Vec::from_iter(all.iter().filter(|it| it.by == it.library).map(told));
            let mut path = vec![(root, 0)];
            let name = &self.libraries[it.by].name;
            let named = |&l: &usize| self.libraries[l].name == head;
            let names = [
            let now = Some(stood(path, it));
            let one_by_one = |path: &Path| {
            let plain = project(roots);
            let root = ModuleRef {
            let src = p.libraries[library].src().expect("a library of files");
            let wanted: Vec<Option<ModuleRef>> =
            let why = match names.try_for_each(check_module_name) {
            libraries: (roots.iter().enumerate())
            libraries: libraries.iter().map(each).collect(),
            libraries: libraries.to_vec(),
            library: 0,
            library: 0,
            library: app,
            library: app,
            library: base,
            library: lib,
            library: library(head)?,
            Library::of_files(name, format!("/nowhere/{name}"), deps)
            Library::of_files(name, src, deps.to_vec())
            listed[dependency] = true;
            m,
            match library {
            matches!(Project::locate(&elsewhere.join("X.antt")), Ok(None))
            ModuleRef {
            mounts: Vec::new(),
            mounts: Vec::new(),
            mounts: Vec::new(),
            name: "a./etc/x".into(),
            name: "Data.Vec".into(),
            name: "Main".into(),
            name: "other.X".into(),
            name: name.into(),
            name: name.into(),
            name: rest.to_string(),
            name: rest.to_string(),
            native_extensions: Vec::new(),
            native_extensions: Vec::new(),
            native_extensions: Vec::new(),
            None => self.project.library(name),
            None => self.project.resolve(from, import),
            None,
            None,
            of(0, "D.Y"),
            of(0, "D.Y"),
            of(0, "D.Z"),
            of(0, "X"),
            of(1, "X"),
            of: self.libraries[by].name.clone(),
            Ok(Some(ModuleRef {
            Ok(Some(vec_of_base.clone()))
            own.sort_by(|a, b| a.1.cmp(&b.1));
            own[it.by].push(&it.at);
            p.path_of(&m),
            p.resolve(app, "base.Data.Vec"),
            p.resolve(m.library, "lib.Data.Nat"),
            p.unread_note().unwrap(),
            panic!(
            project,
            r#"note: antt ignores the key "Mounts", the key "version", the key "\u{2800}" in the file of library "b" (mistyped?). It reads only "name", "src", "mounts", "native-extensions", "axioms", "edition""#
            r#"{ "name": "lib", "src": "lib/src" }"#,
            real.push(name);
            resolved(&self.file).with_file_name(""),
            resolved(&self.file.with_file_name(".")),
            return Err(bad(format!(
            return Err(format!(
            return Err(format!(
            return None;
            return None;
            return Ok(());
            return Ok(None);
            return Ok(None);
            return Some(format!("the mount at `{}` names no library", it.at));
            return Some(src.join(format!("{ROOT_FILE}.antt")));
            return Some(why);
            roots,
            roots: Default::default(),
            self.folders.insert(folder.to_path_buf(), real.clone());
            Some(by_name) => by_name.get(name).copied(),
            Some(by_name) => {
            Some(folder) if folder.is_empty() || folder.ends_with('.') => {
            Some(format!(
            Some(format!("{name}.{below}"))
            Some(ModuleRef {
            Some(src.join("Data").join("Vec").join("Base.antt"))
            source: Source::Folder { src: src.into() },
            Source::Folder { src } => Some(src),
            Source::Plugin | Source::Interface { .. } => None,
            state[root] = 1;
            std::fs::create_dir_all(dir.join(file).parent().unwrap()).unwrap();
            std::fs::write(dir.join(file), "").unwrap();
            std::fs::write(dir.join(folder).join(PROJECT_FILE), text).unwrap();
            std::iter::once(from).chain(declared).find(named)
            top = above;
            top: grouped.top[by].iter().map(mount).map(told).collect(),
            true => &m.name,
            true => deps.contains(&lib),
            true => inside,
            true => self.libraries[m.library].name.clone(),
            unread: Vec::new(),
            unread: Vec::new(),
            unread: Vec::new(),
            while let Some(&(k, next)) = path.last() {
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            })
            })
            })
            })
            }))
            };
            };
            };
            };
            };
        && let Err(why) = crate::names::Name::atom(seg)
        &self,
        &self,
        &self,
        &self,
        &self.project
        (!self.unread.is_empty()).then(|| {
        (0..self.libraries.len())
        (both && !look(inside.parent()?).is_some_and(|it| it.is_symlink())).then(|| {
        (found.into_iter().chain(above_the_real))
        (lib != m.library && !own.deps.contains(&lib)).then(|| {
        (lib == from || declares).then_some(lib)
        (paths.into_iter())
        (paths.into_iter())
        (Roots::of(self).holding(path)).map(|(library, _)| library)
        )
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
        .chain([PathBuf::from("X.antt")])
        .chars()
        .collect()
        .collect();
        .find(|&c| matches!(c, '/' | '\\' | ':') || !crate::token::is_name_char(c))
        .find(|candidate| {
        .into_iter()
        .map(Path::new);
        .map(|above| above.join(PROJECT_FILE))
        .map(|c| match c {
        .map(|file| dir.join(file))
        .or_else(|| project_file_above(&std::fs::canonicalize(written).ok()?));
        .then(|| format!("the name \"{shown}\" begins or ends with a space"))
        .unwrap();
        .unwrap_or_else(std::sync::PoisonError::into_inner)
        // (a bare name stands in the folder that the process runs in, which is in no library of this project)
        // (a resolver can be handed to another thread, and shared)
        // (a root holds `path` if it is `path` or a folder above it, so those are looked up; the empty root holds every path)
        // (a table of what is listed, so that the list is not searched)
        // (an index twice, and the library itself, in a list that is too long to be searched as it is)
        // (and no path of `a` begins with `c`, the library or that module, but in the text of `a`'s root)
        // (of each library, whether it is in `out`)
        // (sorted as paths, by component, a root comes right before what lies under it, so neighbors show whether
        // (the folder in which the file was named, and the one that holds it if that name is a link)
        // (the library's name alone is its root module's)
        // (what a plug-in gives below the top has no file)
        // (whether the texts of `by` write `name` for a library of that name: their own or a dependency, which is not mounted for them)
        // 0 = unvisited, 1 = on the path, 2 = done
        // a common prefix is not nesting
        // a file outside every library's src/ is no module
        // a library's name alone is its root module's, whose file is `src/Lib.antt`
        // a library's own module is named by its name in full
        // a module of `a` may be spelled like `c`, which `a` reaches and does not declare
        // a module whose first segment is the name of its own library is unusable, and so is one named like the
        // a path begins with a library's name: a module at the top of the importing library is none
        // a Rust caller can write any name into a `ModuleRef`: `path_of` makes no path from a name
        // a whole-project check takes dependencies first, whatever the file's order
        // acyclic (a session loads dependencies before dependents; the build will check them so)
        // an import cannot name a file outside src/, the same file under another spelling, or
        // an import names a module of the same library, from the library's name on
        // declares nothing, `app.Main` begins with no library in EVERY session
        // each library once, in the order in which the walk first meets it
        // found from a file two directories below it
        // is in scope, in the root's text
        // keys that antt does not read: collected, sorted, and put in words
        // lexically otherwise)
        // module name = path below src/, dotted
        // no library's source root may equal or contain another's: a file under both would be
        // no prefix there, and the hint says why
        // no project file above: fine, None
        // one name per module, the library's first
        // reachability is transitive: a dependency's dependency is a prefix in the session too
        // reserved words are ordinary segments (a library may have `Foundations/Type.antt`)
        // root's file; one named like another library is fine, a dependency too: it covers that library where it
        // strict deps: `other` is a library of the project but not declared by `app`, so it is
        // that would lead out of the library
        // the dependency's prefix reaches the dependency
        // the prelude's name
        // the rest of the name is still a module name
        // there is such a pair; the walk over all pairs only names the first in the file's order)
        // two modules of one session under two names (roots resolved on disk where they exist,
        // what a prefix means is the importing library's declaration alone: from `base`, which
        /// (a list as short as this is searched sooner than a sorted one is made)
        /// the `src/` root, absolute (or as absolute as the project file's own path)
        [folder.with_extension("antt"), inside]
        ]
        ]
        ] {
        ] {
        ] {
        ] {
        ] {
        ] {
        ]);
        ]);
        ]);
        ];
        ];
        _ => Ok(()),
        all.flat_map(|all| Vec::from_iter(all.iter().filter_map(moved)))
        antt_text::show::Mounts {
        apart.held_together().expect("disjoint roots");
        assert!(
        assert!(check_module_name("Foundations.Type").is_ok());
        assert!(check_module_name("Lin.V").is_ok());
        assert!(hint.contains(remedy), "{hint}");
        assert!(p.resolve(app, "base.F.deriving").is_err());
        assert!(p.resolve(app, "base.Prim.X").is_err());
        assert!(std::panic::catch_unwind(|| p.path_of(&outside)).is_err());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(diamond.reachable(0), vec![0, 2, 1, 3]);
        assert_eq!(diamond.reachable(1), vec![1, 3, 2]);
        assert_eq!(each, expected);
        assert_eq!(many, each);
        assert_eq!(p.libraries.len(), 1);
        assert_eq!(p.libraries[0].name, "lib");
        assert_eq!(p.libraries[0].src(), Some(&*dir.join("lib/src")));
        assert_eq!(p.library("base"), Some(base));
        assert_eq!(p.library("other"), Some(other));
        assert_eq!(p.module_of(&dir.join("Loose.antt")), None);
        assert_eq!(p.name_of(&vec_of_base), "base.Data.Vec");
        assert_eq!(p.reachable(app), vec![app, base]);
        assert_eq!(p.reachable(base), vec![base]);
        assert_eq!(p.resolve(app, "app.Main"), Ok(Some(main)));
        assert_eq!(p.resolve(app, "Data.Vec"), Ok(None));
        assert_eq!(p.resolve(app, "Main"), Ok(None));
        assert_eq!(p.resolve(app, "other.X"), Ok(None));
        assert_eq!(p.resolve(base, "app.Main"), Ok(None));
        assert_eq!(p.resolve(base, "Data.Vec"), Ok(None));
        assert_eq!(p.resolve(m.library, "Data.Nat"), Ok(None));
        assert_eq!(p.undeclared_hint(&vec_of_base), None);
        assert_eq!(q.check_order(), vec![2, 1, 0]);
        assert_eq!(q.reachable(0), vec![0, 1, 2]);
        assert_eq!(q.resolve(0, "c.K"), Ok(None));
        assert_eq!(q.usable_module(&m("c.K")), Ok(()));
        assert_eq!(r.check_order(), vec![0, 2, 3, 1]);
        assert_eq!(read(r#"{"name":"a","mounts":{}}"#).unread_note(), None);
        by_name: &crate::hash::TextMap<String, usize>,
        check_module_name(&m.name)?;
        check_module_name(import)?;
        check_segment(name, seg)?;
        const FEW: usize = 16;
        declared.sort();
        declared_named: impl FnOnce(&str) -> Option<usize>,
        Err(e) if !(nothing_is_there(&e) || is_closed(&e)) => {
        false => Err(std::io::Error::other("it is not a regular file")),
        false => path.parent()?,
        file::read(file, text)
        fn is_send_and_sync<T: Send + Sync>() {}
        for &dependency in self.libraries.iter().flat_map(|l| &l.deps) {
        for (folder, name) in below.into_iter().rev() {
        for (folder, text) in [
        for (i, ((a, a_src), pa)) in rooted().enumerate().filter(|_| nested) {
        for (k, root) in roots.iter().enumerate() {
        for (lib, name, usable) in [
        for (name, library) in [("app", app), ("base", base)] {
        for (project, needle) in [
        for bad in [
        for file in [
        for it in self.mounts.iter().filter(|it| it.by == it.library) {
        for plain in [project(&libraries), project(&twice)] {
        for root in 0..self.libraries.len() {
        for roots in [
        for seg in folders.split('.').filter(|s| !s.is_empty()) {
        from: usize,
        has_a_real_path(path)?;
        has_a_real_path(path)?;
        head: &str,
        if !rest.is_empty() {
        if head == ROOT_FILE || of_files && m.name.split('.').any(|name| name == ROOT_FILE) {
        if let (Some(all), Some(more)) = (&self.0, &other.0) {
        if let Err(why) = check_module_name(&m.name) {
        if let Some(all) = &self.0 {
        if let Some(cycle) = project.dependency_cycle() {
        if let Some(it) = self.mounts.iter().find(lost) {
        if let Some(why) = self.has_two_files(m, look) {
        if m.name.is_empty() {
        if m.name.is_empty() {
        if self.libraries[m.library].name == head {
        if self.mounts.is_empty() {
        if stem.is_empty() || (stem.split(separators)).any(|s| s.is_empty() || s.contains('.')) {
        import: &str,
        in_order.sort_unstable();
        Indexed {
        Indexed::new(self.project.clone())
        is_send_and_sync::<crate::session::ProjectModules>();
        is_send_and_sync::<Indexed>();
        it
        let (app, base, other) = (0, 1, 2);
        let (head, rest) = import.split_once('.').unwrap_or((import, ""));
        let (head, rest) = name.split_once('.').unwrap_or((name, ""));
        let (mut paths, mut places) = (BTreeSet::new(), BTreeSet::new());
        let (mut top, mut below) = (folder, Vec::new());
        let [_, inside] = Self::places_below(src, &m.name);
        let [beside, inside] = Self::places_below(src, &m.name);
        let [beside, inside] = Self::places_below(src, &m.name);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&elsewhere);
        let above = path.ancestors().chain([Path::new("")]);
        let above_the_real = real.and_then(|real| project_file_above(real.parent()?));
        let all = (self.0.iter()).map(|it| it.lock().unwrap_or_else(PoisonError::into_inner));
        let all = BTreeSet::from_iter(children.iter().flatten().map(String::as_str));
        let apart = of(&[("a", "s", &[]), ("b", "s2", &[])]);
        let bad = |what: String| format!("{}: {what}", project.file.display());
        let both = look(&beside).is_some() && look(&inside).is_some();
        let child = |it: &Mount| {
        let children = self.mounted_children();
        let declares = match deps.len() <= FEW {
        let deps = &self.project.libraries[from].deps;
        let deps = self.libraries[by].deps.iter();
        let deps = Vec::from_iter(self.libraries.iter().map(sorted));
        let diamond = of(&[
        let dir = std::env::temp_dir().join(format!("antt-project-many-{}", std::process::id()));
        let dir = std::env::temp_dir().join(format!("antt-project-test-{}", std::process::id()));
        let each = |&(name, src, deps): &(&str, &str, &[usize])| {
        let each: Vec<Option<ModuleRef>> = paths.iter().map(|path| p.module_of(path)).collect();
        let elsewhere = std::env::temp_dir().join(format!("antt-noproject-{}", std::process::id()));
        let expected = [
        let file = normalize(&self.file);
        let file = self.path_by(m, look)?;
        let file = src.join("Data").join("Vec").join("Base.antt");
        let folder = file.parent().unwrap_or(&file);
        let folder = name
        let folders = match file == inside {
        let found = file_for(&absolute(path)).map(|(file, _)| file);
        let grouped = self.grouped_mounts.get_or_init(|| {
        let head = m.name.split('.').next().unwrap_or(&m.name);
        let head = m.name.split('.').next()?;
        let hint = p
        let in_a_child = |it: &String| {
        let in_sight_by_its_name = |by: usize, name: &str| {
        let inside = folder.join(format!("{ROOT_FILE}.antt"));
        let it = what_is_at(path);
        let k = above
        let known = self.folders.entry(top.to_path_buf());
        let lib = *by_name.get(head)?;
        let lib = library(head)?;
        let library = |name: &str, deps: Vec<usize>| {
        let look = &mut |at: &Path| self.at(name, at);
        let lost = |it: &&Mount| it.by.max(it.library) >= self.libraries.len();
        let m = p.module_of(&file).expect("inside the library");
        let m = |name: &str| ModuleRef {
        let main = ModuleRef {
        let many = p.modules_of(paths.iter().map(|path| path.as_path()));
        let mount = |&k: &usize| &self.mounts[k];
        let mounted = BTreeSet::from_iter(self.mounts.iter().map(|it| (it.by, it.library)));
        let moved = |(path, (module, was)): (&PathBuf, &(String, _))| {
        let mut by_name = crate::hash::TextMap::default();
        let mut declared = Vec::from_iter(deps.map(|&it| self.libraries[it].name.clone()));
        let mut depth = 0_i64;
        let mut first_at = crate::hash::Map::default();
        let mut folder = src.to_path_buf();
        let mut i = 0;
        let mut in_order: Vec<&PathBuf> = roots.iter().collect();
        let mut libraries: Vec<Library> = (0..40)
        let mut listed = vec![false; self.libraries.len()];
        let mut listed = vec![false; self.libraries.len()];
        let mut out = vec![lib];
        let mut out: Vec<usize> = Vec::with_capacity(self.libraries.len());
        let mut own = vec![Vec::new(); self.libraries.len()];
        let mut p = read(r#"{"version":1,"name":"a","Mounts":0}"#);
        let mut placed = vec![false; self.libraries.len()];
        let mut real = known.or_insert_with(|| Self::real(top)).clone();
        let mut roots = held(&self.roots);
        let mut roots = Roots::of(self);
        let mut state = vec![0u8; self.libraries.len()];
        let mut twice = libraries.clone();
        let name = match name.strip_suffix(ROOT_FILE) {
        let name = stem.replace(separators, ".");
        let name = |it: &Mount| self.libraries[it.library].name.clone();
        let named = BTreeSet::from_iter(names.zip(0..));
        let names = project.libraries.iter().enumerate();
        let names = self.libraries.iter().map(|it| &*it.name);
        let nested = in_order.windows(2).any(|w| w[1].starts_with(w[0]));
        let of = |library, name: &str| {
        let of_files = self.libraries[m.library].src().is_some();
        let of_files: Vec<(&Library, &Path)> =
        let on_disk = [
        let other = over.filter(|file| resolved(file) != resolved(&self.file));
        let outside = ModuleRef {
        let outside = |l: &Library| {
        let over = (library.src()).and_then(|src| project_file_above(&resolved(src)));
        let own = &self.libraries[m.library];
        let own_other = ModuleRef {
        let p = of(&[
        let p = Project::locate(&file).unwrap().expect("found");
        let p = Project::read(&dir.join(PROJECT_FILE)).unwrap();
        let path = &absolute(path);
        let path = match (path.parent(), path.file_name()) {
        let path = project.path_by(&project.module_named(name)?, look)?;
        let paths = [
        let paths: Vec<PathBuf> = [
        let project = Project::read(&file)?;
        let project = self;
        let project = |libraries: &[Library]| Project {
        let project = |roots: &[&str]| Project {
        let q = of(&[("a", "s", &[1]), ("b", "t", &[2]), ("c", "u", &[])]);
        let r = of(&[
        let read = |text| Project::parse(Path::new("/nowhere/p.json"), text).unwrap();
        let real = std::fs::canonicalize(path).ok();
        let remedy = r#"add "other", with its folder, to "mounts" in p.json"#;
        let rest = folder.strip_prefix(above).expect("one of its ancestors");
        let root = self.roots[k].as_ref().expect("found by its root");
        let rooted = || of_files.iter().zip(&roots);
        let roots = roots.get_or_insert_with(|| Roots::of(&self.project));
        let roots: Vec<Option<PathBuf>> =
        let roots: Vec<PathBuf> = (of_files.iter().map(|(_, src)| resolved(src))).collect();
        let separators = ['/', std::path::MAIN_SEPARATOR];
        let Some((file, above)) = file_for(path) else {
        let Some(lib) = declared_named(head) else {
        let sorted = |it: &Library| BTreeSet::from_iter(it.deps.iter().copied());
        let src = dir.join("lib").join("src");
        let src = self.libraries[m.library]
        let src = self.libraries[m.library].src()?;
        let src = self.libraries[m.library].src()?;
        let stem = rel.to_str()?.strip_suffix(".antt")?;
        let told = |it: &Mount| (it.at.clone(), name(it));
        let unlike = { names }.all(|(k, l)| by_name.insert(l.name.clone(), k).is_none());
        let unread = self.unread.iter().map(|(library, key)| {
        let vec_of_base = ModuleRef {
        let what = antt_text::lexer::forbidden_what(c).unwrap_or_else(|| "a newline".into());
        libraries.push(library("apart", vec![]));
        libraries.push(library("odd", (0..20).chain([5, 5, 42]).collect()));
        libraries.push(library("top", (10..40).collect()));
        Library {
        library: impl FnOnce(&str) -> Option<usize>,
        library: impl FnOnce(&str) -> Option<usize>,
        listed[lib] = true;
        Looked(Some(Default::default()))
        m: &ModuleRef,
        match &self.by_name {
        match &self.by_name {
        match &self.source {
        match c {
        match look(&file)? {
        match m.name.is_empty() {
        name: &str,
        None
        Ok(())
        Ok((above || project.library_holding(path).is_some()).then_some(project))
        Ok(project)
        Ok(Some(ModuleRef {
        other.unwrap_or_else(|| self.file.clone())
        out
        out
        p.unread.push((Some("b".into()), "\u{2800}".into()));
        paths: impl IntoIterator<Item = &'p Path>,
        paths: impl IntoIterator<Item = &'p Path>,
        Project {
        Project::module_named_by(name, |head| self.library(head))
        Project::parse(file, &Project::text(file)?)
        real
        rest.components().all(|c| {
        return Err("an empty module name".into());
        return Err("an empty segment of a module's name".into());
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!(
        return Err(format!("`{name}` has an empty segment"));
        return Err(format!("`{name}` is not a module name: {why}"));
        return Some(format!(
        return Some(format!(
        Roots {
        self.by_name.is_some()
        self.libraries.iter().position(|l| l.name == name)
        self.modules_of([path]).pop().flatten()
        self.mounts.iter().map(child).collect()
        self.mounts.iter().zip(&children).find_map(|(it, child)| {
        self.path_by(m, &mut what_is_at)
        self.project
        self.project.usable_module(m)
        self.undeclared_hint_by(m, |head| self.library(head))
        Self::module_named_by(name, |head| self.library(head))
        Self::places_at(&folder)
        Self::resolve_by(import, |head| {
        Some((k, path.strip_prefix(root).ok()?.to_path_buf()))
        Some(look(&path).is_some())
        Some(match look(&beside).is_none() && look(&inside).is_some() {
        Some(ModuleRef {
        Some(ModuleRef { library, name })
        src: PathBuf,
        std::fs::canonicalize(p).unwrap_or_else(|_| p.to_path_buf())
        std::fs::create_dir_all(&elsewhere).unwrap();
        std::fs::create_dir_all(src.join("Data").join("Vec")).unwrap();
        std::fs::write(
        std::fs::write(&file, "").unwrap();
        std::os::unix::fs::symlink(dir.join("a/src/D"), dir.join("link")).unwrap();
        text_of(file).map_err(|e| format!("{}: cannot read the project file: {e}", file.display()))
        true => path,
        true => std::fs::read_to_string(file),
        twice.push(library("l3", vec![5]));
        while !self.folders.contains_key(top)
        while i < out.len() {
        while out.len() < self.libraries.len() {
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
        })
        })
        })
        })
        })
        })
        })
        })
        })
        })
        }))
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
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    (above.map(|it| (it, true))).or_else(|| Some((here()?, false)))
    (folder.ancestors().filter(stays_below))
    (it.filter(|_| counts), a_link && path.is_file())
    (text.chars())
    (text.starts_with(' ') || text.ends_with(' '))
    ) -> Option<ModuleRef> {
    ) -> Option<String> {
    ) -> Option<usize> {
    ) -> Result<Option<ModuleRef>, String> {
    ) -> Vec<Option<ModuleRef>> {
    ) -> Vec<Option<ModuleRef>> {
    // (A text writes a segment as it writes a name, bare or in `« »`. Only these can still be none, and to ask runs the lexer.)
    // (not `{text:?}`: that escapes by Rust's notion of what prints, which lets through a blank
    // (the loader takes the longest beginning of a `use` path that is a module, and would take `a.b.*` for this one)
    // `/`, `\` and `:`, which a path could use to leave the library. White space would also break
    // a segment is a run of the lexer's name characters, so that an `import` can write it, minus
    // such as U+2800 and every right-to-left letter)
    // the cache, which writes a constructor as `<data type> <constructor>` (crate::artifact, NAMES)
    ///
    ///
    ///
    /// # Panics
    /// ([`Project::name_of`]) wherever it can be imported at all.
    /// ([`Project::parse`]); a value that a host builds by hand can.
    /// (`"native-extensions": ["nat"]`). Whether a program has them, and whether each one's
    /// (`None`: the library's modules are no files)
    /// (The roots are resolved once for as long as this value is held, where [`Project::modules_of`] resolves them at each
    /// [`Indexed`] answers each question as [`Project`] does. The projects: a library that declares more than a short list
    /// [`Project::file`]), sorted within each file. They change nothing ([`Project::unread_note`])
    /// [`Project::module_named`], given [`Project::library`].
    /// [`Project::module_of`] for each of `paths`, in their order. The libraries' roots are resolved once for all of them,
    /// [`Project::modules_of`] says of each path what [`Project::module_of`] says of it by itself: in two libraries, in a
    /// [`Project::path_of`], by what `look` says.
    /// [`Project::read`], as if `file` held `text`.
    /// [`Project::resolve`], given how to find the library of a name among the library that the path is written in and what that declares.
    /// [`Project::undeclared_hint`], given [`Project::library`].
    /// [`Self::real`], once for each folder. One that is no link lies under its own name in the folder above it.
    /// [`what_is_at`] `path`, looked at for `module`.
    /// `antt-project.json` in its directory or above. `Ok(None)` when there is none; an `Err` names a
    /// `Err` says why; the session refuses such a file wherever it is reached and
    /// `Err`: it is no
    /// `Err`: the project file that [`Project::locate`] finds for `path`, or the one above the file that `path` leads to through links, cannot be read or is refused for its own text. Mounts are not followed.
    /// `Ok(None)`: the first segment is no such library. Strict deps follow: a library that `from`
    /// `p` with its symbolic links followed, or as it is if that cannot be done.
    /// `path` stands in, are resolved as the file system allows (so a path given through a link to a
    /// `self`, if its libraries' source roots lie apart and their dependencies form no cycle.
    /// A cycle among the libraries' declared dependencies, by name (closing on its first), if any. No project file has one
    /// A file belongs to the FIRST library, in the libraries' order, whose root holds it: with one root inside another (in
    /// a folder, so what an import read through one would be part of no library's check; through a
    /// A library of files under `src`, whose `mod` lines say what is a module: what a project file declares.
    /// A link to a regular file is a file.
    /// A project of `libraries`, each by its name, source root and dependencies.
    /// and a folder once for all the files in it.
    /// are, and supplies each module ([`crate::plugin::Plugin`], [`crate::plugin::WithPlugins`]). No key of the project
    /// by library, made when first asked, for one with many dependencies: those, sorted
    /// by library: the places in [`Project::mounts`] of those at the top of its tree
    /// by the host is not enabled.
    /// call: a check of a whole project asks once for each library.)
    /// can: then every question goes [`Project`]'s way
    /// cannot tell whose concern `path` is.
    /// could write ([`check_module_name`]: not `Prim…`), and its first
    /// Data.Vec` of its own module, a dependent's `import mathlib.Data.Vec`: [`Project::resolve`])
    /// declaration alone — itself and its declared dependencies — so that a module resolves its
    /// denied").
    /// dependencies before their dependents, otherwise as the file lists them. It is the order in which
    /// dependencies' modules already checked and cached (docs/packaging.md §4.3a "Names": one artifact per module).
    /// deps, docs/packaging.md §2.2); `None` otherwise.
    /// does not declare is none, and the session's refusal carries [`Project::undeclared_hint`].
    /// dotted name there; `None` when it lies in no library of this project. The root, and the FOLDER
    /// each library's place by its name. `None` where two bear one name, which no project file can say and a host's value
    /// either order), two libraries of one root, an empty root, a relative one, and a path that is a root. The oracle is a
    /// entry is a file or a symbolic link to one.
    /// Every library of the file in the order a check of the whole project takes them:
    /// file says this: it is for a library that a host adds to a [`Project`] as data.
    /// folder and through a link to that folder, and outside every library.
    /// folder is named by the real folder); `path`'s own last name is kept. A module is named by the
    /// For a "not found" of module `m`: when its first segment is the name of a library of this
    /// For each mount, if it lies in the tree of its own library: the whole name of the child that it is.
    /// for each root the first library that has it
    /// From an interface ([`crate::interface`]): its modules come as parts.
    /// From code: the plug-in that the host registers for the root of the library's name says what each module's children
    /// From files: the module `A.B` is the file `A/B.antt` under `src`. So it is for every library that is read from a
    /// holds, a chain, a library that nothing declares, a module named as a library; and the same with two libraries of
    /// If `m.name` fails [`check_module_name`] ([`Project::resolve`] never gives such a name).
    /// If no project file stands above `path` either way, the nearest one in the WORKING DIRECTORY or above it is taken, provided that the source root of one of its
    /// ignored, so a mistyped `"mounts"` leaves its library with no dependencies.
    /// imports identically in every session that loads it, whatever else the project file lists.
    /// is not looked at.
    /// its declared dependencies: indices into [`Project::libraries`], in the order written
    /// libraries holds `path` ([`Project::library_holding`]): a library's `src` may lie outside its project's folder, `"src": "../gen/l"`, and then nothing above its files says which
    /// libraries whose modules a session of `lib` can come to hold. A function of the libraries'
    /// Libraries with declared dependencies (docs/packaging.md §2.2): an import whose first
    /// link that leads back up it would have any number of names. Reading a FIFO would wait for ever.
    /// meet at it, so the module is loaded once.
    /// Module `m`'s NAME, `<library>.<module>`: what names it in every session that meets it, its
    /// module's name ([`check_module_name`]).
    /// modules are no files ([`Source::Plugin`]).
    /// name on (docs/packaging.md §2.2). What its first segment may name is decided by `from`'s own
    /// no extension. The files that govern the project's dependencies are not asked: what is not named here or
    /// Notes what `other` has noted.
    /// once a file's module is asked for: the libraries' roots as the file system resolved them then
    /// one name, which only a host's value can have.
    /// otherwise: the file is there, or reading it will say what is wrong ("not found", "permission
    /// own declarations only.
    /// own library's and a dependent's alike, in kernel names, messages, reports and the cache.
    /// path is no file (a link that leads to none, a FIFO, a socket, a device, a folder). `None`
    /// path is written and where it leads on disk. So a link can bring a library in, and cannot take one out.
    /// place of its entry under the root, as an `import` finds it ([`Project::path_of`]), whether that
    /// place: a folder between the source root and the file is a symbolic link, or what stands at its
    /// project file that exists but cannot be read. The folders above `path` are taken as it is written; if none of
    /// project file.
    /// project that `m`'s library does not declare, the likely intent and its remedy (strict
    /// project they belong to. One that holds `path` in no library is passed over: `path` is not its concern. One that cannot be read is an `Err`, as one above `path` is: antt
    /// Reads the project file at `file`, and the files of the projects that it mounts.
    /// requirements are named, is asked where a session is opened ([`crate::session::natives_of`]): this crate knows
    /// rest as the module's name in it. (A library's name alone is its root module's.) Whether there is such a module
    /// search of the roots one by one; and the index says what the project says.
    /// segment is not the name of its own library, with which every whole name of a module of that library begins. It may be
    /// segment names a declared dependency is that library's module, with one name from
    /// spelled like another library: it then covers that library where it is in scope, in its parent's text.
    /// stands in no project has the project of the folder that it really lies in.
    /// That both places have a file for `m`, if they do. (One behind a link to a folder is none.)
    /// The `src/` root under which its modules' files lie. `None`: they are no files ([`Source::Plugin`]).
    /// The axioms that the file accepts in every check of this project, by their whole names (`"axioms": ["lib.M.f"]`).
    /// The files that govern the project's dependencies are not asked.
    /// The first library whose `src/` holds `path`, and `path` below that root ([`Project::module_of`] says how the
    /// the gates refuse it, as for `src/Prim.antt`.
    /// the keys that antt does not read, each with the name of the mounted library in whose file it stands (`None`: in
    /// The libraries reachable from `lib` through declared dependencies, itself first — the
    /// The libraries that lie outside the project file's folder and on which another library depends. Outside: both as the
    /// The library named `head`, if it is `from` or one that `from` declares.
    /// The library named `name`, by position.
    /// The library whose `src/` holds `path`, whether or not its place there gives it a module name.
    /// The module that the path `import` names for a module of the library `from`: a path from a library's
    /// The module whose file lies at `rel` below the root of the library `library`.
    /// The native extensions that the file enables for every check of this project, as written
    /// The paths at which something else stands now, each with its module.
    /// The project file governing `path` (a source file or directory): the nearest
    /// The project file of `library`: the one over its source root, or else the one from which the project was read.
    /// The rest names the module in that library, so that a module can be imported by its name
    /// The two places for the file of the module `name`: beside the folder of its children, `A/B.antt`, and in it, `A/B/Lib.antt`.
    /// The two places for the file of the module whose children lie in `folder`.
    /// The walk that lists a library's modules ([`crate::session::module_files`]) descends no link to
    /// them has a project file, as the file system resolves its folder, so that a file reached through a link that
    /// they are reported. Where each is checked in a session of its own, that session then finds its
    /// two are resolved).
    /// Two spellings of one module in import lines (a library's `import
    /// What is wrong with [`Project::mounts`], if anything.
    /// What the name `name` ([`Project::name_of`]) stands for, if it begins with a library's name: that library, and the
    /// What to tell whoever wrote the files, if they hold a key that antt does not read: such a key is
    /// where it was read from
    /// Where libraries are mounted for the texts of `by`.
    /// where libraries are mounted for the texts of others, or for their own
    /// Where module `m`'s source lives, below the library's `src/` (whether or not the file exists). `None`: the library's
    /// wherever it is reached; strict deps; a library's name alone is its root module's; roots and dependencies that do not hold together.
    /// Whether anything stands at the place of the file of the module `name`. `None`: it has no such place.
    /// Whether the file that is module `m` can be a module at all: its name is one that a path
    /// Which module the source file `path` is: the library whose `src/` contains it and its
    /// Why module `m` cannot be read, where the reason is what stands on the way to its file or in its
    by_name: Option<crate::hash::TextMap<String, usize>>,
    c == '\n' || antt_text::lexer::is_forbidden(c)
    check_segment(segment, segment)
    children: std::sync::Arc<[(String, String)]>,
    declared: std::sync::Mutex<crate::hash::Map<usize, std::sync::Arc<[usize]>>>,
    e.kind() == std::io::ErrorKind::PermissionDenied
    first_at: crate::hash::Map<PathBuf, usize>,
    fn a_file_is_of_the_first_library_whose_root_holds_it() {
    fn clone(&self) -> Indexed {
    fn declared_named(
    fn dependencies_between_libraries() {
    fn deref(&self) -> &Project {
    fn file_of(&self, library: &Library) -> PathBuf {
    fn held_together(self) -> Result<Project, String> {
    fn holding(&mut self, path: &Path) -> Option<(usize, PathBuf)> {
    fn module_named_by(
    fn named_below((library, rel): (usize, PathBuf)) -> Option<ModuleRef> {
    fn of(libraries: &[(&str, &str, &[usize])]) -> Project {
    fn of(project: &Project) -> Roots {
    fn parse_locate_and_map_modules() {
    fn places_at(folder: &Path) -> [PathBuf; 2] {
    fn places_below(src: &Path, name: &str) -> [PathBuf; 2] {
    fn real(p: &Path) -> PathBuf {
    fn real_folder(&mut self, folder: &Path) -> PathBuf {
    fn resolve_by(
    fn text(file: &Path) -> Result<String, String> {
    fn the_index_answers_as_the_project_does() {
    fn the_modules_of_many_paths_are_those_of_each() {
    fn undeclared_hint_by(
    Folder {
    folders: crate::hash::Map<PathBuf, PathBuf>,
    for c in p.components() {
    for seg in name.split('.') {
    for_themselves: std::sync::Arc<[(String, String)]>,
    grouped_mounts: std::sync::OnceLock<GroupedMounts>,
    if (seg == "_" || seg.starts_with('?'))
    if let Some(c) = seg
    if let Some(c) = text.chars().find(|&c| hidden(c)) {
    if name.is_empty() {
    if name.split('.').next() == Some("Prim") {
    if seg == "*" {
    if seg == "deriving" {
    if seg.contains(antt_text::atoms::HOLE) {
    if seg.is_empty() {
    if segment.contains('.') {
    if segment.is_empty() {
    Interface { file: PathBuf },
    let a_link = it.is_some_and(|it| it.is_symlink());
    let above = project_file_above(written)
    let counts = a_link || path.extension().is_some();
    let here = || project_file_above(&std::env::current_dir().ok()?);
    let mut out = PathBuf::new();
    let p = absolute(p);
    let shown = written_out(&name.to_string_lossy());
    let Some(text) = name.to_str() else {
    let stays_below = |above: &&Path| {
    let written = match path.is_dir() {
    lock.lock()
    match std::fs::canonicalize(place) {
    match std::fs::metadata(file)?.is_file() {
    matches!(e.kind(), NotFound | NotADirectory)
    Ok(())
    Ok(())
    out
    p.symlink_metadata().ok().map(|it| it.file_type())
    Plugin,
    project: Project,
    pub at: String,
    pub axioms: Vec<String>,
    pub by: usize,
    pub deps: Vec<usize>,
    pub file: PathBuf,
    pub fn check_order(&self) -> Vec<usize> {
    pub fn library(&self, name: &str) -> Option<usize> {
    pub fn library_holding(&self, path: &Path) -> Option<usize> {
    pub fn locate(path: &Path) -> Result<Option<Project>, String> {
    pub fn module_named(&self, name: &str) -> Option<ModuleRef> {
    pub fn module_of(&self, path: &Path) -> Option<ModuleRef> {
    pub fn modules_of<'p>(
    pub fn name_of(&self, m: &ModuleRef) -> String {
    pub fn of_files(name: impl Into<String>, src: impl Into<PathBuf>, deps: Vec<usize>) -> Library {
    pub fn outside_dependencies(&self) -> Vec<usize> {
    pub fn parse(file: &Path, text: &str) -> Result<Project, String> {
    pub fn path_of(&self, m: &ModuleRef) -> Option<PathBuf> {
    pub fn reachable(&self, lib: usize) -> Vec<usize> {
    pub fn read(file: &Path) -> Result<Project, String> {
    pub fn resolve(&self, from: usize, import: &str) -> Result<Option<ModuleRef>, String> {
    pub fn src(&self) -> Option<&Path> {
    pub fn undeclared_hint(&self, m: &ModuleRef) -> Option<String> {
    pub fn unread_note(&self) -> Option<String> {
    pub fn usable_module(&self, m: &ModuleRef) -> Result<(), String> {
    pub libraries: Vec<Library>,
    pub library: usize,
    pub library: usize,
    pub mounts: Vec<Mount>,
    pub name: String,
    pub name: String,
    pub native_extensions: Vec<String>,
    pub source: Source,
    pub unread: Vec<(Option<String>, String)>,
    pub(crate) fn a_file_of(&self, name: &str, project: &Project) -> Option<bool> {
    pub(crate) fn absorb(&self, other: &Looked) {
    pub(crate) fn at(&self, module: &str, path: &Path) -> Option<std::fs::FileType> {
    pub(crate) fn changed(&self) -> Vec<(PathBuf, String)> {
    pub(crate) fn dependency_cycle(&self) -> Option<Vec<String>> {
    pub(crate) fn has_two_files(&self, m: &ModuleRef, look: &mut Look<'_>) -> Option<String> {
    pub(crate) fn ill_mounted(&self) -> Option<String> {
    pub(crate) fn library(&self, name: &str) -> Option<usize> {
    pub(crate) fn module_named(&self, name: &str) -> Option<ModuleRef> {
    pub(crate) fn modules_of<'p>(
    pub(crate) fn mounted_children(&self) -> Vec<Option<String>> {
    pub(crate) fn mounts_of(&self, by: usize) -> antt_text::show::Mounts {
    pub(crate) fn names_differ(&self) -> bool {
    pub(crate) fn new(project: Project) -> Indexed {
    pub(crate) fn no_module_file(&self, m: &ModuleRef, look: &mut Look<'_>) -> Option<String> {
    pub(crate) fn noted() -> Looked {
    pub(crate) fn own_file_is_read(path: &Path) -> Result<(), String> {
    pub(crate) fn path_by(&self, m: &ModuleRef, look: &mut Look<'_>) -> Option<PathBuf> {
    pub(crate) fn resolve(&self, from: usize, import: &str) -> Result<Option<ModuleRef>, String> {
    pub(crate) fn undeclared_hint(&self, m: &ModuleRef) -> Option<String> {
    pub(crate) fn usable_module(&self, m: &ModuleRef) -> Result<(), String> {
    roots: std::sync::Mutex<Option<Roots>>,
    roots: Vec<Option<PathBuf>>,
    std::fs::canonicalize(p).unwrap_or_else(|_| normalize(p))
    std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf())
    top: Vec<Vec<usize>>,
    type Target = Project;
    use std::io::ErrorKind::{NotADirectory, NotFound};
    use std::path::Component;
    use super::*;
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    },
    };
    };
    };
#[allow(clippy::type_complexity)]
#[cfg(test)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
#[derive(Clone, Default)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! are, the moment it has to read a second file. There is no manifest-free mode: a file is checked as the module that the project file found by walking up from it, or else from the
//! collected ([`Project::unread_note`]). A file imports modules of its own project and of those that its project mounts; any other is an error that names it.
//! line, the language server — reads to learn which LIBRARIES exist and where their sources
//! nothing here runs (an action gets its inputs on its command line).
//! The format is a few lines of JSON, `antt-project.json`, one file for each project (`project/file.rs`). Any key that antt does not read is ignored, and
//! The project file (docs/packaging.md §2.2, §3.3): what an out-of-Bazel `antt` — the command
//! working directory ([`Project::locate`]), makes it, or not at all (`crate::session::resolver_for`). Inside a Bazel action
/// ([`antt_text::lexer::is_forbidden`]: one that is not drawn, or changes how its neighbors are),
/// (`"Thm.antt\u{200b}"`).
/// (A clone begins with nothing asked. The tables stand behind locks, and not in cells, so that a resolver can be shared
/// [`check_module_name`]'s test of `seg`, one segment of `name`, which holds no dot. The error quotes `name`.
/// `Err` if the system cannot say where `place` is, as with a real path that is too long, unless nothing lies there or the way [`is_closed`]. It would be compared as it is written, and could pass for another.
/// `Err` says what is wrong.
/// `p` as the file system resolves it (symlinks followed) when it exists, else [`normalize`]d —
/// `p` made absolute and lexically normalized (`.` dropped, `..` folded), for comparing roots.
/// `text` with each such character, quote and backslash written out.
/// A [`Project`] that keeps what every import asks: which library has a name and, once a library is asked about, which
/// a dangling link of that name cannot be read, and is not passed over for a project file further up; nor is a place at which a look fails, unless the way [`is_closed`]. A folder that
/// A module's address: its library (by position in the project) and its dotted name — its path
/// answers, and one that was not finished was not put in: so the next question is answered as if the first had not been asked.
/// below the library's `src/` with `/` read as `.` and the `.antt` suffix dropped; a file `Lib.antt` ([`ROOT_FILE`]) is named by
/// between threads.)
/// dependencies.
/// each part first. A text with a dot in it is refused. `check_module_name` also refuses `Prim` as a first segment, and this call does not. `Err` says what is wrong.
/// file system resolved it when it was first wanted ([`Project::modules_of`]).
/// files stand beside it. Any other module may have its file in its folder under this name too.
/// For an editor ([`Looked::noted`]): each path that was looked at for a module's file, with the module and what stood there. `None`: not the same at each look. Copies share it.
/// For the texts of the library `by`, the library `library` is mounted at the path `at`: they write `at` for its name, which they cannot write. It is `by` itself or one of its dependencies. What
/// is open to its parent and the modules below that, and they name the modules of the libraries that it declares as
/// its folder. So the library's ROOT module, whose file is `src/Lib.antt`, has the empty name.
/// libraries for each question. It owns its project, so that no library can be added behind its tables.
/// libraries it declares or reaches. Each method answers as the [`Project`] method of that name does, which walks the
/// lies on the way to `at` need be no module. But a path below `by`'s own is a child in its tree, once the module above declares it. The imports and `use` lines that a host states go by names; a leaf that it lends to a term goes by mounts, or by names if no text wrote it.
/// name would wait for ever.
/// not UTF-8, it holds a newline or a character no antt text may hold
/// of its modules' names, its root module is named as the library, its modules form a tree in which a child that is not `pub`
/// or it begins or ends with a space. The name is shown with each such character written out
/// Says what stands at a path, as [`what_is_at`] does, or did earlier in the run.
/// The advice for a file that can be no module.
/// The file of a library's root module, less `.antt`: `src/Lib.antt`.
/// The key under which the file names the axioms that it accepts.
/// The key under which the file names the native extensions that it enables.
/// The mounts, grouped for [`Indexed::mounts_of`].
/// The nearest `antt-project.json` in `folder` or above it. Whatever bears the name is the project file: a folder or
/// the one notion of "the same root" this module compares by.
/// The project file to read for `path`, which is absolute so that the search passes the working directory's ancestors. `false`: it was found from the working directory, and may not include `path`.
/// The project file's name, looked for in the file's directory and each ancestor, and else in the working directory and each of its ancestors ([`Project::locate`]).
/// the rest of the path leaves again by a `..` does not stand above it: `/work`, in `/work/../lone`.
/// The root module is named as the library, and its `mod` lines declare the modules whose
/// The source roots of a project's libraries, in the libraries' order, and the folders asked about so far, each as the
/// The text of the project file at `file`. Only a regular file, or a link to one, is opened: to read a pipe of that
/// What `lock` guards, also after a thread has panicked while it held the lock. Each table of [`Indexed`]'s only keeps
/// What a check goes by at a path: what stands there, of a folder only whether it is a link; and whether a link leads to a file.
/// What is wrong with `name`, a file's or a directory's, if a reader cannot take it in by eye: it is
/// What stands at `p`; a link there is not followed.
/// Where a library's modules come from. Everything else about a library is the same for both: its name is the first segment
/// Whether `e` says that a folder on the way may not be searched. Either nothing beneath it opens, or it lies above the working directory, where no author of a project has put it.
/// Whether `e` says that nothing lies at a path, and not that the system could not look.
/// Whether `name` is a dotted module name that a text can write: one or more segments, each a name
/// Whether `segment` may stand as one segment of a module's name: what [`check_module_name`] asks of each segment, for a host that builds a name from its own parts and checks
/// Whether a reader cannot take `c` in by eye.
/// with no path separator in it, so that an import can never name a file outside the library.
fn absolute(path: &Path) -> PathBuf {
fn check_segment(name: &str, seg: &str) -> Result<(), String> {
fn file_for(path: &Path) -> Option<(PathBuf, bool)> {
fn has_a_real_path(place: &Path) -> Result<(), String> {
fn held<T>(lock: &std::sync::Mutex<T>) -> std::sync::MutexGuard<'_, T> {
fn hidden(c: char) -> bool {
fn is_closed(e: &std::io::Error) -> bool {
fn normalize(p: &Path) -> PathBuf {
fn nothing_is_there(e: &std::io::Error) -> bool {
fn project_file_above(folder: &Path) -> Option<PathBuf> {
fn resolved(p: &Path) -> PathBuf {
fn stood(path: &Path, it: Option<std::fs::FileType>) -> Stood {
fn text_of(file: &Path) -> std::io::Result<String> {
fn written_out(text: &str) -> String {
impl Clone for Indexed {
impl Indexed {
impl Indexed {
impl Library {
impl Looked {
impl Project {
impl Roots {
impl std::ops::Deref for Indexed {
mod file;
mod tests {
pub const AXIOMS: &str = "axioms";
pub const NATIVE_EXTENSIONS: &str = "native-extensions";
pub const PROJECT_FILE: &str = "antt-project.json";
pub const ROOT_FILE: &str = "Lib";
pub enum Source {
pub fn check_module_name(name: &str) -> Result<(), String> {
pub fn check_module_segment(segment: &str) -> Result<(), String> {
pub fn unreadable_name(name: &std::ffi::OsStr) -> Option<String> {
pub struct Library {
pub struct ModuleRef {
pub struct Mount {
pub struct Project {
pub(crate) const RENAME_OR_MOVE: &str = "; rename or move the file";
pub(crate) fn what_is_at(p: &Path) -> Option<std::fs::FileType> {
pub(crate) struct Indexed {
pub(crate) struct Looked(Option<Arc<Mutex<BTreeMap<PathBuf, (String, Option<Stood>)>>>>);
pub(crate) type Look<'a> = dyn FnMut(&Path) -> Option<std::fs::FileType> + 'a;
struct GroupedMounts {
struct Roots {
type Stood = (Option<std::fs::FileType>, bool);
use std::collections::{BTreeMap, BTreeSet};
use std::path::{Component, Path, PathBuf};
use std::sync::{Arc, Mutex, PoisonError};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
