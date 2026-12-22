












































































































                        unread.get_or_insert(format!("{} ({e})", folder.display()));
                    (files.map(|it| Ok((folder.join(it?.file_name()).into(), at)))).collect()
                    (Ok(short), Ok(long)) => all.files.extend(short.into_iter().chain(long)),
                    .modules
                    .next();
                    .range::<str, _>((Included(&*past), Unbounded))
                    _ => all.unlisted.push(at),
                    _ => read(share),
                    Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(Vec::new()),
                    false => format!("{library}\0"),
                    files.into_iter().flatten().map(|it| it.0).collect()
                    let files = files_in(&folder).inspect_err(|e| {
                    let files = std::fs::read_dir(self.all[at as usize].dir.join(folder))?;
                    let folder = b.dir.join(CARRIED);
                    long => long,
                    note_a_copy(&mut met, (&mut room, 0), place);
                    part => real.push(part),
                    places.push(at);
                    Some(Ok(it)) => it.join().unwrap_or_else(|it| std::panic::resume_unwind(it)),
                    std::path::Component::ParentDir => drop(real.pop()),
                    true => format!("{library}/"),
                    unread.get_or_insert(e);
                    });
                "antt: {why}. What this check refuses may be refused for that alone: run it again"
                "cannot read checked files from {}: it or its `long` folder is, contains or lies inside the cache directory {} or its `long` or `records` folder (following symbolic links). antt writes there, and must never write a directory that it only reads: list directories outside the cache directory",
                "{modules:?} {under:?} {name}"
                "{}. What {} rests on is not here what it was in its own step: what this check was handed was not made from one state of the sources",
                &self.items.get(name(it))?,
                .collect()
                .collect(),
                .collect(),
                .collect(),
                .filter(|(b, _)| b.archive.is_some() && b.may_state_hashes())
                .filter_map(|(folder, at)| folder.as_ref().map(|_| at))
                .filter_map(|(name, it)| Some((*name, it.stated?)))
                .is_some_and(|it| it == mark.as_bytes())
                .map(|(_, at)| at)
                .map(|(share, begun)| match begun {
                .piece(0, mark.len())
                // (one that cannot be read counts as damaged)
                // (the names that begin with the library's and a dot stand together, and `/` follows the dot)
                any.push(at);
                archive: None,
                assert!(lower.holders(name).map(|b| &b.dir).eq(each), "{name}");
                b.dir.display(),
                by_library.values_mut().for_each(|places| places.push(at));
                cache.dir.display()
                continue;
                continue;
                crate::artifact::head_of(archive.open(FileBelow::Checked(name))?.1)
                crate::carried::DISAGREE,
                dir: Default::default(),
                ends.clone()
                Err(e) => return Err(e),
                Err(e) => {
                Err(e) if e.kind() == std::io::ErrorKind::Interrupted => {}
                Err(e) if e.kind() == std::io::ErrorKind::NotFound => copies -= 1,
                false => 2 * got,
                file.ok()?.read_exact(&mut piece).ok()?;
                file.read_exact(&mut piece).ok()?;
                file.seek(std::io::SeekFrom::Start(from)).ok()?;
                g,
                held,
                if places.last() != Some(&at) {
                it,
                let each = all.iter().filter(|b| b.may_hold(name)).map(|b| &b.dir);
                let file = archive.open_from(FileBelow::Checked(name), from);
                let folder = std::path::Path::new(CARRIED);
                let library = library_of(name);
                let list = |folder: &std::path::Path| -> std::io::Result<Vec<_>> {
                let long = match list(&folder.join("long")) {
                let mut file = std::fs::File::open(&self.path).ok()?;
                let past = match name.len() > library.len() {
                let places = (by_library.entry(library.into())).or_insert_with(|| any.clone());
                let unread = |_: &_| below.could_not_read(&format_args!("the hashes of {name}"));
                match (list(folder), long) {
                match part {
                may_hold(modules, under, name),
                modules: modules.iter().map(|m| m.to_string()).collect(),
                name(it)
                next = b
                None => {
                note_a_loan(&mut met, (lent, place));
                Ok(0) => return Ok(got),
                Ok(length) => note_a_copy(&mut met, (&mut room, length), place),
                Ok(more) => got += more,
                put(&dir, "theirs");
                put(own, "ours");
                read.inspect_err(unread).ok()
                room.resize(wanted, 0);
                room.try_reserve(wanted - room.len())?;
                Some(archive) => archive.parts(),
                super::remove_the_parts(&dir).expect("removed");
                table,
                true => whole.min(got + got.max(1 << 20)),
                under: under.iter().map(|u| u.to_string()).collect(),
                |open: &std::fs::File| (open.metadata()).is_ok_and(|it| Some(number(it)) == now());
                }
                }
                }
                }
                }
                })
                };
                };
                };
            "a", "a.x", "a.y.z", "a-b", "a-b.x", "a/", "ab.x", "b", "c.x", "",
            "cannot read checked files from directories outside the cache directory: a symbolic link on the path of {}, or of a folder in it, leads nowhere, so antt cannot tell what it would write and what it would only read: remove the link, or make what it points to",
            && !self.is_everywhere(name)
            && self
            (&[""], &[], "std", false),
            (&["R.C.f"], &["R.C.g."], "R.C.g.Met", true),
            (&["R.C.f"], &[], "R.C.f.Met", false),
            (&["std"], &["std."], "std", true),
            (&["std"], &["std."], "std.Vec", true),
            (&["std"], &[], "std", true),
            (&["std"], &[], "std.Vec", false),
            (&["std"], &[], "stdx", false),
            (&[], &[""], "anything.at.all", true),
            (&[], &["std"], "stdx.Vec", true),
            (&[], &["std."], "std", false),
            (&[], &["std."], "std.Vec.Lemmas", true),
            (&[], &["std."], "stdx.Vec", false),
            (&[], &[], "std", false),
            (&[][..], &["std."][..], "std.Vec", true),
            (b.archive.is_none() && b.is_a_steps()).then(open)
            (entries.map(|it| it.file_name().to_string_lossy().into())).collect()
            (folder.iter()).all(|it| it.as_ref().map_or(unheld, stayed))
            (place, read)
            (Vec::from_iter(begun).into_iter())
            ))
            )),
            ));
            ));
            );
            *room = self.bytes(file)?;
            ..Lower::asked_in((Arc::clone(&self.all), Arc::clone(&self.folders)), order)
            ..Lower::of(&opts.cache_below)
            ..ReadFrom::at(&cache.second_place_of(name))
            .filter(|read| !matches!(read, Err(e) if e.kind() == std::io::ErrorKind::NotFound))
            .map(|read| {
            .map_err(|e| format!("{}: {e}", folder.display()))
            .may_hold(name)
            .then(|| (pack, file.place_in(&b.dir).display().to_string()))
            // (the length may be false, so no more is zeroed ahead than 1 MiB, or than has come)
            [] => content.to_string(),
            all
            all => format!("{content} {}", super::hash_of_axioms(all).to_hex()),
            all,
            all.extend(module.map(str::to_string));
            all.files.sort_unstable();
            any: any.into(),
            archive: None,
            archived: (self.archive.clone()).map(|archive| (archive, name.into())),
            archived: None,
            assert_eq!(
            assert_eq!(names(&dir), [super::CARRIED]);
            assert_eq!(names(&dir.join(super::CARRIED)), [left]);
            assert_eq!(put_there, ends);
            below("0", &["a.x", "a-b.x"], &[]),
            below("1", &["b"], &["a."]),
            below("2", &names, &[]),
            below("3", &[], &[""]),
            below("4", &["a", "ab.x", "c.x"], &[]),
            below: false,
            below: true,
            beneath,
            body: None,
            by_library: Arc::new(by_library),
            bytes => crate::artifact::Header::parse(&bytes?),
            crate::report::say(format_args!(
            damaged: Arc::clone(&self.damaged),
            damaged: Default::default(),
            dir.display()
            dir: dir.into(),
            Err(_) => return None,
            Err(e) if e.kind() == std::io::ErrorKind::NotFound => continue,
            Err(e) if matches!(e.kind(), NotFound | NotADirectory) => {}
            false => Vec::new(),
            FileBelow::Checked(name) => Cache::file_in(dir.to_path_buf(), name, ".oantt"),
            FileBelow::Part(name) => Cache::file_in(carried(), name, ".oantt"),
            FileBelow::Records(name) => Cache::file_in(dir.join("records"), name, ".decls.oantt"),
            FileBelow::Rests(name) => Cache::file_in(carried(), name, RESTS),
            FileBelow::Sum => carried().join("sum"),
            fits: true,
            folders,
            for &at in &*self.with_folders {
            for name in names.into_iter().chain(["a.q", "d"]) {
            for part in not_there.into_iter().rev() {
            helpers: 0,
            helpers: self.helpers,
            if !b.under.is_empty() {
            if let Some(lent) = archive.and_then(|it| it.lend(name).or_else(|| afar(it))) {
            if room.len() < wanted {
            items: Items::of(&own),
            let afar = |it| crate::carried::shelf::Afar::part(it, name, below);
            let archive = below[place as usize].archive.as_ref();
            let b = &all[at];
            let begin = |share| std::thread::Builder::new().spawn_scoped(s, move || read(share));
            let begun = (shares.enumerate()).map(|(n, it)| (it, (n > 0).then(|| begin(it))));
            let entries = std::fs::read_dir(dir).expect("a folder").flatten();
            let folder = dir.join(super::CARRIED);
            let here = match &b.archive {
            let module = name.to_str().and_then(|it| it.strip_suffix(".oantt"));
            let mut all = InFolders::default();
            let mut next = b.modules.first();
            let name = it.ok()?.file_name();
            let now = || std::fs::metadata(b.dir.join(CARRIED)).ok().map(number);
            let open = || (room.next()).and_then(|_| std::fs::File::open(b.dir.join(CARRIED)).ok());
            let place = b.checked_file_of(name);
            let put_there = super::put_the_parts(&dir, |own| {
            let read = CachedFile::read(&place, head_alone, allow_holes);
            let stayed =
            let wanted = match got < whole {
            limits: None,
            limits: self.limits,
            limits: Some(opts.limits),
            listed: Arc::clone(&self.listed),
            listed: Default::default(),
            match below[place as usize].bytes_in(FileBelow::Part(name), &mut room) {
            match reader.read(&mut room[got..]) {
            met.push((std::mem::take(room).into(), place));
            modules: modules.iter().map(|m| m.to_string()).collect(),
            names.extend(here.into_iter().map(|name| (name.into(), *place)));
            natives: natives.collect(),
            None => crate::artifact::read_head(&self.path),
            None => Ok(()),
            None => std::fs::metadata(&self.path).map(|met| met.is_file().then_some(met.len())),
            None => std::fs::metadata(file.place_in(&b.dir)).map(|_| ()),
            None => std::fs::read(&self.path),
            None => std::fs::read(file.place_in(&self.dir)),
            None => {
            Ok(length) => return length.map(|length| (place, length)),
            over_interfaces: false,
            over_interfaces: self.over_interfaces,
            over_interfaces: table.rests().over_interfaces(),
            own,
            path: FileBelow::Checked(name).place_in(&self.dir),
            path: path.to_path_buf(),
            return None;
            return Ok(room.len());
            return Some(format!(
            return Some(nowhere(&b.dir));
            return Some(real);
            room.shrink_to_fit();
            room.truncate(length);
            second: false,
            second: false,
            second: true,
            self.piece(from, bytes)
            Some((archive, name)) => Ok(Some(archive.open(FileBelow::Checked(name))?.0)),
            Some((archive, name)) => read_whole(&**archive, FileBelow::Checked(name)),
            Some((archive, name)) => {
            Some((archive, name)) => {
            Some(archive) => archive.open(file).map(|_| ()),
            Some(archive) => read_whole(&**archive, file),
            Some(crate::carried::holds(
            Some(it) => Err(format!(
            stated: (sorted.iter())
            stated: among(&self.stated),
            stating: (all.iter().zip(0..))
            std::fs::create_dir_all(&folder).expect("a folder");
            std::fs::write(folder.join(file), "").expect("written");
            sum: crate::judged::half(bytes),
            super::Below {
            true => format!("{:?} {:?} ", b.modules, b.under).into_bytes(),
            under: under.iter().map(|u| u.to_string()).collect(),
            unread: Arc::clone(&self.unread),
            unread: Default::default(),
            while let Some(name) = next {
            whole: among(&self.wholes)?,
            wholes: sorted.iter().map(|(name, it)| (*name, it.whole)).collect(),
            with_folders: (folders.iter().zip(0..))
            |(b, at): &(&Below, u32)| b.archive.is_some() || self.folders[*at as usize].is_some();
            |all: &[(_, Digest)]| Some(all[all.binary_search_by_key(&name, |it| it.0).ok()?].1);
            }
            }
            }
            }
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
        !mark.is_empty()
        &(*self.0).as_ref()[self.1.clone()]
        &self,
        &self,
        &self,
        &self.all
        (*all).as_ref().get(at.clone())?;
        (all, files): (&[A], usize),
        (all, folders): (Arc<[Below]>, Arc<[Option<Option<std::fs::File>>]>),
        (below.stating(name)).any(|b| !looked_for(b).is_err_and(absent))
        (have.map(|it| it.1)).chain(listed.unlisted.iter().copied())
        (met, copies, unread)
        (names, unread)
        (places.iter().map(|&at| &self.all[at])).filter(move |b| b.may_hold(name))
        (r.pos == bytes.len()).then(|| Stated {
        (remove_the_parts(dir).and_then(|()| std::fs::rename(new.join(CARRIED), &folder)))
        (self.all.iter().zip(&*self.folders)).all(|(b, folder)| {
        (self.archive.as_ref()).is_none_or(|archive| archive.has_rests())
        (self.everywhere).contains(name.split_once('.').map_or(name, |(library, _)| library))
        (self.items.get(name)).is_some_and(|stated| stated.whole == whole)
        (self.own, self.natives, self.beneath) = Default::default();
        (self.stating.iter().copied().chain(folders)).map(|at| &self.all[at as usize])
        (under_a_plugin || self.interface && !super::is_builtin_module(name))
        )
        **self == **other
        .find(|(_, read)| !absent(read))
        .map(|b| {
        // (an archive may give its names in order, and this sort merges runs)
        // (one byte more, for the read that meets the end)
        // (the system may let a process open only a few files, and the check needs some to read with)
        ] {
        ];
        ];
        all.extend(header.ok().map(|it| (it.stated.module, p)));
        all.extend(names);
        all.extend_from_within(..);
        all: Arc<dyn AsRef<[u8]> + Send + Sync>,
        at: std::ops::Range<usize>,
        below.could_not_read(&format_args!("a part of module {name} ({e})"));
        copies += more;
        crate::artifact::shown_under(content, (&head, length), |from, bytes| {
        Err(e) => Err(e),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => Ok(()),
        Err(e) if e.kind() == std::io::ErrorKind::NotFound => return Ok(all),
        failed = failed.or(unread);
        failed = failed.or(unread);
        false
        false => path,
        file: FileBelow<'_>,
        folders.iter().map(|folder| resolved(folder)).collect()
        for &place in places {
        for (b, place) in steps {
        for (ends, left) in [(Ok(()), "ours"), (Err("failed".to_string()), "theirs")] {
        for (lower, all) in [(lower.with_last(last), &turned[..]), (lower, &all)] {
        for (modules, under, name, held) in [
        for at in order {
        for it in std::fs::read_dir(&cache.dir).ok()? {
        format!(
        from: u64,
        g: &antt_terms::Globals,
        if (read.iter()).any(|r| written.iter().any(|w| r.starts_with(w) || w.starts_with(r))) {
        if let Ok(mut real) = std::fs::canonicalize(up) {
        if self.unread.set(why.clone()).is_ok() {
        if up.is_symlink() {
        Items {
        Lent(Arc::clone(&self.0), from + at.start..from + at.end, None)
        Lent(Arc::new(bytes), all, None)
        let (head, length) = (self.head().ok()?, self.length().ok()??);
        let (length, mut reader) = archive.open(file)?;
        let (mut met, mut room, mut unread) = (Vec::new(), Vec::new(), None);
        let (mut names, mut unread) = (PartNames::new(), None);
        let (own, beneath) = crate::carried::read_rests(&mut r, module).ok()?;
        let (pack, why) = crate::records::Pack::of_a_read(b.bytes(file), name, library);
        let (shares, read) = (all.chunks(all.len().div_ceil(threads).max(1)), &read);
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let absent = |e: std::io::Error| e.kind() == std::io::ErrorKind::NotFound;
        let all = 0..bytes.len();
        let all = [
        let all = all.collect::<std::io::Result<Vec<_>>>()?.into_iter();
        let all = self.all.iter().zip(&*self.folders);
        let all = std::fs::read_dir(folder)?.map(|entry| Ok(entry?.path()));
        let among =
        let below = |dir: &str, modules: &[&str], under: &[&str]| super::Below {
        let carried = || dir.join(CARRIED);
        let dir = std::env::temp_dir().join(format!("antt-one-folder-{}", std::process::id()));
        let file = FileBelow::Records(name);
        let file = FileBelow::Rests(name);
        let first = all.next()?;
        let folder = |b: &Below| {
        let folders = below.iter().map(folder).collect();
        let folders = self.folders_with(FileBelow::Rests(name));
        let from = &listed.files[listed.files.partition_point(|it| it.0 < place)..];
        let from = self.1.start;
        let have = from.iter().take_while(move |it| it.0 == place);
        let header = match std::fs::read(&p) {
        let holds = match b.may_state_hashes() {
        let holds = |it| {
        let is_one =
        let last = |b: &super::Below| ["0", "3"].iter().any(|it| b.dir.ends_with(it));
        let listed = self.listed.get_or_init(|| {
        let looked_for = |b: &Below| match &b.archive {
        let lower = super::Lower::of(&all);
        let may_hold = |modules: &[&str], under: &[&str], name: &str| {
        let mut all = (below.stating(name).map(|b| b.bytes(FileBelow::Rests(name))))
        let mut all = crate::hash::TextSet::default();
        let mut any = Vec::new();
        let mut by_library: BTreeMap<String, Vec<usize>> = Default::default();
        let mut copies = places.len();
        let mut got = 0;
        let mut order: Vec<usize> = (0..self.len()).collect();
        let mut piece = vec![0; bytes];
        let mut r = crate::records::Reader { bytes, pos: 0 };
        let mut reader = self.open(file)?.1;
        let mut room = 0..128;
        let mut turned = all.to_vec();
        let name = summed(name);
        let name = |it| crate::artifact::item_name(g, it);
        let named = items.iter().map(|(name, rests)| (summed(name), rests));
        let names = [
        let names = |dir: &std::path::Path| -> Vec<String> {
        let natives = r.str().ok()?.split_whitespace().map(str::to_string);
        let number = |it: std::fs::Metadata| (it.dev(), it.ino());
        let one = first.filter(|first| all.all(|other| other.as_ref() == Some(first)));
        let place = file.place_in("".as_ref()).into_os_string();
        let places = places.map_or(&*self.any, |places| places);
        let places = self.by_library.get(library_of(name));
        let plain = all.filter(|(b, folder)| b.archive.is_none() && folder.is_none());
        let put = |dir: &std::path::Path, file: &str| {
        let read = one.and_then(|bytes| Stated::read(&bytes, name, content));
        let Some(archive) = &self.archive else {
        let Some(read) = all(&[b.dir.clone(), b.dir.join("long")]) else {
        let sorted: std::collections::BTreeMap<_, _> = named.collect();
        let states = |b: &Below| b.bytes(FileBelow::Rests(name)).is_ok();
        let threads = 1 + self.helpers.min(7).min(files / 128);
        let whole = usize::try_from(length.saturating_add(1)).unwrap_or(usize::MAX);
        let why = format!("{what} could not be read");
        long => long?,
        loop {
        Lower {
        Lower {
        Lower {
        Lower::asked_in((below.into(), folders), (0..below.len()).collect())
        match &self.archive {
        match &self.archived {
        match &self.archived {
        match &self.archived {
        match &self.archived {
        match came.find(|it| holds(*it) != Some(true)) {
        match place.length() {
        match rests_on {
        match self {
        met.into_iter().for_each(|it| note_a_loan(&mut all, it));
        mut came: impl Iterator<Item = antt_terms::globals::ItemRef>,
        name.len() <= Cache::LONGEST_NAME_SPELLED && !self.0.contains(name)
        names.sort();
        None
        None => Box::new(std::fs::File::open(file.place_in(&b.dir)).ok()?),
        None => met.push((bytes, place)),
        None => {
        not_there.extend(up.components().next_back());
        Ok(()) => std::fs::remove_dir_all(old),
        Ok(reader)
        order.sort_by_key(|&at| last(&self[at]));
        order: Vec<usize>,
        plain.map(|(b, _)| b.dir.clone()).collect()
        r.str().ok().filter(|of| *of == content)?;
        read: impl Fn(&[A]) -> B + Sync,
        ReadFrom {
        ReadFrom {
        ReadFrom {
        return (own, in_own);
        return Some(nowhere(&cache.dir));
        room.try_reserve_exact(whole.saturating_sub(room.len()))?;
        self
        self
        self.all.iter().zip(0..).filter(is_one)
        self.archive.is_some() || self.dir.join(CARRIED).is_dir()
        self.below
        self.below && (self.archived.is_some() || !plain.iter().any(|dir| self.lies_in(dir, name)))
        self.fits
        self.fits &= self.sum == sum;
        self.items.get(name)
        self.modules.contains(name) || self.under.iter().any(|begins| name.starts_with(&**begins))
        self.modules.contains(name) || self.under.iter().any(|begins| name.starts_with(&**begins))
        self.path == Cache::file_in(dir.to_path_buf(), name, ".oantt")
        self.path.clone()
        self.path.display()
        self.second
        self.stating(name).any(|b| b.may_hold(name) && states(b))
        self.unread.get().map(String::as_str)
        Some([holds, b.bytes(FileBelow::Sum).ok()?].concat())
        Some(archive) => archive.open(file).ok()?.1,
        Some(Lent(all, at, None))
        Some(Listed(all))
        Some(piece)
        Some(read.unwrap_or_default())
        Some(Rests {
        Some(same) => same.1 = place,
        Some(same) => same.1 = place,
        std::io::copy(&mut (&mut reader).take(from), &mut std::io::sink())?;
        std::io::Result::Ok(all.filter(|path| path.extension().is_some_and(|e| e == "oantt")))
        std::thread::scope(|s| {
        super::found::file(&self.path)
        table: &crate::elab::Table,
        true
        true => std::path::Path::new("."),
        turned.sort_by_key(last);
        use std::io::Read;
        use std::io::{Read, Seek};
        use std::ops::Bound::{Included, Unbounded};
        use std::os::unix::fs::MetadataExt as _;
        why.is_none()
        write!(f, "{} bytes", self.len())
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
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
    #[allow(clippy::type_complexity)]
    #[test]
    #[test]
    #[test]
    (all, failed)
    (all, failed)
    (below.holders(name))
    (below.iter().filter(|b| b.may_hold(name))).find_map(|b| {
    ) -> Lower {
    ) -> Option<Lent> {
    ) -> Result<(), String> {
    ) -> std::io::Result<Box<dyn std::io::Read + '_>> {
    ) -> Vec<B> {
    // (the empty path is the working directory's, as it is where a file is opened in it)
    // (the end of the path that does not exist holds no link, so there a `..` takes away the name before it)
    ///
    /// # Errors
    /// (Of two under one name, the later counts.)
    /// [`Cache::second_place_of`]
    /// [`FileBelow::Part`]
    /// [`FileBelow::Rests`]
    /// [`Lower::folders_with`]
    /// [`Lower::of`], for a check under `opts`.
    /// [`Lower::unread`]
    /// `None`: no directory below has such a file for the module `name` (a folder goes by [`Lower::folders_with`]). One state of the sources gives one such file. So where two differ, or one cannot be read, nothing is
    /// `None`: the directory cannot be listed.
    /// `NotFound` if it has no such file. An error, of this call or of the reader, counts as the same error of a file in a directory. So a
    /// `read` of `all` in shares, in their order: one on this thread, and one more thread for each 128 `files`, up to 7 and to `helpers`.
    /// `Some`: the files are read from this, and none is opened under `dir`. Messages and reports still name each file by
    /// a hash of the file that states it
    /// A place in a cache's own directory.
    /// A reader of the file from its byte `from` on, with the errors of [`Archive::open`]. An archive that can begin there need not read what lies before.
    /// and every module whose name begins with one of these, character for character (write the dot)
    /// And it may hold every module whose name begins with one of these, character for character. Write the dot: `std.` is
    /// Another check has begun to write its parts where this one's are to go. The folder is then one check's alone: this one's, or the other's if this one fails.
    /// As [`Own::shows`], but one that this check stops, or that has a refused declaration and no checked file, is left out, with what is shown only through it or named below it, and the parts are written. It is not left out if a module that stays shown passes it on, mentions its items, or lies above or below it. It is no root of an interface.
    /// at the module's second place in the cache's own directory ([`Cache::second_place_of`])
    /// by library: the places of those that may hold a module of it, in the order in which they are asked
    /// By place: the directory's folder of parts, if it had one when this was made, held open if that could be done. No part is read from a folder that came later.
    /// directory: `<dir>/<module's name>.oantt`, or under `<dir>/long/` for a long name. It lies apart from the cache's
    /// each file's place in a directory ([`FileBelow::place_in`]), with the directory's place in the list; sorted
    /// each item's name and what it rests on, until [`Stated::of_its_items`]
    /// for as long as the session that the check hands back is in use. (A small part takes fewer reads if it is lent.)
    /// How long the file is. `None`: what lies there is no file.
    /// how many threads beside the caller's may read ([`Lower::in_shares`])
    /// in a directory below the cache, and not in the cache's own
    /// It fits only if it has the hash that the module's line states.
    /// its place under `dir`, and `dir` must still lie apart from the cache: give the archive's own path.
    /// Libraries, by name, that every step is handed: nothing of them is carried. (Of a library of texts only an interface carries anything.)
    /// library `std` is `std` among `modules` and `std.` here.)
    /// Lower modules, by their whole names, all of whose `pub` names the steps above are to have, though no own module passes them on ([`crate::carried`]).
    /// module whose checked file cannot be read is checked from its source, and nothing is said.
    /// one sum of all the parts and hashes that the step wrote
    /// one that was replaced and made again is seen. `unheld`: the answer for one that could not be held open.
    /// own directory: a session is refused if it is that directory, lies inside it or holds it, through whatever
    /// Reads the file into the front of `room` and gives its length. What follows in `room` is left over from earlier files.
    /// Set once a part was not as it was written. The sum of its step does not tell, so what the check has concluded from the parts is not to be kept.
    /// So many `bytes` of the file, from its byte `from` on.
    /// sorted by [`summed`] of the name, each with [`Rests::whole`]
    /// stated that fits, and the module's checked file is refused. `content`: [`Stated::tie`] of the checked file, with which such a file begins.
    /// string is the beginning of every name. (A library's root module has the library's bare name. So all of a
    /// symbolic link or `..` it is named.
    /// the archive that holds it, and the module's name ([`Below::archive`])
    /// the beginning of `std.Vec` and of neither `std` nor `stdx.Vec`, and `std` is the beginning of all three. The empty
    /// The bytes `at` of `all`, which must give the same bytes each time. `None`: it has not so many.
    /// The bytes `at` of these, which have them.
    /// The bytes of the file's head ([`crate::artifact::read_head`]).
    /// The content hash of a checked file, with the axioms that its head lists: what it passes on can take one up, and leave the content as it is.
    /// The directories of the others.
    /// The directory (with an `archive`, only a name for it). A module's checked file lies in it where [`Cache::path_of`] puts it in a cache of that
    /// The file's bytes.
    /// The file's true length in bytes, and a reader that ends where the file ends. A file may be opened several times in one check.
    /// The first part, folder of parts, or file of a lower step that could not be read. The next read may go through, so what the check has concluded from the parts is not to be kept.
    /// the hash of what this module's items rest on, as its step stated it
    /// The index gives what a look at each directory gives, in the order asked for.
    /// the limits of the check that reads these directories; `None` where no item is loaded from them
    /// the modules that it may hold, each by its name
    /// The names of the modules of which it has a [`FileBelow::Part`]. It is asked for no other module's part.
    /// the native extensions of all that the module reached
    /// the part of this module that a step carried ([`super::CheckOptions::carry`])
    /// The part of this module, if the archive holds it in memory or has it mapped. Then it is not copied, and only what the check needs of it is read.
    /// The place, as a datum of a message: the text that [`Self::display`] gives, and no path that anything could be written to.
    /// The place, for a message.
    /// The place, for a report ([`super::ModuleReport::checked_file_at`]): a copy, which the session keeps no hold of.
    /// the places of the archives that may state hashes
    /// The places of the folders of parts that may have `file`. They are listed once, when this is first asked: a step puts its folder in place whole ([`put_the_parts`]).
    /// the places of the folders that could not be listed
    /// the places of the steps whose parts lie in a folder
    /// the same with [`Rests::stated`], of those that have it
    /// the same, for any other library
    /// The same, with those for which `last` holds asked last.
    /// these, each by its name
    /// They have the default stack, so `read` must not recurse deeply.
    /// this module's checked file ([`Cache::path_of`])
    /// this module's record pack ([`Cache::records_path_of`])
    /// Those that may hold the module `name`.
    /// Those that may state hashes for the module `name`.
    /// Those that were steps' when this was made, each with its place.
    /// To be asked of a step's alone: a plain directory answers yes too.
    /// What a directory may hold.
    /// What is carried is an interface ([`crate::interface`]): an edit of an abstract body in a module at or below one of `shows` that this step checks does not move it. Only a check that is told to take interfaces takes its parts.
    /// What is carried is not written, but handed back ([`super::LibraryChecked::handed_back`]): for a host that keeps it in an [`Archive`].
    /// What the file shows its readers, if its content hash is `content`.
    /// what they mention of other modules
    /// Where a check with the cache directory `dir` writes this file.
    /// Whether [`Archive::open_from`] begins anywhere at little cost. Then the head and the index of a part that it does not lend are read at once, and the rest as it is needed,
    /// Whether [`Self::of`] gives something. No file is read.
    /// Whether each of `folders` is still the one at its path. A step replaces its folder by a rename ([`put_the_parts`]), and a new folder cannot take the inode of one that is held open, so
    /// Whether it has any [`FileBelow::Rests`]. If not, it is asked for none. (One that may have some is asked for those of every lower module.)
    /// whether it is stated of the very file
    /// Whether it is the file of which [`mark_of`] gave `mark`. Only its first two lines are read.
    /// Whether it is the place of the checked file of the module `name` in the directory `dir`.
    /// Whether it is the place of the module `name` in a directory below that is none of `plain`.
    /// Whether it lies in a directory below the cache, which the session does not write.
    /// Whether nothing lay at the place of the module `name`. (Of a long name it cannot tell.)
    /// Whether one that may hold the module `name` states hashes for it, and so has written its file.
    /// whether that check takes interfaces
    /// Whether the checked file of the module `name` may be taken from here.
    /// Whether the item called `name` is stated to rest on `whole`.
    /// Whether the module `name` can come as a part to the steps above. An interface also holds parts of texts.
    /// Whether the module `name` is one of them.
    /// Whether these items of the module, which have just come in or got their bodies, the lower first, rest on what is stated of them.
    /// Whether this is the output of a lower step of a build, and not a cache of the host's own, whose files are judged as the check's own are.
    /// Without the lists that only the module's turn reads.
    [(hash >> 64) as u64, hash as u64]
    all
    all.shrink_to_fit();
    all.sort();
    all: Arc<[Below]>,
    allow_holes: bool,
    allow_holes: bool,
    any: Arc<[usize]>,
    Arc<dyn AsRef<[u8]> + Send + Sync>,
    archived: Option<(Arc<dyn Archive>, Box<str>)>,
    below: &[Below],
    below: &Lower,
    below: &Lower,
    below: &Lower,
    below: bool,
    below: Option<&Lower>,
    by_library: Arc<BTreeMap<String, Vec<usize>>>,
    bytes.try_reserve_exact(usize::try_from(length).unwrap_or(usize::MAX))?;
    cache: &Cache,
    cache: Option<&Cache>,
    Checked(&'a str),
    crate::artifact::has_its_sum(&head).then_some(())?;
    dir.join(format!("{CARRIED}.{which}.{}.{now:x}", std::process::id()))
    dir: &std::path::Path,
    files: Vec<(std::ffi::OsString, u32)>,
    fn a_directory_may_hold_the_modules_named_and_those_whose_names_begin_so() {
    fn a_folder_of_parts_is_one_checks_alone() {
    fn asked_in(
    fn begins_anywhere(&self) -> bool {
    fn bytes_in(&self, file: FileBelow<'_>, room: &mut Vec<u8>) -> std::io::Result<usize> {
    fn checked_file_of(&self, name: &str) -> ReadFrom {
    fn deref(&self) -> &[Below] {
    fn deref(&self) -> &[u8] {
    fn eq(&self, other: &Lent) -> bool {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn folders_with(&self, file: FileBelow<'_>) -> impl Iterator<Item = u32> {
    fn from(bytes: Vec<u8>) -> Lent {
    fn get(&self, name: &str) -> Option<Rests> {
    fn has_rests(&self) -> bool {
    fn lend(&self, _module: &str) -> Option<Lent> {
    fn may_state_hashes(&self) -> bool {
    fn of(items: &[(String, Rests)]) -> Items {
    fn open(&self, file: FileBelow<'_>) -> std::io::Result<(u64, Box<dyn std::io::Read + '_>)>;
    fn open_from(
    fn parts(&self) -> Vec<String>;
    fn piece(&self, from: u64, bytes: usize) -> Option<Vec<u8>> {
    fn read(bytes: &[u8], module: &str, content: &str) -> Option<Stated> {
    fn stating(&self, name: &str) -> impl Iterator<Item = &Below> {
    fn the_index_gives_the_directories_that_may_hold_a_module() {
    folder: &std::path::Path,
    folders: Arc<[Option<Option<std::fs::File>>]>,
    for (met, more, unread) in below.in_shares((&places, listed.len()), read) {
    for (names, unread) in below.in_shares((&steps, archives), of) {
    for b in below {
    for p in long {
    for place in own.into_iter().chain(lower) {
    for up in whole.ancestors() {
    head_alone: bool,
    head_alone: bool,
    if !absent(&in_own) {
    if all.len() == 1 && copies > 1 {
    if let Some(e) = unread {
    items: Items,
    let (all, unread) = copies_of(below, names, name);
    let (length, mut reader) = archive.open(file)?;
    let (mut all, mut copies, mut failed) = (Vec::new(), 0, None);
    let (new, folder) = (beside_the_parts(dir, "new"), dir.join(CARRIED));
    let (steps, mut all, mut failed) = (Vec::from_iter(below.steps()), Vec::new(), None);
    let _ = std::fs::remove_dir_all(new);
    let all = |folders: &[std::path::PathBuf]| -> Option<Vec<std::path::PathBuf>> {
    let archives = steps.len() - below.with_folders.len();
    let cache = cache.filter(|_| !below.is_empty())?;
    let file = FileBelow::Part(name);
    let files = |folder: &std::path::Path| {
    let from = &names[names.partition_point(|it| *it.0 < *name)..];
    let hash = crate::judged::half(name.as_bytes());
    let head = crate::artifact::head_of(reader).ok()?;
    let in_own = CachedFile::read(&own, head_alone, allow_holes);
    let listed = &from[..from.partition_point(|it| *it.0 == *name)];
    let long = match files(&folder.join("long")) {
    let lower = below.into_iter().flat_map(|below| below.holders(name));
    let lower = lower.map(|b| b.checked_file_of(name));
    let mut all = Vec::from_iter(short);
    let mut bytes = Vec::new();
    let mut lines = head.split(|byte| *byte == b'\n');
    let mut not_there = Vec::new();
    let mut places = Vec::from_iter(listed.iter().map(|it| it.1));
    let now = now.map_or(0, |since| since.as_nanos());
    let now = std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH);
    let nowhere = |dir: &std::path::Path| {
    let number = lines.find_map(|line| line.strip_prefix(b"--@ part "))?;
    let of = |b: &Below| {
    let of = |steps: &[(&Below, u32)]| {
    let old = beside_the_parts(dir, "old");
    let own = cache.map(|cache| ReadFrom::at(&cache.path_of(name)));
    let own = ReadFrom::at(&cache.path_of(name));
    let path = match path.as_os_str().is_empty() {
    let put = write(&new).and_then(|()| {
    let read = |places: &[u32]| {
    let reader: Box<dyn std::io::Read> = match &b.archive {
    let short = files(folder)?.filter_map(|p| Some((p.file_stem()?.to_str()?.to_string(), p)));
    let Some(written) = all(&cache.folders()) else {
    let whole = std::path::absolute(path).unwrap_or_else(|_| path.to_path_buf());
    library: &str,
    listed: Arc<std::sync::OnceLock<InFolders>>,
    match met.iter_mut().rev().find(|it| *it.0 == room[..length]) {
    match met.iter_mut().rev().find(|it| it.0 == bytes) {
    match std::fs::rename(dir.join(CARRIED), &old) {
    matches!(read, Err(Err(e)) if matches!(e.kind(), NotFound | NotADirectory))
    name.split_once('.').map_or(name, |(library, _)| library)
    name: &str,
    name: &str,
    name: &str,
    name: &str,
    name: &str,
    names: &[(Box<str>, u32)],
    names_of_parts(below).0
    None
    None
    Ok(all)
    Ok(bytes)
    Part(&'a str),
    path: std::path::PathBuf,
    places.dedup();
    places.extend(below.folders_with(FileBelow::Part(name)));
    places.sort_unstable();
    pub archive: Option<Arc<dyn Archive>>,
    pub dir: std::path::PathBuf,
    pub everywhere: std::collections::BTreeSet<String>,
    pub fn holds(&self, name: &str) -> bool {
    pub fn may_hold(&self, name: &str) -> bool {
    pub fn new(
    pub fn place_in(self, dir: &std::path::Path) -> std::path::PathBuf {
    pub hands_back: bool,
    pub interface: bool,
    pub modules: std::collections::BTreeSet<String>,
    pub modules: std::collections::BTreeSet<String>,
    pub parts: Vec<(String, Vec<u8>)>,
    pub rests: Vec<(String, Vec<u8>)>,
    pub shows: std::collections::BTreeSet<String>,
    pub shows_if_filed: std::collections::BTreeSet<String>,
    pub under: Vec<String>,
    pub under: Vec<String>,
    pub(crate) fn at(path: &std::path::Path) -> ReadFrom {
    pub(crate) fn bytes(&self) -> std::io::Result<Vec<u8>> {
    pub(crate) fn bytes(&self, file: FileBelow<'_>) -> std::io::Result<Vec<u8>> {
    pub(crate) fn could_not_read(&self, what: &dyn std::fmt::Display) {
    pub(crate) fn display(&self) -> std::path::Display<'_> {
    pub(crate) fn fits(&self) -> bool {
    pub(crate) fn folders_have_stayed(&self, unheld: bool) -> bool {
    pub(crate) fn head(&self) -> std::io::Result<Vec<u8>> {
    pub(crate) fn held_to(mut self, sum: u128) -> Stated {
    pub(crate) fn holders<'b>(&'b self, name: &'b str) -> impl Iterator<Item = &'b Below> {
    pub(crate) fn holds(
    pub(crate) fn in_a_message(&self) -> Box<crate::matter::FilePath> {
    pub(crate) fn is_a_second_place(&self) -> bool {
    pub(crate) fn is_a_steps(&self) -> bool {
    pub(crate) fn is_a_steps(&self, plain: &[std::path::PathBuf], name: &str) -> bool {
    pub(crate) fn is_everywhere(&self, name: &str) -> bool {
    pub(crate) fn is_marked(&self, mark: &str) -> bool {
    pub(crate) fn is_there(below: &Lower, name: &str) -> bool {
    pub(crate) fn lacks(&self, name: &str) -> bool {
    pub(crate) fn length(&self) -> std::io::Result<Option<u64>> {
    pub(crate) fn lies_below(&self) -> bool {
    pub(crate) fn lies_in(&self, dir: &std::path::Path, name: &str) -> bool {
    pub(crate) fn may_carry(&self, name: &str, under_a_plugin: bool) -> bool {
    pub(crate) fn of(below: &[Below]) -> Lower {
    pub(crate) fn of(below: &Lower, name: &str, content: &str) -> Option<Stated> {
    pub(crate) fn of(cache: &Cache) -> Option<Listed> {
    pub(crate) fn of_a_check(opts: &super::CheckOptions, table: &crate::elab::Table) -> Lower {
    pub(crate) fn of_its_items(mut self) -> Stated {
    pub(crate) fn plain(&self) -> Vec<std::path::PathBuf> {
    pub(crate) fn rests_of(&self, name: &str) -> Option<Rests> {
    pub(crate) fn says(&self, name: &str, whole: Digest) -> bool {
    pub(crate) fn second_place(cache: &Cache, name: &str) -> ReadFrom {
    pub(crate) fn shown(&self, content: &str) -> Option<crate::artifact::Shown> {
    pub(crate) fn steps(&self) -> impl Iterator<Item = (&Below, u32)> {
    pub(crate) fn stretch(&self, at: std::ops::Range<usize>) -> Lent {
    pub(crate) fn tie(content: &str, rests_on: &[super::RestedOn]) -> String {
    pub(crate) fn told(&self) -> std::path::PathBuf {
    pub(crate) fn unread(&self) -> Option<&str> {
    pub(crate) fn with_last(&self, last: impl Fn(&Below) -> bool) -> Lower {
    pub(crate) helpers: usize,
    pub(crate) Option<Arc<crate::carried::shelf::Afar>>,
    pub(super) beneath: Vec<crate::carried::Beneath>,
    pub(super) damaged: Arc<std::sync::OnceLock<()>>,
    pub(super) fits: bool,
    pub(super) fn in_shares<A: Sync, B: Send>(
    pub(super) fn one_wrote(&self, name: &str) -> bool {
    pub(super) limits: Option<antt_terms::store::Limits>,
    pub(super) natives: Vec<String>,
    pub(super) over_interfaces: bool,
    pub(super) own: Vec<(String, Rests)>,
    pub(super) sum: u128,
    put
    read_below(below, name, head_alone, allow_holes).unwrap_or((own, in_own))
    reader.read_to_end(&mut bytes)?;
    Records(&'a str),
    Rests(&'a str),
    second: bool,
    Some(whole)
    stated: Box<[([u64; 2], Digest)]>,
    stating: Arc<[u32]>,
    std::ops::Range<usize>,
    std::str::from_utf8(number).ok()?.parse::<u64>().ok()
    steps.map(of).collect()
    String::from_utf8(crate::artifact::seal_of(file)?.to_vec()).ok()
    Sum,
    type Target = [Below];
    type Target = [u8];
    unlisted: Vec<u32>,
    unread: Arc<std::sync::OnceLock<String>>,
    use std::io::ErrorKind::{NotADirectory, NotFound};
    use std::io::ErrorKind::{NotADirectory, NotFound};
    wholes: Box<[([u64; 2], Digest)]>,
    with_folders: Arc<[u32]>,
    write: impl FnOnce(&std::path::Path) -> Result<(), String>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
#[cfg(test)]
#[cfg(test)]
#[derive(Clone)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Debug, Default)]
#[derive(Debug, Default)]
#[derive(Debug, Default)]
) -> (ReadFrom, Read) {
) -> (Vec<Met>, Option<std::io::Error>) {
) -> Option<(crate::records::Pack, String)> {
) -> Option<(ReadFrom, Read)> {
) -> Option<(ReadFrom, u64)> {
) -> Result<(), String> {
) -> std::io::Result<Vec<(String, std::path::PathBuf)>> {
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//! [`ReadFrom::told`], for the report: two lines of the session call it, one for a module that was visited and one for a root that stands as
//! alone can see. It opens the file for reading and shows the place in a message. One door gives the path out,
//! Checked files that a check reads where they lie and never writes: [`super::CheckOptions::cache_below`].
//! judged, and a test counts. But for that door and the text of a message, no code outside this module can get that path.
//! NOTHING BELOW IS WRITTEN. Two things see to it. Whatever the session writes, renames or removes, it does at a path
//! read in the code, and no type says it. And the place where a file was FOUND is a [`ReadFrom`], whose path this module
//! that [`Cache::path_of`] or [`Cache::records_path_of`] made, or at another place in the cache's own directory: that is
///
/// ([`Cache::LONGEST_NAME_SPELLED`]), by its head. (Such a file with a damaged head names nobody. Whoever imports its module by its whole name still meets it at its place, and
/// ([`crate::carried`]): a part of the module `M` lies there where `M`'s checked file would lie in a cache of that folder.
/// ([`crate::carried`], THE RULE).
/// [`crate::artifact::seal_of`] the checked file that begins with `file`, as a line of the record keeps it.
/// [`crate::judged::half`] of an item's name, for tables that hold very many.
/// [`note_a_copy`], of bytes that are held already.
/// [`parts_of`], and the first read that failed, of which nobody is told.
/// [`read_first`], of the directories `below` alone. `None`: none of them has a file.
/// [`Stated::of`] makes one, by reading the files. Whoever judges the module's checked file may skip its reads of parts only with
/// `path` as the system resolves it: made absolute, with the links on it followed as far as it exists. `None` if a link on
/// A copy counts as an earlier one only if all the bytes that are held of it are that one's. Where all of several copies are equal, two are given, so that they are held to all that several parts are held to.
/// A directory of checked files beneath the cache ([`super::CheckOptions::cache_below`]), and the modules whose files may be
/// A name in `dir` that no other check uses, for a folder of parts that is coming or going. A check that is killed can leave one behind; nothing reads it.
/// A stretch of bytes that somebody else holds. Of a part that is held without its clusters, the way to them.
/// All of them, in the order of the host's list.
/// are [`Cache::folders`], and those below that are held against them are each directory and its `long`. (A few system calls for each,
/// file goes by its head.) `None`: one of them states no sum.
/// file: read by offset, as `FileExt::read_at` does. A panic in it ends the check. Its files must not change while a check runs.
/// folder below that it reads, through whatever symbolic link or `..` each is named; or a link on the path of one leads
/// How the name of a file ends that lies beside a step's parts and states what the items of one of the step's own modules rest on
/// is told that it cannot be used.) `Err`: a read failed, so the list may lack a file.
/// It is asked from several threads. So two readers must not share a position in a
/// it leads nowhere: what is made there later would lie where the link points, and not where the path says.
/// lies there under the name of another module is never opened, and a check looks into no more directories for a module
/// marker in the cache's own directory hides a bad file below it. (In a check that could hold a part the caller looks again, below alone, for
/// no file or cannot be looked at.
/// not by two places that ask the same question. (A file that stands has no judge in this run: the loader reads the value when it is first wanted, [`crate::by_need::Loader::hold_late`].)
/// Notes that `place` holds the first `length` bytes of `room`. It is later than any place noted for the same bytes. New bytes are taken out of `room`.
/// nowhere, so that this cannot be told. (A bind mount is not seen through.) The session writes the one and must never
/// once a session. A `records` folder below is not among them: a link from there to the cache's own only shows a run its own packs.)
/// One of the files that a check may look for in a [`Below`].
/// own, and that read's error.
/// permission, is something that was met.
/// Puts a step's folder of parts into `dir`, whole or not at all, in place of whatever lies there. `write` is given a directory of its own, and fills the folder of parts in that.
/// So two checks at once never write into one folder.
/// some modules: `read_for_the_visit` in session/files.rs.) With the place where it was met; where no place has a file, the cache's
/// taken from it. A module is looked for in it only if it may hold the module ([`Below::may_hold`]). So a file that
/// Takes the folder of parts out of `dir` by one rename, so that its sum never lies over only some of its files.
/// than may hold it.
/// The `mod` lines above the module `name` that its part in `b` states as not `pub` ([`crate::artifact::Stated::part`]). It reads the head of the part alone. `None`: that cannot be read, or is damaged.
/// The bytes of the files that a step would have written into its folder of parts, each with its module's name. [`FileBelow::Sum`] is the host's to make.
/// The checked file of the module `name`, from the first place that has a file: its place in `cache`'s own directory,
/// The checked files or parts in `folder`, each with the name of its module. A file says whose it is by its name; one whose module's name is too long to spell
/// The directories below, with an index by library, so that a look for a module does not ask each of them.
/// The files of a [`Below`], kept by the host in a form of its own. What it gives is judged as a file in a directory is.
/// The folder of a directory of checked files in which the PARTS lie that its writer carried of the modules below its own
/// the module's file, be it valid, stale, damaged or a source-only marker, and no later place is looked at: so a
/// The modules for which something lay in a cache's own directory when it was listed.
/// The modules of which the directories `below` hold a part; and the first folder that could not be listed, of which nobody is told.
/// The names of modules, sorted: a row for each directory that holds a part of the module, with the directory's place in a list.
/// The parts of the module `name` in the directories `below`, without repeats, in the order in which the list first has them. [`Below::may_hold`] is not asked: it names the
/// The place of a module's checked file, for reading alone.
/// The record pack of the module `name` of `library`, from the first directory of `below` that may hold the module and has a usable one; and the file's place, as text for a message.
/// The sums that the lower steps state of what they carry ([`FileBelow::Sum`]), each with what its directory may hold if it may state hashes. (Elsewhere a
/// then its place in each directory of `below` that may hold it, in the list's order. Whatever file is met first is
/// this in hand, and hands the very same value to the loader, which compares: so what is skipped is hashed, by the flow of the value and
/// What [`CachedFile::read`] gives.
/// What each item of a module rests on. The names are not kept, since a check holds this for every module below.
/// What lay in the folders of parts when they were listed.
/// What the steps whose directories are listed below state that the items of one module rest on ([`crate::carried`], THE RULE). Only
/// Where [`read_first`] would meet the checked file of the module `name`, and how long the file is that lies there; nothing is read. `None`: no place has one, or what is met first is
/// Whether there is no file there, or no folder for one to lie in. Whatever else keeps a file from being read, a folder in its place or a
/// Which modules are a check's own ([`super::CheckOptions::carry`]), named as [`Below`] names those that a directory may hold.
/// Why a session cannot be had over `cache` and `below`: a folder that the session writes is, lies inside or holds a
/// write the other, so there is nothing that it could do right. `None` if all lie apart. The folders that it writes
/// writer's own modules, and a part is always of another's. An archive is asked only if `names`, which are [`names_of_parts`] of `below`, say that it has one, and a folder as [`Lower::folders_with`] says.
fn absent(read: &Read) -> bool {
fn beside_the_parts(dir: &std::path::Path, which: &str) -> std::path::PathBuf {
fn library_of(name: &str) -> &str {
fn note_a_copy(met: &mut Vec<Met>, (room, length): (&mut Vec<u8>, usize), place: u32) {
fn note_a_loan(met: &mut Vec<Met>, (bytes, place): Met) {
fn read_whole(archive: &dyn Archive, file: FileBelow<'_>) -> std::io::Result<Vec<u8>> {
fn resolved(path: &std::path::Path) -> Option<std::path::PathBuf> {
impl Below {
impl FileBelow<'_> {
impl From<Vec<u8>> for Lent {
impl Items {
impl Lent {
impl Listed {
impl Lower {
impl Own {
impl PartialEq for Lent {
impl ReadFrom {
impl Stated {
impl std::fmt::Debug for Lent {
impl std::ops::Deref for Lent {
impl std::ops::Deref for Lower {
mod tests {
pub enum FileBelow<'a> {
pub struct Below {
pub struct HandedBack {
pub struct Lent(
pub struct Own {
pub trait Archive: std::fmt::Debug + Send + Sync {
pub(crate) const CARRIED: &str = "carried";
pub(crate) const RESTS: &str = ".rests";
pub(crate) fn files_in(
pub(crate) fn lines_not_pub(b: &Below, name: &str) -> Option<u64> {
pub(crate) fn mark_of(file: &[u8]) -> Option<String> {
pub(crate) fn met_first(
pub(crate) fn overlap(cache: Option<&Cache>, below: &[Below]) -> Option<String> {
pub(crate) fn pack_below(
pub(crate) fn part_names(below: &Lower) -> PartNames {
pub(crate) fn parts_of(below: &Lower, names: &[(Box<str>, u32)], name: &str) -> Vec<Met> {
pub(crate) fn put_the_parts(
pub(crate) fn read_below(
pub(crate) fn read_first(
pub(crate) fn remove_the_parts(dir: &std::path::Path) -> std::io::Result<()> {
pub(crate) fn sums_of<'b>(steps: impl Iterator<Item = &'b Below>) -> Option<Vec<Vec<u8>>> {
pub(crate) struct Listed(crate::hash::TextSet<String>);
pub(crate) struct Lower {
pub(crate) struct ReadFrom {
pub(crate) struct Stated {
pub(crate) type PartNames = Vec<(Box<str>, u32)>;
pub(super) fn copies_of(
pub(super) fn names_of_parts(below: &Lower) -> (PartNames, Option<String>) {
pub(super) fn summed(name: &str) -> [u64; 2] {
struct InFolders {
struct Items {
type Read = Result<CachedFile, Result<String, std::io::Error>>;
use antt_text::hash::Digest;
use crate::carried::{Met, Rests};
use std::collections::BTreeMap;
use std::sync::Arc;
use super::{Cache, CachedFile};
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
