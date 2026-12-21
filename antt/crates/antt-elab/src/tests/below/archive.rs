// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Files below the cache that the host keeps in an archive ([`Below::archive`]).

use super::*;
use crate::session::{Archive, FileBelow};
use std::io::ErrorKind;
use std::sync::{Arc, Mutex};

/// The files of a directory as they were when this was made, by their places in it. `None`: a folder, or a file that could not be read.
#[derive(Debug)]
struct Packed {
    files: Map<PathBuf, Option<Vec<u8>>>,
    parts: Vec<String>,
    /// from the second opening of a file on, these bytes in place of its own
    later: Map<PathBuf, Vec<u8>>,
    /// the length that it states of every file, if not the true one
    says: Option<u64>,
    /// its readers fail where the file ends
    fails: bool,
    anywhere: bool,
    /// no cluster of a part can be read by itself
    fails_late: bool,
    opened: Mutex<Vec<PathBuf>>,
}

struct Fails;

impl std::io::Read for Fails {
    fn read(&mut self, _: &mut [u8]) -> std::io::Result<usize> {
        Err(ErrorKind::TimedOut.into())
    }
}

impl Packed {
    fn of(dir: &Path) -> Packed {
        let files = holds(dir).into_iter().map(|(path, ..)| {
            let place = path.strip_prefix(dir).expect("in the directory");
            (place.to_path_buf(), std::fs::read(&path).ok())
        });
        let plain = Below {
            dir: dir.to_path_buf(),
            modules: Default::default(),
            under: Vec::new(),
            archive: None,
        };
        Packed {
            files: files.collect(),
            parts: (crate::session::part_names(&crate::session::Lower::of(&[plain])).into_iter())
                .map(|it| it.0.into())
                .collect(),
            later: Map::default(),
            says: None,
            fails: false,
            anywhere: ANYWHERE.get(),
            fails_late: FAILS_LATE.get(),
            opened: Mutex::default(),
        }
    }
}

impl Archive for Packed {
    fn open(&self, file: FileBelow<'_>) -> std::io::Result<(u64, Box<dyn std::io::Read + '_>)> {
        let place = file.place_in(Path::new(""));
        let held = self.files.get(&place).ok_or(ErrorKind::NotFound)?;
        let mut bytes = held.as_ref().ok_or(ErrorKind::IsADirectory)?;
        let mut opened = self.opened.lock().expect("no panic under the lock");
        if opened.contains(&place) {
            bytes = self.later.get(&place).unwrap_or(bytes);
        }
        opened.push(place);
        let length = self.says.unwrap_or(bytes.len() as u64);
        match self.fails {
            true => Ok((length, Box::new(std::io::Read::chain(&bytes[..], Fails)))),
            false => Ok((length, Box::new(&bytes[..]))),
        }
    }

    fn open_from(
        &self,
        file: FileBelow<'_>,
        from: u64,
    ) -> std::io::Result<Box<dyn std::io::Read + '_>> {
        let mut all = Vec::new();
        self.open(file)?.1.read_to_end(&mut all)?;
        let late = crate::artifact::Header::parse(&all).is_ok_and(|it| {
            (from as usize).wrapping_sub(it.body_start) < it.kernel_items(&all).len()
        });
        match self.fails_late && late {
            true => Err(ErrorKind::TimedOut.into()),
            false => Ok(Box::new(std::io::Cursor::new(
                all.split_off(all.len().min(from as usize)),
            ))),
        }
    }

    fn begins_anywhere(&self) -> bool {
        self.anywhere
    }

    fn parts(&self) -> Vec<String> {
        self.parts.clone()
    }

    fn has_rests(&self) -> bool {
        (self.files.sorted()).any(|(place, _)| place.extension().is_some_and(|it| it == "rests"))
    }
}

thread_local! {
    /// `Some`: this thread's tests run over archives, and these have been made so far.
    static MADE: std::cell::RefCell<Option<Vec<Arc<Packed>>>> = const { std::cell::RefCell::new(None) };
    static ANYWHERE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
    pub(in crate::tests) static FAILS_LATE: std::cell::Cell<bool> = const { std::cell::Cell::new(false) };
}

/// For the name of a test's folder: the same test may be running without archives on another thread.
pub(in crate::tests) fn tag() -> &'static str {
    MADE.with_borrow(|made| if made.is_some() { "-archived" } else { "" })
}

/// `below`; or under [`over_archives`] an archive of its directory as that is now, at a place in the directory where nothing lies.
pub(in crate::tests) fn as_this_test_has_it(below: Below) -> Below {
    MADE.with_borrow_mut(|made| match made {
        None => below,
        Some(made) => {
            made.push(Arc::new(Packed::of(&below.dir)));
            Below {
                dir: below.dir.join("archive"),
                archive: made.last().map(|last| Arc::clone(last) as Arc<dyn Archive>),
                ..below
            }
        }
    })
}

/// Runs `tests` with every directory below in an archive, and again in one that begins anywhere. Each has to open a file in one. Returns the places of all files that were opened.
pub(in crate::tests) fn over_archives(tests: &[fn()]) -> Vec<PathBuf> {
    let mut opened = Vec::new();
    let twice = |it| [(it, false), (it, true)];
    for ((k, test), anywhere) in tests.iter().enumerate().flat_map(twice) {
        MADE.set(Some(Vec::new()));
        ANYWHERE.set(anywhere);
        test();
        ANYWHERE.set(false);
        let before = opened.len();
        for packed in MADE.take().expect("set above") {
            opened.append(&mut packed.opened.lock().expect("no panic under the lock"));
        }
        assert!(opened.len() > before, "test {k} opened nothing");
    }
    opened
}

#[test]
fn what_holds_of_a_directory_holds_of_an_archive() {
    over_archives(&[
        a_file_below_is_taken_where_it_lies_and_nothing_is_written,
        a_module_is_taken_only_from_a_directory_that_holds_its_name,
        of_two_files_the_first_that_is_met_is_the_modules,
        a_stale_file_below_is_not_believed,
        what_a_file_below_shows_is_read_again_for_a_later_reader,
        a_file_below_that_still_holds_is_taken_where_it_lies,
        the_refreshed_copy_of_a_file_below_goes_into_the_caches_own_directory,
        a_foreign_file_below_is_not_believed,
        a_file_below_that_was_made_under_a_larger_step_limit_is_passed_over,
        a_bad_file_below_is_hidden_by_a_marker_in_the_caches_own_directory,
        no_cache_no_reading_below_and_a_long_name_is_found,
        every_road_into_a_session_reads_below,
        a_checked_file_in_part_is_not_taken_from_below,
    ]);
}

#[test]
fn an_archive_is_asked_only_for_the_parts_that_it_lists() {
    let room = Room::new("archive-lists");
    let holding = |tag: &str, lists: &[&str]| {
        let mut packed = Packed::of(&room.dir("nothing"));
        let place = FileBelow::Part("M.a").place_in(Path::new(""));
        packed.files.insert(place, Some(tag.into()));
        packed.parts = lists.iter().map(|name| name.to_string()).collect();
        archived(room.dir(tag), packed)
    };
    let below = [
        holding("x", &["M.a", "M.b"]),
        holding("y", &["M", "M.ab"]),
        holding("z", &["M.a"]),
    ];
    let below = crate::session::Lower::of(&below);
    let names = crate::session::part_names(&below);
    assert_eq!(
        crate::session::parts_of(&below, &names, "M.a"),
        [(b"x".to_vec().into(), 0), (b"z".to_vec().into(), 2)]
    );
}
