






















                    ..d.counters
                    elab_micros: 0,
                    kernel_micros: 0,
                "abbrev pub bad : Type 0\nbad = Type 0\n".to_string(),
                "M".to_string(),
                ..CheckOptions::on(stack)
                ..d.clone()
                cache: Some(cache),
                counters: DeclCounters {
                record: RecordUse::NotAsked,
                reused: true,
                row.note(Note::new(row.span, NoteKind::WhichRunIsTold, MET_EARLIER));
                },
            && report.caught.is_empty()
            && report.header_warnings.is_empty()
            && report.rests_on.is_empty();
            && report.unused.is_empty()
            );
            .all(|d| back.contains(&*d.name))
            .filter(|d| refused.contains(&*d.name) || !(d.status == Status::Admitted || d.assumed))
            .then_some(saying)
            check_modules(&["M".to_string()], &mut texts, opts).expect("the session opens")
            dir: dir.clone(),
            handles: report.handles.clone(),
            head: crate::artifact::seal_of(file)?.to_vec(),
            if !told && row.errors.iter().any(ElabError::at_a_limit) {
            let (kind, at) = (crate::report::DeclKind::Definition, Span::default());
            let head = crate::artifact::head_of(&bytes[..]).expect("it reads");
            let head = crate::artifact::HeadAlone::parse(&head).expect("a head");
            let mut row = DeclReport {
            let mut row = DeclReport::new(name.clone(), kind, at, Status::Rejected);
            let mut texts = MemoryModules(crate::hash::Map::from_iter([text]));
            let opts = CheckOptions {
            let text = (
            let told = row.notes.iter().any(|(_, words)| words == MET_EARLIER);
            let why = crate::matter::scope::Finding::RefusedInALowerStep;
            lost,
            on_the_line(report, (head.head(), bytes), None, false).0
            row
            row
            row.errors.push(ElabError::of(at, why));
            rows: rows.collect(),
            stopped: report.stopped.clone().filter(|_| nothing_else)?,
            threads: 0,
            walked: report.walked.clone(),
            }
            };
            };
        (file, refused): (&[u8], &[String]),
        (nothing[0], nothing[5]) = ("[]".into(), "[]".into());
        (report.decls.iter())
        .flatten();
        .then(|| KeptRefusals::saying(report, (file, head.refused()), allow_holes))
        allow_holes: bool,
        assert_eq!(visited, [false, true]);
        crate::artifact::seal_of(file) == Some(&self.head)
        let (line, marked) = ("--@ reaches ", "--@ unowned\n--@ reaches ");
        let _ = std::fs::remove_dir_all(&dir);
        let _ = std::fs::remove_dir_all(&dir);
        let amiss = report.decls.iter().filter(|d| !is_filed(d, allow_holes));
        let at = (file.windows(line.len())).position(|w| w == line.as_bytes());
        let at = at.expect("the line");
        let back = KeptRefusals::read(&saying)?.rows;
        let back: crate::hash::TextSet<&str> = back.iter().map(|d| &*d.name).collect();
        let cache = Cache {
        let checked = antt_terms::with_large_stack(move |stack| {
        let dir = std::env::temp_dir().join(format!("antt-kept-unowned-{}", std::process::id()));
        let file = std::fs::read(&place).expect("written");
        let forged = [&file[..at], marked.as_bytes(), &file[at + line.len()..]].concat();
        let forged = crate::artifact::resealed(&forged).expect("a body line");
        let handles = report.handles.iter().map(|h| h.0.to_string());
        let head = Vec::new();
        let kept = KeptRefusals {
        let kept = KeptStop {
        let mut nothing = Says::default();
        let mut rows = head.skipped_rows(src).ok()?;
        let mut says = Says::default();
        let nothing_else = report.decls.is_empty()
        let place = cache.path_of("M");
        let refused: crate::hash::TextSet<&str> = refused.iter().map(String::as_str).collect();
        let report = checked.module("M").expect("reported");
        let rows = amiss.map(|d| {
        let saying = said_as(MARK, &kept)?;
        let visited = [&file, &forged].map(|bytes| {
        nothing
        nothing[3] = handles.collect::<Vec<_>>().join(" ");
        read_as(MARK, saying).filter(|kept: &KeptRefusals| !kept.rows.is_empty())
        read_as(STOPPED, says?[6])
        read_as::<KeptStop>(STOPPED, &says[6]).map(|_| says)
        report: &ModuleReport,
        return (false, said);
        return (true, said);
        rows.extend(head.refused().iter().map(|name| {
        saying.starts_with(MARK)
        says[6] = said_as(STOPPED, &kept)?;
        Some(KeptRefusals { head, rows })
        }));
        });
        });
        });
        };
        };
        };
    #[test]
    (false, Some(says))
    (head, file): (Head<'_>, &[u8]),
    ) -> Option<String> {
    // (A file that does not know all that its check looked at may rest on something that the mark does not hold.)
    /// A file that does not know all that its check looked at may rest on what no mark holds. So its refusals are not kept, and its module is visited in every run.
    /// Of a file that a lower step of a build wrote, and that this check cannot make again ([`crate::carried`]): the names that it states as refused, without the words, and what was skipped.
    /// the `head` line of the checked file that was written with them
    /// the paths that led to no module that could be had, and the children that it declares: each run asks about them again ([`super::what_is_at`])
    /// The refusals of `report` as a line says them. `None`: one of them cannot be read back, or a declaration that was not admitted, or that the file states as refused (`refused`), would come back with no row.
    /// the reports of all that was not admitted, as they stood when the check was over
    /// What the line of `report`'s module says. `None`: the report has more than that, or the error cannot be read back.
    /// Whether the checked file that begins with `file` is the one that they were written with.
    allow_holes: bool,
    antt_terms::syntax::ArenaCapacity::for_this_process().nodes as u64
    fn a_file_that_does_not_know_what_it_read_keeps_no_refusals() {
    fn saying(
    head: Vec<u8>,
    holds.then(|| crate::wire::value_of(value))?
    if head.refused().is_empty() {
    let (bytes, stated) = bytes.split_last_chunk::<8>()?;
    let (made_in, value) = bytes.split_first_chunk::<8>()?;
    let bytes = (saying.strip_prefix(mark)?.chars()).map(|c| u8::try_from(c).ok());
    let bytes = [&room().to_le_bytes()[..], &crate::wire::bytes_of(value)?].concat();
    let bytes = bytes.collect::<Option<Vec<u8>>>()?;
    let bytes = bytes.iter().copied().chain(sum(&bytes)).map(char::from);
    let holds = sum(bytes) == *stated && u64::from_le_bytes(*made_in) >= room();
    let mut says = said.unwrap_or_else(|| {
    let mut sum = crate::checksum::Xxh64::new();
    let saying = (head.knows_what_it_read())
    let Some(saying) = saying else {
    pub handles: Vec<crate::span::Handle>,
    pub lost: Vec<String>,
    pub rows: Vec<DeclReport>,
    pub stopped: ElabError,
    pub walked: Vec<crate::scope::Walked>,
    pub(crate) fn is_said_by(saying: &str) -> bool {
    pub(crate) fn read(saying: &str) -> Option<KeptRefusals> {
    pub(in crate::session) fn go_with(&self, file: &[u8]) -> bool {
    pub(in crate::session) fn of_a_lower_step(head: Head<'_>, src: &str) -> Option<KeptRefusals> {
    pub(super) fn read(says: Option<[&str; crate::artifact::SAID]>) -> Option<KeptStop> {
    pub(super) fn saying(report: &ModuleReport, lost: Vec<String>) -> Option<Says> {
    report: &ModuleReport,
    said: Option<Says>,
    says[6] = saying;
    Some(mark.chars().chain(bytes).collect())
    sum.finish().to_le_bytes()
    sum.update(bytes);
    use super::*;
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
    };
#[cfg(test)]
) -> (bool, Option<Says>) {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The refusals of a module that stands as judged. Its line in the record (`crate::judged`) says them, in place of the `skipped` line of its file's head, and so
//! they hold under the line's deep mark: the build, the limits, and the texts of all that the module reaches.
/// `value` as a line says it, behind `mark`.
/// How much room the process's address-space limit leaves a term arena. No key holds it. A display that meets it says less, so words serve no run with more room than their maker's.
/// Of the line of `report`'s module, whose checked file begins with `file`: whether it is marked to be visited, and what it says. `said`: what the head gives.
/// The note on a kept refusal at the step limit.
/// What stopped a root before its first declaration. Such a module has no checked file, so its line says all that its report has.
/// What such a saying begins with. The bytes follow, a character for each: eight for [`room`], the value, and eight for a checksum.
const MARK: &str = "kept ";
const STOPPED: &str = "stopped ";
crate::wire!(struct KeptRefusals { head, rows });
crate::wire!(struct KeptStop { lost, stopped, walked, handles });
fn read_as<T: Wire>(mark: &str, saying: &str) -> Option<T> {
fn said_as<T: Wire>(mark: &str, value: &T) -> Option<String> {
fn sum(bytes: &[u8]) -> [u8; 8] {
impl KeptRefusals {
impl KeptStop {
mod tests {
pub(crate) const MET_EARLIER: &str = "an earlier check met this limit, and antt did not try again: nothing that the declaration reaches has changed. To try again, check without the cache, or under a higher step limit";
pub(crate) fn room() -> u64 {
pub(crate) struct KeptRefusals {
pub(super) fn on_the_line(
pub(super) struct KeptStop {
use crate::artifact::{Head, Says};
use crate::wire::Wire;
use super::*;
}
}
}
}
}
}
}
}
}
}
