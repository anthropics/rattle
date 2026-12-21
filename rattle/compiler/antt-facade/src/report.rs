









































                    ..Error::without_location(OPEN_LEVEL.to_string())
                    location_id,
                "can't infer a `_` or an implicit argument in `{}`",
                _ => None,
                decl.name
                None => error_at(blank.span, format!("can't infer {what}")),
                Placed::Host(handle) if is_level(what) => handles.written_in(handle.0),
                Some(location_id) => Error {
                },
            );
            ..Error::without_location(message)
            ..error_at(error.span, explain(error))
            _ => message,
            errors.push(error_at(decl.span, message));
            errors.push(match written {
            found.extend(known.map(|(name, position)| (position, name)));
            is_undefined: error.hosts() == Some(UNDEFINED),
            is_undefined: false,
            is_undefined: false,
            lengths: joined.iter().map(|it| it.len()).collect(),
            let known = names.filter_map(|it| self.positions.get_key_value(it));
            let message = format!(
            let names = self.lengths.iter().filter_map(|it| message.get(at..at + it));
            let what = &blank.origin.describe;
            let written = match module.placed(blank.span) {
            location_id,
            location_id,
            location_id: NO_LOCATION,
            message,
            message: message.to_string(),
            NO_LOCATION => format!("in `{}`: {message}", module.name),
            Placed::Host(handle) => (handles.location_id(handle.0), None),
            Placed::Nowhere => (file, Some(0..0)),
            Placed::Text(bytes) => (file, Some(bytes)),
            Placed::Written { stretch, bytes } => (handles.location_id(stretch.0), Some(bytes)),
            positions: joined.into_iter().cloned().zip(0..).collect(),
            range,
            range: None,
            range: Some(range),
            starts: joined.iter().filter_map(start).collect(),
            });
            };
        &self.message
        .decls
        .filter(|decl| decl.status == Status::Unsolved)
        .iter()
        .map_or(&[][..], |(_, _, noted)| noted);
        .origin
        .taken_from_its_file()
        bytes.map_or(&[], Vec::as_slice)
        Error {
        Error {
        Error {
        errors.extend(refused.map(|(span, note)| error_at(*span, note.clone())));
        errors.push(Error {
        errors.push(error_at(goal.span, explain_hole(goal)));
        errors.push(error_at(Span::default(), message));
        for (at, _) in self.starts.iter().flat_map(|it| message.match_indices(it)) {
        for blank in &decl.obligations {
        found.into_iter().map(|it| it.1).fold(message, by_path)
        if decl.obligations.is_empty() {
        let (location_id, range) = match module.placed(span) {
        let by_path = |text: String, name: &String| text.replace(name, &name.replace(JOINER, "."));
        let bytes = self.0.as_ref().ok().and_then(|it| it.computed.get(index));
        let joined = Vec::from_iter(names.filter(|it| it.contains(JOINER)));
        let message = format!("this rests on the axiom `{}`", axiom.whole_name());
        let message = libraries.put_in(without_pieces(&message));
        let message = match location_id {
        let mut found = BTreeSet::new();
        let refused = notes_of(module).filter(|(_, note)| is_refused(note));
        let start = |name: &&String| name.split_inclusive(JOINER).next().map(String::from);
        Names(self.0.as_ref().map_or(Vec::new(), |it| it.axioms.clone()))
        Paths {
        self.0.as_ref().err().map_or(&[], Vec::as_slice)
        self.0.as_ref().map_or(&[], |it| it.interface.as_slice())
        self.0.as_ref().map_or(0, |it| it.computed.len())
        self.0.is_ok()
        self.errors().len()
        self.errors()[index].clone()
        self.is_undefined
        self.location_id
        self.location_id != NO_LOCATION
        self.range.as_ref().map_or(0, |range| range.end)
        self.range.as_ref().map_or(0, |range| range.start)
        self.range.is_some()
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
    /// Each accepted axiom's name, where its library is, and its statement. A check gives none.
    /// Each name begins with one of these.
    /// It goes in the libraries' order, since one's name may begin another's.
    /// It is empty if the definition doesn't compute to some bytes.
    /// It is empty only if the check linked the build. Of whole folders, it is the sum of what the cache has.
    /// The bytes at fault, if the error is in a file or a snippet.
    blank.starts_with("a level ") || blank.starts_with("the level ")
    error.kind != ElabErrorKind::DependsOnUnadmitted
    errors
    file: Option<u32>,
    fn errors(&self) -> &[Error] {
    fn put_in(&self, message: String) -> String {
    for axiom in &module.not_accepted {
    for decl in module
    for error in found.chain(&module.stopped).filter(|error| is_cause(error)) {
    for goal in module.decls.iter().flat_map(|decl| &decl.goals) {
    fresh.chain(cached.iter().flat_map(|decl| &decl.notes))
    handles: &Handles,
    if is_own {
    is_a_warning(note) || note.starts_with(INTERNAL_NOTE)
    is_undefined: bool,
    lengths: BTreeSet<usize>,
    let (is_own, file) = (file.is_some(), file.unwrap_or(NO_LOCATION));
    let cached = module
    let error_at = |span: Span, message: String| {
    let found = module.decls.iter().flat_map(|decl| &decl.errors);
    let fresh = module.decls.iter().flat_map(|decl| &decl.notes);
    let mut errors = Vec::new();
    libraries: &Paths,
    location_id: u32,
    message: String,
    module: &ModuleReport,
    positions: HashMap<String, usize>,
    pub fn axioms(&self) -> Names {
    pub fn computed(&self, index: usize) -> &[u8] {
    pub fn computed_count(&self) -> usize {
    pub fn end(&self) -> u32 {
    pub fn error(&self, index: usize) -> Error {
    pub fn error_count(&self) -> usize {
    pub fn has_range(&self) -> bool {
    pub fn interface(&self) -> &[u8] {
    pub fn is_accepted(&self) -> bool {
    pub fn is_undefined(&self) -> bool {
    pub fn location_id(&self) -> u32 {
    pub fn message(&self) -> &str {
    pub fn start(&self) -> u32 {
    pub(crate) axioms: Vec<String>,
    pub(crate) computed: Vec<Vec<u8>>,
    pub(crate) fn has_location(&self) -> bool {
    pub(crate) fn in_file(location_id: u32, range: Range<u32>, message: &str) -> Error {
    pub(crate) fn of<'a>(names: impl Iterator<Item = &'a String>) -> Paths {
    pub(crate) fn without_location(message: String) -> Error {
    pub(crate) interface: Vec<u8>,
    range: Option<Range<u32>>,
    starts: BTreeSet<String>,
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
    };
#[derive(Clone, Debug, Hash, PartialEq, Eq)]
#[derive(Default)]
) -> Vec<Error> {
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The result of a check.
/// A generated term leaves the level of a snippet to antt, so only the author can write it.
/// antt only warns of a pattern that binds a variable where a constructor was likely meant. After a
/// antt's names of the libraries. An author knows a library by its path.
/// fault of its own, it may accept a definition and lose that warning.
/// Includes the notes that were cached with a module that wasn't checked again.
/// Marks the error for a generated term that cites a missing item.
/// module's location id, if it is a file.
/// Returns the errors in `module`, but not those that only follow from others. `file` is the
/// The location id of an error that isn't in a file, a snippet or a definition.
const OPEN_LEVEL: &str = "the text here leaves a universe level open";
fn is_cause(error: &ElabError) -> bool {
fn is_level(blank: &str) -> bool {
fn is_refused(note: &str) -> bool {
fn notes_of(module: &ModuleReport) -> impl Iterator<Item = &(Span, String)> {
impl Error {
impl Paths {
impl Report {
pub const NO_LOCATION: u32 = u32::MAX;
pub struct Error {
pub struct Report(pub(crate) Result<Accepted, Vec<Error>>);
pub(crate) const UNDEFINED: Handle = Handle(0);
pub(crate) fn errors_in(
pub(crate) struct Accepted {
pub(crate) struct Paths {
use antt_elab::elab::error::ElabError;
use antt_elab::elab::error::ElabErrorKind;
use antt_elab::report::INTERNAL_NOTE;
use antt_elab::report::is_a_warning;
use antt_elab::session::ModuleReport;
use antt_elab::session::Placed;
use antt_elab::session::Status;
use antt_elab::span::Handle;
use antt_elab::span::Span;
use crate::explain::explain;
use crate::explain::explain_hole;
use crate::handles::Handles;
use crate::outline::Names;
use crate::pieces::without_pieces;
use crate::project::JOINER;
use std::collections::BTreeSet;
use std::collections::HashMap;
use std::ops::Range;
}
}
}
}
}
}
}
}
}
}
}
