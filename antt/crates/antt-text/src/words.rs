












                            "{} ({}; {})",
                            a.item,
                            list(&a.literals)
                            list(&a.operations),
                         charges pass every limit (antt's docs/slow-checks.md, \"One charge too large\")",
                         than the {} left. A higher limit helps only if it covers that charge; some \
                        ". A run also stops here once its kernel holds 67 million items or 8 GiB of terms, so check less in one run",
                        ": it had taken only {} steps, and one operation alone was charged more \
                        )
                        f,
                        format!(
                        format!("; the default is {}", size(Limits::DEFAULT_MAX_BYTES))
                        format!("where the default is {}", Limits::DEFAULT_MAX_STEPS)
                        self.0.steps, left
                        String::from(", the default")
                        String::from("the default")
                     computation is genuinely this large, raise the limit; usually it unfolds \
                     much further than was meant",
                    "stopped at the step limit ({} steps a task, {})",
                    "the task's values outgrew the memory limit ({} per task{}): if the \
                    )?;
                    .collect::<Vec<_>>()
                    .join(", ")
                    .map(|a| {
                    0 =>
                    0 => ". A literal of 16 MiB or more also stops here: split it into a list",
                    0 => String::from("under 1"),
                    0 => String::from("under 1MiB"),
                    _ => "",
                    _ => "",
                    f,
                    f,
                    format!("where the default is {}", Limits::DEFAULT_MAX_STEPS)
                    if self.0.limit == Limits::DEFAULT_MAX_BYTES {
                    if self.0.limit == Limits::DEFAULT_MAX_STEPS {
                    mib => format!("{mib}MiB"),
                    mib => mib.to_string(),
                    mib if bytes.is_multiple_of(1 << 30) => format!("{}GiB", mib >> 10),
                    self.0.limit,
                    size(self.0.limit),
                    String::from("the default")
                    write!(
                    }
                    }
                    } else {
                    } else {
                    })
                 (a limit of this build of the checker, not a judgment about the input; inputs \
                 (the system's commit limit under strict overcommit accounting, or a memory limit \
                 ({} steps a task, {})",
                 a larger limit will not help it). {} are allowed for each step of the step limit \
                 and projections on one head, the dimensions or faces of one extension type, the \
                 caller: a larger `ArenaCapacity` in `Limits::arena`, by `with_nodes(N)` or by \
                 cap); if none is set, the computation is too large for this machine",
                 close to it may pass on one build and not another)",
                 computation this large; it has to compute less{}",
                 constructors and eliminators passes a fixed limit, which no option raises. \
                 Declare fewer fields or constructors in one type",
                 definitions of one chain in which each unfolds to the next, the fields or \
                 entries reserved for it, so what was being elaborated or checked is refused \
                 for long (by a Rust caller) has to be started again",
                 grown to {} MiB when its growth was refused): the process's address-space or \
                 in one session; a number is never used twice, and threads that work at once lose \
                 memory limit is reached — raise that limit (ulimit -v, the container's memory \
                 memory on the machine or raise the limit, then re-run"
                 on the process), so what was being elaborated or checked is refused — free \
                 one of its term tables), so what was being elaborated or checked is refused — \
                 parameters of one record or data type, the levels of one reference), \
                 reserves address space, not memory). A library \
                 runs with — the terms or values involved are nested deeper than it can follow \
                 some), so this is refused, and so is whatever it elaborates or checks next — split \
                 split the library (its dependencies load into the same session) rather than retry",
                 tables {} — {} MiB of values, after {} steps): no memory budget admits a \
                 the field that sizes this table",
                 the library (its dependencies load into the same session); a session that is kept \
                 this session's N, {}: the command sizes every table of the arena from N (N \
                 work that steps do not count (an evaluation that never ends also stops here, and \
                 {}): no memory budget admits a computation this large; it has to compute less{}",
                 — re-run with the `antt` command's `--arena-nodes N` set well above \
                "--allow-native-ext takes a comma-separated list of extension names; {spec:?} has an empty one"
                "--allow-native-ext: no native extension is named {name:?} (this build has none)"
                "--allow-native-ext: no native extension is named {name:?}; the available ones are {}",
                "--allow-native-ext: {name:?} requires {requires:?}; name it too ({requires},{name})"
                "a data type that this uses is too large: working out the types of its \
                "checking this built more values than the checker can address (one of its value \
                "checking this made more things than the checker can tell apart (one of its lists \
                "deep recursion: checking this needs more than the {} MiB of stack the checker \
                "stopped after copying or re-reading {} parts of very large terms (the arguments \
                "stopped at a definition that it had to unfold, whose body this check was not handed: hand it the library that has the definition, or run the lower steps of the build again"
                "the operating system would not commit more memory to the session's term arena \
                "the process could not allocate more memory (one of the checker's tables had \
                "the session's term arena is full: its {} has no room for more in the {} \
                "this run has built and dropped as many temporary terms as the checker can number ({} \
                "this session has built as many terms as the checker can address ({} entries in \
                (self.0.native_answers.iter())
                )
                )?;
                // (a size as `--memory-limit` spells it, rounded down to a whole MiB)
                // (over half the steps were left, and one charge, `Core::step_by`, asked for more)
                entries,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                f,
                full(self.0.limit, "entries"),
                full(self.0.limit, "rows"),
                if self.0.limit / TOIL_PER_STEP == Limits::DEFAULT_MAX_STEPS {
                if self.0.steps < left {
                known.join(", ")
                let left = self.0.limit.saturating_sub(self.0.steps);
                let size = |bytes: u64| match bytes >> 20 {
                match self.0.bytes >> 20 {
                match self.0.limit {
                match self.0.limit {
                Ok(())
                plain(table),
                self.0.bytes >> 20,
                self.0.limit
                self.0.limit
                self.0.limit
                self.0.limit / TOIL_PER_STEP,
                self.0.limit >> 20
                self.0.limit,
                self.0.native_extensions.join(", ")
                self.0.steps,
                String::from("none")
                String::from("none")
                String::from("none")
                TOIL_PER_STEP,
                v.iter().map(|s| &**s).collect::<Vec<_>>().join(", ")
                write!(
                write!(
                write!(f, "--allow-native-ext: {name:?} is named twice")
                }
                }
                }
                }
                }
                } else {
                };
             operations)"
             whose check an extension answered (for which definitions; literals of which types): {}",
             {}; native extensions: {}; definitions computed natively on literals: {}; items in \
            ": it held {gib:.1} GiB, and past 512 MiB new values count as steps, so a higher step limit also gives more room"
            "assumed (a type with no body): {}; installed on trust (not checked in this session): \
            "table of arguments (constructors' arguments and the operands of cubical \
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
            // (for the command line one remedy whichever table filled: `--arena-nodes N` goes
            // (short, guessing at a cause only in the case below: whoever reports it knows more. What a
            // (what toil is: `Tables::toil`)
            // a property of the build and the thread, and the message must not vary with either
            // above", since below 2²⁰ nodes it gives the interned tables a fixed minimum size, so
            // capacity's fields apart, so it is sent to the field as well)
            // no byte figure for the values: how deep the recursion got before the probe fired is
            // raising N a little does not enlarge them. A library caller may have set the
            // step and a task are: `Limits::max_steps`)
            // through `ArenaCapacity::with_nodes`, which sizes every table and index from N; "well
            f,
            if self.0.native_answers.is_empty() {
            if self.0.native_extensions.is_empty() {
            if v.is_empty() {
            list(&self.0.assumed),
            list(&self.0.native_operations),
            list(&self.0.on_trust),
            NativeSelectError::EmptyName { spec } => write!(
            NativeSelectError::MissingRequirement { name, requires } => write!(
            NativeSelectError::NamedTwice { name } => {
            NativeSelectError::Unknown { name, known } => write!(
            NativeSelectError::Unknown { name, known } if known.is_empty() => write!(
            Resource::Body => write!(
            Resource::Ids => write!(
            Resource::Memory => write!(
            Resource::Rows => write!(
            Resource::Rows if self.0.limit == FOR_ALL_TASKS => f.write_str(
            Resource::Stack => write!(
            Resource::Steps => {
            Resource::StoreBytes => {
            Resource::TermArena(ArenaFull::Commit) => write!(
            Resource::TermArena(ArenaFull::IdSpace) => write!(
            Resource::TermArena(ArenaFull::ScratchIds) => write!(
            Resource::TermArena(ArenaFull::Table { table, entries }) => write!(
            Resource::Toil => write!(
            return write!(f, "nothing was admitted but what is built in");
            write!(f, "checked by {it}; ")?;
            }
            }
            }
            }
            }
            } else {
            } else {
            } else {
            },
        )
        )
        // (toil is allowed by the step: `TOIL_PER_STEP`)
        0 => "is full".into(),
        _ => format!("would pass {most} {of}"),
        _ => None,
        ArenaTable::Args => {
        ArenaTable::Fields => "table of record fields",
        ArenaTable::LevelArgs => "table of level arguments",
        ArenaTable::LevelAtoms => "table of universe-level data",
        ArenaTable::Levels => "table of universe levels",
        ArenaTable::LiteralBytes => "table of literal bytes",
        ArenaTable::Literals => "table of literals",
        ArenaTable::NameBytes => "table of name bytes",
        ArenaTable::Names => "table of binder and field names",
        ArenaTable::Nodes => "table of term nodes",
        format!(
        if let Some((_, it)) = self.0.decided_by {
        if self.0.is_clean() {
        let list = |v: &[Arc<str>]| {
        match self.0 {
        match self.0.resource {
        None => in_words(limit).to_string(),
        Resource::Steps | Resource::Toil => Some("`--step-limit N` sets the step limit"),
        Resource::StoreBytes => Some("`--memory-limit SIZE` sets the memory limit"),
        Some(flag) => format!("{}; {flag}", in_words(limit)),
        write!(
        }
        }
        }
        }
        }
        };
    (gib > 0.5).then(|| {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    InWords(data)
    InWords<'a, T>: std::fmt::Display,
    let gib = held as f64 / (1u64 << 30) as f64;
    match most {
    match resource {
    match table {
    match the_commands_flag(limit.resource) {
    }
    }
    }
    }
    }
    }
    }
    })
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! English sentences for what the kernel hands out as data. The kernel's own tests compile this
//! file by its path, so it names nothing of this crate.
/// [`in_words`] of `limit`, and after it [`the_commands_flag`] if there is one: what the `antt` command, `antt-export` and the editor
/// [`NativeSelectError`].
/// `data` in words: the result's `Display` writes them. `data` is a [`ResourceLimitExceeded`], a [`TrustReport`] or a
/// `most` is 0 where the size is not known.
/// As the figure of [`Resource::Rows`]: the elaborator's limit on what it makes once for all tasks.
/// sentences of [`in_words`] call the step limit and the memory limit by their names and name no flag: another program that runs
/// service say.
/// the checker sets them its own way, or not at all. The command says this after them.
/// The flag of the `antt` command that sets the limit on `resource`, if one does, in a clause with no capital and no full stop. The
/// The table in plain English, as the refusal's message names it after "its".
/// What [`in_words`] returns.
/// What a session admitted other than by its own kernel's check, by door.
/// What to add where `antt-judge` met the step limit while it held so many bytes that memory counted as steps (`docs/kernel/judge.md`, "Rent").
/// Which limit was met, with its figures, and what to do about it.
/// Why a `--allow-native-ext` argument was refused: the message that the command line prints.
fn full(most: u64, of: &str) -> String {
impl std::fmt::Display for InWords<'_, NativeSelectError> {
impl std::fmt::Display for InWords<'_, ResourceLimitExceeded> {
impl std::fmt::Display for InWords<'_, TrustReport> {
pub const FOR_ALL_TASKS: u64 = u64::MAX;
pub fn for_the_command(limit: &ResourceLimitExceeded) -> String {
pub fn in_words<'a, T>(data: &'a T) -> InWords<'a, T>
pub fn of_rent(held: u64) -> Option<String> {
pub fn the_commands_flag(resource: Resource) -> Option<&'static str> {
pub struct InWords<'a, T>(&'a T);
pub(crate) fn plain(table: ArenaTable) -> &'static str {
use antt_terms::globals::TrustReport;
use antt_terms::native::NativeSelectError;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded, TOIL_PER_STEP};
use antt_terms::syntax::{ArenaFull, ArenaTable};
use std::sync::Arc;
where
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
