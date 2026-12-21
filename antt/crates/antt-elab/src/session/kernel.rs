
























                "the native extension `{it}` has literals or operations that the kernel can't check: only `nat`, `char` and `string`, as antt ships them, can have literals. Run without it."
                assert!(session.behind().is_some(), "{given:?} put no kernel behind");
                let session = (given.behind)(session);
                session
            &[][..],
            ));
            ..
            Asked::Declared(Declared::Data(*id, sig), g.limits()),
            body,
            Box::new(Judge(self.0.connect()))
            Err(given) => {
            levels,
            name,
            Ok(client) => session.before(TrustedAdmission::granted_by_the_user(), client),
            return Err(format!(
            self.0.exchange(frame, floor, answer)
            ty,
            }
        ("char", "Prim.Native.Char.Char"),
        ("nat", "Prim.Native.Nat.ℕ"),
        ("string", "Prim.Native.String.String"),
        ),
        .ok()?
        .ok()?
        antt_text::Session::with_globals(self.behind(globals)).wording(words)
        Box::new(Judge(self.0.connect()))
        Chosen::of(None, limits, natives)
        clippy::disallowed_methods,
        fn connect(&self) -> Box<dyn Door> {
        fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
        if let Some(it) = unknown(natives) {
        known.contains(&(name, its.sort())) && antt_judge::operations(name).starts_with(its.ops())
        let decides = given.map_or_else(|| Ok(chosen(limits, natives)), Err);
        let second = Client::of(Box::new(Judge(antt_proved::Kernel::open())));
        let session = session.with_natives(self.1);
        match self.0 {
        Ok(Chosen(decides, natives))
        reason = "the session is fresh, and nothing is recorded yet"
        Scoped::Data(id, sig) => (
        Scoped::Def {
        Scoped::Record(_, sig) => (&[][..], Asked::Declared(Declared::Record(sig), g.limits())),
        self.0.exchange(frame, floor, answer)
        Two::seconded(first, second.whole(), ["new", "proved"])
        }
        }
        }
        }
        } => (&levels[..], Asked::Def(name, *ty, body.term())),
    #[cfg(antt_recheck)]
    #[expect(
    )]
    // (it stays refused, whatever becomes of the words)
    // (the judge binds operations by their numbers)
    /// [`Chosen::of`] the judge.
    /// `given`, or else the judge. `Err`: an extension has literals or operations that no kernel knows, in words.
    /// A session for core texts over `globals`, which holds the prelude alone.
    /// Puts the kernel behind a fresh session, which has its limits and extensions ([`Globals::before`]).
    /// The cache keeps the results of kernels apart by it.
    ];
    Box::new(Judge(antt_judge::Kernel::open()))
    client
    clippy::disallowed_methods,
    core_session_over(Globals::on(stack), NativeSet::default()).expect("no extension")
    fn connect(&self) -> Box<dyn Door> {
    fn exchange(&mut self, frame: &[u8], floor: usize, answer: &mut Vec<u8>) -> bool {
    g: &Globals,
    globals: Globals,
    impl Door for Judge<antt_proved::Door> {
    impl Kernel for Judge<antt_proved::Kernel> {
    item: &antt_text::session::Scoped,
    judge.unwrap_or_else(|why| panic!("{why}")).behind(session)
    kind: antt_terms::ErrorKind,
    let (levels, asked) = match item {
    let client = Client::of(Box::new(Judge(antt_judge::Kernel::open())));
    let client = recheck::seconded(client);
    let found = || over_the_items(g, limits, |r| r.refusal_of(kind, &levels, asked));
    let judge = Chosen::under(session.limits(), session.natives());
    let known = [
    let knows = |(name, its): (_, &dyn ScalarLiterals)| {
    let levels = Vec::from_iter(levels.iter().map(|it| (&**it).into()));
    let limits = (g.limits()).with_max_steps(g.limits().max_steps.min(Limits::STEPS_FOR_WORDS));
    let mut with_literals = (natives.iter()).filter_map(|(_, it)| Some((it.name(), it.scalar()?)));
    natives: NativeSet,
    Ok(Chosen::under(globals.limits(), natives)?.core_session(globals))
    pub behind: fn(Globals) -> Globals,
    pub fn behind(self, session: Globals) -> Globals {
    pub fn core_session(self, globals: Globals) -> antt_text::Session {
    pub fn of(given: Option<Given>, limits: Limits, natives: NativeSet) -> Result<Chosen, String> {
    pub fn seconded(first: Client<Judge<antt_judge::Kernel>>) -> Decides {
    pub fn under(limits: Limits, natives: NativeSet) -> Result<Chosen, String> {
    pub name: &'static str,
    pub type Decides = Two<Judge<antt_judge::Kernel>, Judge<antt_proved::Kernel>>;
    reason = "the session is fresh, and nothing is recorded yet"
    report.is_clean_under::<Decides>()
    Some(with_literals.find(|&it| !knows(it))?.0)
    std::panic::catch_unwind(std::panic::AssertUnwindSafe(found))
    use antt_text::door::two::Two;
    use antt_text::session::Scoped;
    use crate::values::denied::Asked;
    use crate::values::{declared::Declared, over_the_items};
    use super::{Client, Door, Judge, Kernel};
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
#[cfg(antt_recheck)]
#[cfg(antt_recheck)]
#[cfg(not(antt_recheck))]
#[derive(Clone, Copy, Debug)]
#[expect(
) -> Option<antt_terms::Error> {
) -> Result<antt_text::Session, String> {
)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The kernel whose word counts (`docs/kernel/judge.md`).
///
/// # Panics
/// [`Chosen::core_session`] of the judge.
/// [`core_session_over`] the default limits, with no extension.
/// [`TrustReport::is_clean`], with the judge's word for the session's own.
/// `tools/cfg/recheck.toml`
/// A fresh session with the judge behind it, under the limits and extensions that it has.
/// A kernel that a host puts in the judge's place ([`super::CheckOptions::kernel`]).
/// An extension with literals or operations that the judge does not know.
/// For a session of core text (`antt_text::Session::wording`): what the kernel's rules, run on values, refuse of an item.
/// What decides for one session, and the extensions that it gets.
/// Where [`Chosen::under`] refuses.
fn chosen(_: Limits, _: NativeSet) -> Decides {
fn unknown(natives: NativeSet) -> Option<&'static str> {
impl Chosen {
impl Door for Judge<antt_judge::Door> {
impl Kernel for Judge<antt_judge::Kernel> {
mod recheck {
pub fn core_session(stack: StackBudget) -> antt_text::Session {
pub fn core_session_over(
pub fn is_clean(report: &TrustReport) -> bool {
pub fn judge() -> Box<dyn Kernel> {
pub fn judged(session: Globals) -> Globals {
pub fn words(
pub struct Chosen(Result<Decides, Given>, NativeSet);
pub struct Given {
pub struct Judge<T>(T);
pub type Decides = Client<Judge<antt_judge::Kernel>>;
pub use recheck::Decides;
use antt_terms::globals::TrustReport;
use antt_terms::native::{NativeSet, ScalarLiterals};
use antt_terms::store::Limits;
use antt_terms::trust::TrustedAdmission;
use antt_terms::{Globals, StackBudget};
use antt_text::door::{Door, Kernel, client::Client};
}
}
}
}
}
}
}
}
}
}
}
}
}
