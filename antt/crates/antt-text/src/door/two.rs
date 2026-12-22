


















                (items.name_of(ItemRef::Def(d))).map_or("a body", |it| it)
                ..first
                count.fetch_add(1, SeqCst);
                return first;
                said: Said::No("Internal".into()),
                self.second.trusts(id, sig);
                self.tell(over, asked, [&first, &second]);
                steps.fetch_add(second.cost.steps, SeqCst);
            "no body" => return second,
            "yes" => {
            (Said::Limit(_), _) => second,
            (Said::Limit(_), Asked::Written(_)) => first,
            .with_max_bytes(limits.max_bytes.saturating_mul(MORE[1]));
            // (the caller asks again once the body has come, or refuses the item)
            _ => Answer {
            _ => self.tell(over, asked, [&first, &second]),
            agreed,
            agreed,
            Asked::Data(..) | Asked::Record(_) => "a declaration",
            Asked::Def { name, .. } => name,
            Asked::Judge(..) | Asked::Written(_) => "a judgment",
            Asked::Keep(d, ..) | Asked::Pay(d, ..) => {
            first,
            first,
            if dear || word(&first) != word(&second) {
            if let Asked::Data(id, sig) = asked {
            let dear = first.cost.steps > second.cost.steps.saturating_mul(2) + 100_000;
            let second = self.second.ask(over, limits, asked);
            names,
            names,
            return first;
            return first;
            second,
            second,
            }
            }
            }
            }
            },
        (self.first.of_its_limit(met)).filter(|_| self.agreed.is_none())
        // (the limit may be the second's)
        eprintln!("KERNELS {what}: {a} {x}, {b} {y}; steps {steps:?}");
        f.write_str("two kernels")
        if word(&first) != "yes" {
        let ([a, b], [x, y]) = (self.names, both.map(word));
        let (second, agreed) = (second.trusting_the_rest(), None);
        let agreed = Some(Default::default());
        let first = self.first.ask(over, limits, asked);
        let items = over.items();
        let more = (limits.with_max_steps(limits.max_steps.saturating_mul(MORE[0])))
        let second = self.second.ask(over, more, asked);
        let Some([count, steps]) = &self.agreed else {
        let steps = both.map(|it| it.cost.steps);
        let what = match asked {
        match (&second.said, asked) {
        match word(&second) {
        Said::Differ => "differ",
        Said::Limit(_) => "limit",
        Said::Limit(it) if it.resource == Resource::Body => "no body",
        Said::No(_) => "no",
        Said::Yes => "yes",
        self.first.bindings(from)
        self.first.binds(over, ext, op, to) && self.second.binds(over, ext, op, to)
        self.first.copy()
        self.first.gift(over, d, body)
        self.first.given(over, d);
        self.first.part(over, item)
        self.first.trusts(id, sig);
        self.second.given(over, d);
        self.second.trusts(id, sig);
        Some(self.agreed.as_ref()?.each_ref().map(|it| it.load(SeqCst)))
        Two {
        Two {
        }
        }
        }
        }
        }
        };
        };
    /// [`Behind::seconded`]; `None` if the second only compares
    /// A yes of the first counts only if the second says yes too. That of an [`Asked::Written`], which admits nothing, also counts if the second meets a limit.
    /// For tests: both are asked everything, and the first's word stands.
    agreed: Option<[AtomicU64; 2]>,
    first: Client<A>,
    fn ask(&self, over: Showing<'_>, limits: Limits, asked: Asked<'_>) -> Answer {
    fn bindings(&self, from: usize) -> Vec<(ItemRef, Vec<u8>)> {
    fn binds(&self, over: Showing<'_>, ext: &str, op: Option<usize>, to: ItemRef) -> bool {
    fn copy(&self) -> &std::sync::OnceLock<Box<dyn std::any::Any + Send + Sync>> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
    fn gift(&self, over: Showing<'_>, d: DefId, body: TmId) -> Vec<u8> {
    fn given(&self, over: Showing<'_>, d: DefId) {
    fn of_its_limit(&self, met: ResourceLimitExceeded) -> Option<String> {
    fn part(&self, over: Showing<'_>, item: (ItemRef, bool)) -> Vec<u8> {
    fn seconded(&self) -> Option<[u64; 2]> {
    fn tell(&self, over: Showing<'_>, asked: Asked<'_>, both: [&Answer; 2]) {
    fn trusts(&self, id: DataId, sig: &DataSig) {
    match answer.said {
    names: [&'static str; 2],
    pub fn compared(first: Client<A>, second: Client<B>, names: [&'static str; 2]) -> Self {
    pub fn seconded(first: Client<A>, second: Client<B>, names: [&'static str; 2]) -> Self {
    second: Client<B>,
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Two kernels behind one session, each with a client of its own. Lines that begin with KERNELS say where they differ.
/// By how much the limits of steps and bytes are raised for a second opinion, since they are set for the first kernel.
const MORE: [u64; 2] = [100, 4];
fn word(answer: &Answer) -> &'static str {
impl<A: ?Sized, B: ?Sized> std::fmt::Debug for Two<A, B> {
impl<A: Kernel + ?Sized, B: Kernel + ?Sized> Behind for Two<A, B> {
impl<A: Kernel + ?Sized, B: Kernel + ?Sized> Copies for Two<A, B> {
impl<A: Kernel + ?Sized, B: Kernel + ?Sized> Two<A, B> {
pub struct Two<A: ?Sized, B: ?Sized> {
use antt_terms::behind::{Answer, Asked, Behind, Copies, Said};
use antt_terms::data::DataSig;
use antt_terms::globals::ItemRef;
use antt_terms::published::Showing;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, TmId};
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};
use super::{Kernel, client::Client};
}
}
}
}
}
}
