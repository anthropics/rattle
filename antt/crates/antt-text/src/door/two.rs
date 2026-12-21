// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Two kernels behind one session, each with a client of its own. Lines that begin with KERNELS say where they differ.

use super::{Kernel, client::Client};
use antt_terms::behind::{Answer, Asked, Behind, Copies, Said};
use antt_terms::data::DataSig;
use antt_terms::globals::ItemRef;
use antt_terms::published::Showing;
use antt_terms::store::{Limits, Resource, ResourceLimitExceeded};
use antt_terms::syntax::{DataId, DefId, TmId};
use std::sync::atomic::{AtomicU64, Ordering::SeqCst};

pub struct Two<A: ?Sized, B: ?Sized> {
    first: Client<A>,
    second: Client<B>,
    names: [&'static str; 2],
    /// [`Behind::seconded`]; `None` if the second only compares
    agreed: Option<[AtomicU64; 2]>,
}

/// By how much the limits of steps and bytes are raised for a second opinion, since they are set for the first kernel.
const MORE: [u64; 2] = [100, 4];

impl<A: Kernel + ?Sized, B: Kernel + ?Sized> Two<A, B> {
    /// A yes of the first counts only if the second says yes too. That of an [`Asked::Written`], which admits nothing, also counts if the second meets a limit.
    pub fn seconded(first: Client<A>, second: Client<B>, names: [&'static str; 2]) -> Self {
        let agreed = Some(Default::default());
        Two {
            first,
            second,
            names,
            agreed,
        }
    }

    /// For tests: both are asked everything, and the first's word stands.
    pub fn compared(first: Client<A>, second: Client<B>, names: [&'static str; 2]) -> Self {
        let (second, agreed) = (second.trusting_the_rest(), None);
        Two {
            first,
            second,
            names,
            agreed,
        }
    }

    fn tell(&self, over: Showing<'_>, asked: Asked<'_>, both: [&Answer; 2]) {
        let items = over.items();
        let what = match asked {
            Asked::Def { name, .. } => name,
            Asked::Keep(d, ..) | Asked::Pay(d, ..) => {
                (items.name_of(ItemRef::Def(d))).map_or("a body", |it| it)
            }
            Asked::Data(..) | Asked::Record(_) => "a declaration",
            Asked::Judge(..) | Asked::Written(_) => "a judgment",
        };
        let ([a, b], [x, y]) = (self.names, both.map(word));
        let steps = both.map(|it| it.cost.steps);
        eprintln!("KERNELS {what}: {a} {x}, {b} {y}; steps {steps:?}");
    }
}

fn word(answer: &Answer) -> &'static str {
    match answer.said {
        Said::No(_) => "no",
        Said::Differ => "differ",
        Said::Limit(it) if it.resource == Resource::Body => "no body",
        Said::Limit(_) => "limit",
        Said::Yes => "yes",
    }
}

impl<A: ?Sized, B: ?Sized> std::fmt::Debug for Two<A, B> {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str("two kernels")
    }
}

impl<A: Kernel + ?Sized, B: Kernel + ?Sized> Copies for Two<A, B> {
