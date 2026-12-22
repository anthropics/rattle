






                                        definition: d,
                                        mentions: 1,
                                        unused,
                                    matches!(ts.get(*a), K::Var(Ix(i)) if i >= under && (i - under) as usize == depth - 1 - p)
                                    None => carried.push(Carried {
                                    Some(c) => c.mentions += 1,
                                    used[p] |= takes;
                                    }),
                                && args.iter().take(set.len()).enumerate().all(|(p, a)| {
                                for (p, takes) in set.iter().enumerate() {
                                match carried.iter_mut().find(|c| c.definition == d) {
                                settled = set.len();
                                }
                                }
                                });
                            && let Some(set) = known.get(&d)
                            && set.len() <= args.len()
                            args.push(x);
                            head = f;
                            if noting && unused > 0 {
                            if own {
                            let own = set.len() <= depth
                            let unused = set.iter().filter(|takes| !**takes).count() as u32;
                            work.extend(args[settled..].iter().rev().map(|a| (*a, under)));
                            work.push((head, under));
                            }
                            }
                        // (pushed last first, so that they are met in the order written)
                        // how many leading arguments stand for nothing but what the head uses of them
                        args.clear();
                        args.reverse();
                        continue;
                        continue;
                        continue;
                        if let K::Def(d, _) = ts.get(head)
                        if new {
                        let mut head = node;
                        let mut settled = 0;
                        let new = seen.insert((node, under));
                        used[depth - 1 - (i - under) as usize] = true;
                        while let K::App(f, x) = ts.get(head) {
                        {
                        }
                        }
                        }
                    // (a spine is walked once, from its outermost node: its inner nodes are never put on the list. Each place that holds it is a mention.)
                    _ => {}
                    _ if !seen.insert((node, under)) => continue,
                    K::App(..) => {
                    K::Var(_) | K::Def(..) | K::Type(_) | K::DataTy(..) | K::RecordTy(..) => {
                    K::Var(Ix(i)) if i >= under && ((i - under) as usize) < depth => {
                    }
                    }
                    }
                // (pushed last first, so that they are met in the order written)
                let from = work.len();
                match ts.get(node) {
                scan(self.params[j].1, j, &mut by_signature, false);
                scan(self.params[j].1, j, &mut used, false);
                ts.push_children_under(node, under, &mut work);
                work[from..].reverse();
                }
            // (a work list, each listed node but a leaf once under so many binders: the term may be a graph, nothing is added to the arena, and no stack is used)
            by_signature,
            carried,
            if by_signature[j] {
            if used[j] && !by_signature[j] {
            parameters: (self.params.iter().map(|p| ts.name_str(p.0).to_string())).collect(),
            return None;
            scan(body, n, &mut used, false);
            seen.clear();
            used,
            while let Some((node, under)) = work.pop() {
            work.push((t, 0u32));
            }
            }
            }
        &self,
        // (a parameter's type mentions earlier ones alone, so one pass from the end closes the set)
        // the parameters that `t`, a term under the first `depth` of them, mentions; `noting`: whether [`Carried`] rows are made of it
        body: TmId,
        for j in (0..n).rev() {
        for j in (0..n).rev() {
        if n == 0 && carried.is_empty() {
        if n > 0 {
        known: &BlockUses,
        let (mut seen, mut work) = (crate::hash::Set::<(TmId, u32)>::default(), Vec::new());
        let mut args = Vec::new();
        let mut by_signature = vec![false; n];
        let mut carried: Vec<Carried> = Vec::new();
        let mut scan = |t: TmId, depth: usize, used: &mut Vec<bool>, noting: bool| {
        let mut used = by_signature.clone();
        let n = self.params.len();
        scan(sig, n, &mut by_signature, true);
        sig: TmId,
        Some(BlockUse {
        ts: &antt_terms::syntax::Terms,
        use antt_terms::syntax::Ix;
        }
        }
        }
        }
        })
        };
    ) -> Option<BlockUse> {
    ///
    /// ([`crate::report::definition_name`] names it)
    /// [`BlockUse`] of a definition whose signature `sig` and body `body` are terms under this telescope. `None` if there is nothing to tell: the
    /// A parameter is used if the term mentions it, or if the type of a used parameter does. A mention of a definition of the same blocks, applied
    /// at how many places the signature applies it
    /// block, a definition of another module or one installed from the cache), and where it is applied to anything else than those variables.
    /// how many of its blocks' parameters it does not use: so many arguments ride along at each mention
    /// mention of them all. Elsewhere all that it is applied to counts: where its use is not known (a `data`, a `record`, a member of a `mutual`
    /// per parameter, outermost first: its name, and its type as a term under the parameters before it
    /// per parameter: whether the elaborated signature or body does
    /// per parameter: whether the elaborated signature uses it
    /// So where this errs on a parameter, it calls one used that is not. [`BlockUse::carried`] errs the other way: what is not known gets no row.
    /// telescope has no parameter, and the signature carries nothing.
    /// the definitions that the signature names and that take block parameters of their own which they do not use, in the order met
    /// the parameters' names, outermost first
    /// to the blocks' own variables, as a mention from inside its own block is, counts by what that definition uses (`known`), and not as a
    pub by_signature: Vec<bool>,
    pub carried: Vec<Carried>,
    pub definition: antt_terms::syntax::DefId,
    pub fn block_use(
    pub mentions: u32,
    pub parameters: Vec<String>,
    pub params: Vec<(antt_terms::syntax::Name, TmId)>,
    pub unused: u32,
    pub used: Vec<bool>,
    }
#[derive(Clone, Debug, Default)]
#[derive(Clone, Debug, Default, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! Anonymous modules, `module _ {ℓ̄} (Γ) where …` (spec §4.12). A block's telescope Γ is a shared prefix of every declaration inside it, so the kernel sees
//! ordinary closed declarations. Here: which blocks a row stands in, and which of their parameters a definition uses.
/// A definition that a signature names, and that takes more of its blocks' parameters than it uses ([`BlockUse::carried`]).
/// definition takes them all, used or not (spec §4.12): this only tells.
/// The enclosing blocks' telescope.
/// What is known so far of the definitions that this run has admitted: [`BlockUse::used`] of each. So the analysis reads no other declaration.
/// Which parameters of the `module _` blocks around it a definition uses, for `antt report`. A
impl ModuleTelescope {
pub struct BlockUse {
pub struct Carried {
pub struct ModuleTelescope {
pub type BlockUses = crate::hash::Map<antt_terms::syntax::DefId, Vec<bool>>;
use antt_terms::syntax::{Tm as K, TmId};
}
}
}
}
