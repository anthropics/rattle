































































                        name: ext.name(),
                        requires: req,
                    "native extension {:?} binds {name}, which is not of its module",
                    "native extension {:?} lists itself as a requirement",
                    "native extension {:?} requires {req:?}, which is not registered (registered: {})",
                    by_name.contains_key(req),
                    comma_list(all.iter().map(|e| e.name()))
                    ext.name()
                    ext.name()
                    ext.name(),
                    known: self.names(),
                    name: name.to_string(),
                    name: name.to_string(),
                    own.as_ref().is_none_or(|own| name.starts_with(own)),
                    req != ext.name(),
                    return Err(NativeSelectError::MissingRequirement {
                    spec: spec.to_string(),
                    });
                !modules.iter().enumerate().any(holds),
                "a test extension"
                "duplicate native extension name {name:?}: {ext:?} and {:?}",
                "native extension name {name:?} is not lowercase ASCII letters, digits and '-'"
                "two native extensions ship a module at or below {a}"
                "{spec:?}"
                );
                );
                );
                .contains("this build has none")
                .flat_map(|it| [it.sort()].into_iter().chain(it.ops().iter().copied()));
                .to_string()
                assert!(
                assert!(
                assert!(
                displaced.is_none(),
                displaced.unwrap()
                hash(&Lit { ext, bytes }) & 0xffff
                if !set.contains(req) {
                known: vec!["nat", "list", "str"]
                let (ext, bytes) = (ExtIx(0), (k << 42).to_le_bytes().into());
                let (name, source) = ("Prim.Native.Q", "");
                matches!(r.select(spec), Err(NativeSelectError::EmptyName { .. })),
                name: "int".into(),
                name: "list",
                requires: "nat"
                return Err(NativeSelectError::EmptyName {
                return Err(NativeSelectError::NamedTwice {
                return Err(NativeSelectError::Unknown {
                self.0
                Some(NativeModule { name, source })
                well_spelled(name),
                |(j, b): (usize, &&str)| j != k && format!("{b}.").starts_with(&format!("{a}."));
                }
                });
                });
                });
            "a test extension"
            "{} native extensions registered; NativeSet holds at most {MAX_EXTENSIONS}",
            );
            );
            );
            );
            .all
            .all(|b| b.is_ascii_lowercase() || b.is_ascii_digit() || b == b'-')
            .bytes()
            .entries(self.iter().map(|(_, e)| e.name()))
            .enumerate()
            .eq(other.iter().map(|(_, e)| e.name()))
            .filter(|(k, _)| self.mask & (1 << k) != 0)
            .find(|b| b.sort.data == data)
            .finish()
            .get(name)
            .is_some_and(|(ix, _)| self.contains_ix(ix))
            .iter()
            .iter()
            .iter()
            .map(|(_, e)| e.name())
            .map(|(k, &e)| (ExtIx(k as u8), e))
            .map(|b| b.ext)
            .map(|k| (ExtIx(k as u8), self.all[k]))
            .position(|e| e.name() == name)
            .then(|| self.registry.all[ix.0 as usize])
            all.len()
            all.len() <= MAX_EXTENSIONS,
            assert!(
            assert!(
            assert!(
            assert!(
            assert!(places.len() > 900, "{} places", places.len());
            crate::words::in_words(&e).to_string(),
            crate::words::in_words(&NativeRegistry::EMPTY.select("nat").unwrap_err())
            e,
            e,
            Err(NativeSelectError::NamedTwice { name: "nat".into() })
            fn module(&self) -> Option<NativeModule> {
            fn name(&self) -> &'static str {
            fn summary(&self) -> &'static str {
            for &req in ext.requires() {
            for &req in ext.requires() {
            for name in bound {
            if name.is_empty() {
            if set.contains_ix(ix) {
            last_op: 0,
            let bound = (ext.scalar().into_iter())
            let displaced = by_name.insert(name, ext);
            let holds =
            let name = ext.name();
            let name = raw.trim();
            let own = ext.module().map(|it| format!("{}.", it.name));
            let place = |k: u64| {
            let places: std::collections::HashSet<u64> = (1..=1_000).map(place).collect();
            let Some((ix, _)) = self.get(name) else {
            NativeSelectError::MissingRequirement {
            NativeSelectError::Unknown {
            ops: Vec::new(),
            r#"--allow-native-ext: no native extension is named "int"; the available ones are nat, list, str"#
            r.select("nat,list,nat"),
            return None;
            self.0
            self.1
            set,
            set.mask |= 1 << ix.0;
            sorts: Vec::new(),
            }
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
        #[derive(Debug)]
        && name
        &[]
        &[]
        &[]
        &self.ops
        (ix.0 as usize) < MAX_EXTENSIONS && self.mask & (1 << ix.0) != 0
        );
        );
        );
        );
        );
        );
        // once a client's item is in, the set is fixed
        1
        assert!(
        assert!(
        assert!(!g.holds_only_prelude());
        assert!(d.is_empty());
        assert!(g.natives().is_empty() && g.holds_only_prelude());
        assert!(late.is_err(), "with_natives after an admission must panic");
        assert!(registry().select("str,list,nat").is_ok());
        assert!(s.contains("nat") && s.contains("list") && !s.contains("str"));
        assert!(s.get(ExtIx(2)).is_none());
        assert!(said.contains("name it too (nat,list)"), "{said}");
        assert!(self.sort_of(b.ext).is_none() && self.ext_of(b.sort).is_none());
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!(
        assert_eq!((ix, e.name()), (ExtIx(1), "list"));
        assert_eq!(d, NativeSet::none_of(registry()));
        assert_eq!(d.names(), Vec::<&str>::new());
        assert_eq!(format!("{s:?}"), r#"{"nat", "list"}"#);
        assert_eq!(g.natives(), set);
        assert_eq!(g.natives().registry().names(), ["nat", "list", "str"]);
        assert_eq!(s, r.select("nat,list").unwrap());
        assert_eq!(s.get(ix).map(|e| e.name()), Some("list"));
        assert_eq!(s.names(), ["nat", "list"]);
        assert_ne!(s, r.select("nat").unwrap());
        f.debug_set()
        false
        fn name(&self) -> &'static str {
        fn requires(&self) -> &'static [&'static str] {
        fn summary(&self) -> &'static str {
        for &ext in all {
        for &ext in all {
        for (_, ext) in set.iter() {
        for (k, a) in modules.iter().enumerate() {
        for hash in [&lit_hash as &dyn Fn(&Lit) -> u64, &in_a_task] {
        for raw in spec.split(',') {
        for spec in ["", " ", "nat,", ",nat", "nat,,list"] {
        g.add_built_in("T", &[], ty1, ty0);
        if def.0 > self.last_op {
        impl NativeExtension for Ships {
        known: Vec<&'static str>,
        let (ix, e) = r.get("list").unwrap();
        let d = NativeSet::default();
        let e = registry().select("list").unwrap_err();
        let e = registry().select("nat,int").unwrap_err();
        let g = crate::Globals::on(crate::StackBudget::UNLIMITED);
        let g = g.with_natives(set);
        let in_a_task = |l: &Lit| LitState::default().hash_one(l);
        let late = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| g.with_natives(set)));
        let level = |n| g.terms().level(crate::level::Level::constant(n));
        let modules = Vec::from_iter(all.iter().filter_map(|it| Some(it.module()?.name)));
        let mut by_name: BTreeMap<&'static str, ExtensionRef> = BTreeMap::new();
        let mut g = g;
        let mut set = NativeSet::none_of(*self);
        let r = registry();
        let r = registry();
        let s = r.select("list, nat").unwrap();
        let said = crate::words::in_words(&e).to_string();
        let set = registry().select("nat,list").unwrap();
        let ty0 = g.terms().add(crate::syntax::Tm::Type(level(0)));
        let ty1 = g.terms().add(crate::syntax::Tm::Type(level(1)));
        name: &'static str,
        name: String,
        NativeBindings {
        NativeRegistry { all }
        NativeRegistry::new(&ALL)
        NativeRegistry::new(&BOTH);
        NativeRegistry::new(&DUP);
        NativeRegistry::new(&ONLY);
        NativeRegistry::new(&ONLY);
        NativeRegistry::new(&ONLY);
        NativeSet { registry, mask: 0 }
        NativeSet::none_of(NativeRegistry::EMPTY)
        None
        None
        Ok(set)
        requires: &'static str,
        self.0 as usize
        self.all
        self.all.iter().map(|e| e.name()).collect()
        self.contains_ix(ix)
        self.iter()
        self.iter().map(|(_, e)| e.name()).collect()
        self.last_op = self.last_op.max(op.def.0);
        self.mask == 0
        self.ops.iter().find(|o| o.def == def).copied()
        self.ops.push(op);
        self.registry
        self.registry
        self.registry
        self.set
        self.set.get(ext).and_then(|e| e.scalar())
        self.set.get(ext).map(|e| e.name())
        self.sorts
        self.sorts.iter().find(|b| b.ext == ext).map(|b| b.sort)
        self.sorts.iter().find(|b| b.sort == sort).map(|b| b.ext)
        self.sorts.push(b);
        static BAD: Ext = Ext("Nat", &[]);
        static BOTH: [ExtensionRef; 2] = [&Ships("a"), &Ships("b")];
        static DUP: [ExtensionRef; 2] = [&NAT, &NAT2];
        static LOOP: Ext = Ext("loop", &["loop"]);
        static NAT2: Ext = Ext("nat", &[]);
        static ONLY: [ExtensionRef; 1] = [&BAD];
        static ONLY: [ExtensionRef; 1] = [&LIST];
        static ONLY: [ExtensionRef; 1] = [&LOOP];
        struct Ships(&'static str);
        unimplemented!("the extension lists operation #{op} in `ops` but does not define `reduce`")
        use crate::syntax::{Lit, LitState, lit_hash};
        use std::hash::BuildHasher;
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
    !name.is_empty()
    #[derive(Debug)]
    #[inline]
    #[should_panic(expected = "duplicate native extension name \"nat\"")]
    #[should_panic(expected = "is not lowercase ASCII")]
    #[should_panic(expected = "lists itself as a requirement")]
    #[should_panic(expected = "requires \"nat\", which is not registered")]
    #[should_panic(expected = "ship a module at or below Prim.Native.Q")]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    #[test]
    ///
    /// # Panics
    /// (`Prim.Native.Nat.ℕ`).
    /// (blanks around a name ignored). Every name must be registered and named once, and every
    /// [`NativeSet::default`] is a selection from.
    /// [`ScalarLiterals::shape`]) applied to literal fields. `(zero, []) ↦ 0`, `(suc, [n]) ↦ n+1`.
    /// `name` was named but `requires`, which it needs, was not.
    /// `nat`: a native list's length is a native natural). Enabling this one without them is
    /// `peel` that answers within this shape yields a constructor of the bound sort applied to
    /// `set` enabled, nothing bound yet.
    /// A constructor without fields, by its index in the result type's declaration.
    /// A literal of the operation's result sort, by its canonical payload.
    /// A name no registered extension has.
    /// A PROOF FIELD: a field of another type, which at every literal of the sort, read at the
    /// A registry holding nothing: what a host with no extensions compiled in passes, and what
    /// are admitted under (`Prim.Native.Nat.◌+◌`). An operation is named elsewhere by its index here.
    /// arguments; for a sealed definition, what its term evaluates to under its own face alone. The kernel cannot check
    /// assumed definition computes only where that is unsealed: such a constructor folds in one file, and a
    /// binding's to vouch for: each peel tests it.)
    /// check them: after the module, and before it binds. An entry `M.core` is core text for the child `M`. The kernel reads nothing of them.
    /// checks both).
    /// checks their number against the constructor's declaration, and each field's payload by
    /// declaration at which it does not open: the sort might be empty, and a literal
    /// declaration order (`[[], [Own]]` for ℕ's `zero | suc n`). Binding refuses a declaration
    /// default — contributes nothing: enabling such an extension binds no type.
    /// digits and `-`, unique among the extensions of one registry ([`NativeRegistry::new`]
    /// Each is bound to its definition by [`crate::Globals::bind_native_op`].
    /// extension by name, never by index).
    /// extension no registry holds, or this one itself, is a bug [`NativeRegistry::new`] panics on.
    /// fields before it, computes, in every file, to a record type with no fields. It has no payload: where a
    /// for each field that is no proof field. The kernel
    /// function of the arguments alone, in proportion to the work, so that a task's step count
    /// literal is opened the kernel fills in that type's one element. A type that reaches a sealed or an
    /// name not spelled as [`NativeExtension::name`] says, a requirement that names no extension
    /// No name, or an empty one (`""`, `"nat,"`, `",list"`).
    /// Nothing enabled, out of `registry`.
    /// Numbers that agree in their low bytes start at many places of a table.
    /// numeral's digits, or a quoted text with its quotes. `parse(print(b)) == Some(b)` for canonical `b`.
    /// of `all` or the extension itself, two extensions of which one's module is the other's or lies below it, a sort or an operation outside the extension's own module, or more than [`MAX_EXTENSIONS`] entries.
    /// On what can only be a mistake in the implementing crate, so that it fails the first test
    /// One canonical payload. Binding opens it all the way down to constructors, and refuses a
    /// One constructor layer of the literal: `0 ↦ (zero, [])`, `n+1 ↦ (suc, [n])`, with a payload
    /// One extension named twice.
    /// One line for `antt --help`: what the extension makes native.
    /// Operation `op` on literal arguments, one payload per argument of the bound definition.
    /// or contributes no scalar literals).
    /// peel stops the task in another (the binding refuses such a type: [`crate::Globals::bind_native_literals`]).
    /// Record a bound operation (validated by the caller, [`crate::Globals::bind_native_op`]).
    /// Record a bound sort (validated by the caller, [`crate::Globals::bind_native_literals`]).
    /// refused when the flag is read ([`NativeSelectError::MissingRequirement`]); naming an
    /// requirement of a named extension must be named too — nothing is enabled implicitly, so
    /// run rather than some user's: two extensions with one name (each name is inserted into a map and the displaced entry must be `None`), a
    /// set (and what the report prints).
    /// stays a function of the program and still bounds its time.
    /// tested of each payload that comes from outside the extension.
    /// that: it is what the flag trusts. It does check that the answer has the definition's result type.
    /// The answer must be what the definition's checked body evaluates to on the same
    /// The canonical payload that `text` denotes, or `None` if `text` is not a literal of this extension. A front end hands over a
    /// The child modules of that module, each under its whole name (`Prim.Native.Nat.add`), in the order in which a front end is to
    /// The constructor shape `peel` speaks in: the fields of each constructor of the sort, in
    /// The data type the literals inhabit, by the name it is admitted under in the session
    /// The definitions this extension computes natively on literal arguments, by the names they
    /// The enabled extension `ext`'s name (for messages and content hashes, which spell an
    /// The enabled extension at `ix`, if that one is enabled.
    /// The enabled extensions with their indices, in registration order.
    /// The enabled names, in registration order: what the flag would say to enable exactly this
    /// The extension whose literals inhabit `sort`, if it is a bound native sort.
    /// The extension whose literals inhabit declaration `data`'s one sort, if it is bound.
    /// The extension's SCALAR literals, if it contributes any: which data
    /// The extensions that must be enabled together with this one, by name (`list` requires
    /// the flag as written is the whole list of what the run trusts.
    /// the greatest number of a definition that an operation is bound to: most definitions have a greater one
    /// The inverse of [`ScalarLiterals::peel`]: the payload of constructor `con` (an index into
    /// The literal as the core format and error messages write it (decimal, for ℕ).
    /// The module the extension ships, if any: the declarations its literals and operations are
    /// The name `--allow-native-ext` and the report spell it by: lowercase ASCII letters,
    /// The operation bound to definition `def`, if any.
    /// The operations bound so far, in binding order.
    /// The position in the registry's list.
    /// The registered extension named `name`, with its index.
    /// The registered names, in registration order.
    /// The registry over `all`.
    /// The registry this is a selection from.
    /// The scalar-literal interface of the enabled extension `ext` (`None` if it is not enabled
    /// The set `--allow-native-ext SPEC` names: `SPEC` is extension names separated by commas
    /// The sort `ext`'s literals inhabit, once bound.
    /// The sort itself.
    /// The sort that the literals of the extension of this name inhabit, bound earlier.
    /// The steps to charge for [`ScalarLiterals::reduce`] on these arguments, before it runs: a
    /// the test of the extension whose literal it is.
    /// to be bound to. The kernel reads nothing of it. A front end that enables the extension is
    /// to check it like any module and then bind what it declares.
    /// type they inhabit and how to peel, print, parse and validate a payload. `None` — the
    /// well-typed literals, whatever declaration the name resolved to. (A proof field is not the
    /// Whether `bytes` is a canonical payload (what the single encoder would produce). It is
    /// Whether it is one of `antt-native`'s. A host's extension keeps the default, so that a cache tells it apart by what it states and not by its name alone.
    /// Whether the extension named `name` is enabled.
    /// Whether the registry's extension `ix` is enabled.
    /// whose constructors do not have exactly these fields; so every
    /// would be a NEW inhabitant rather than an abbreviation (soundness-ledger I12).
    all: &'static [ExtensionRef],
    Con(u32),
    EmptyName { spec: String },
    fn a_badly_spelled_name_panics_at_construction() {
    fn a_dangling_requirement_panics_at_construction() {
    fn a_duplicate_name_panics_at_construction() {
    fn a_requirement_must_be_named_explicitly() {
    fn a_self_requirement_panics_at_construction() {
    fn a_session_carries_the_set_it_was_opened_with_and_refuses_a_late_change() {
    fn an_unknown_name_is_refused_and_the_known_ones_listed() {
    fn children(&self) -> &'static [NativeModule] {
    fn comes_with_antt(&self) -> bool {
    fn construct(&self, con: u32, fields: &[&[u8]]) -> Vec<u8>;
    fn cost(&self, _op: usize, _args: &[&[u8]]) -> u64 {
    fn default() -> NativeSet {
    fn empty_and_repeated_names_are_refused() {
    fn eq(&self, other: &NativeSet) -> bool {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
    fn is_canonical(&self, bytes: &[u8]) -> bool;
    fn literals_that_agree_in_their_low_bytes_hash_apart() {
    fn module(&self) -> Option<NativeModule> {
    fn name(&self) -> &'static str;
    fn one_module_in_two_extensions_panics_at_construction() {
    fn ops(&self) -> &'static [&'static str] {
    fn parse(&self, text: &str) -> Option<Vec<u8>>;
    fn peel(&self, bytes: &[u8]) -> Peeled;
    fn print(&self, bytes: &[u8]) -> String;
    fn reduce(&self, op: usize, _args: &[&[u8]]) -> Produced {
    fn registry() -> NativeRegistry {
    fn requires(&self) -> &'static [&'static str] {
    fn scalar(&self) -> Option<&dyn ScalarLiterals> {
    fn select_names_in_any_order_yields_the_set_in_registration_order() {
    fn shape(&self) -> &'static [&'static [Field]];
    fn sort(&self) -> &'static str;
    fn summary(&self) -> &'static str;
    fn the_default_set_is_empty_and_equal_to_an_empty_selection() {
    fn witness(&self) -> Vec<u8>;
    impl NativeExtension for Ext {
    last_op: u32,
    Lit(Vec<u8>),
    mask: Mask,
    MissingRequirement {
    NamedTwice { name: String },
    names.collect::<Vec<_>>().join(", ")
    Of(&'static str),
    ops: Vec<NativeOp>,
    Own,
    Proof,
    pub con: u32,
    pub const EMPTY: NativeRegistry = NativeRegistry { all: &[] };
    pub const fn none_of(registry: NativeRegistry) -> NativeSet {
    pub fields: Vec<Vec<u8>>,
    pub fn contains(&self, name: &str) -> bool {
    pub fn contains_ix(&self, ix: ExtIx) -> bool {
    pub fn ext_of(&self, sort: crate::syntax::SortRef) -> Option<ExtIx> {
    pub fn ext_of_data(&self, data: crate::syntax::DataId) -> Option<ExtIx> {
    pub fn get(&self, name: &str) -> Option<(ExtIx, ExtensionRef)> {
    pub fn index(self) -> usize {
    pub fn is_empty(&self) -> bool {
    pub fn iter(&self) -> impl Iterator<Item = (ExtIx, ExtensionRef)> + '_ {
    pub fn name(&self, ext: ExtIx) -> Option<&'static str> {
    pub fn names(&self) -> Vec<&'static str> {
    pub fn names(&self) -> Vec<&'static str> {
    pub fn new(all: &'static [ExtensionRef]) -> NativeRegistry {
    pub fn registry(&self) -> NativeRegistry {
    pub fn scalar(&self, ext: ExtIx) -> Option<&'static dyn ScalarLiterals> {
    pub fn select(&self, spec: &str) -> Result<NativeSet, NativeSelectError> {
    pub fn set(&self) -> NativeSet {
    pub name: &'static str,
    pub source: &'static str,
    pub(crate) arity: u32,
    pub(crate) def: crate::syntax::DefId,
    pub(crate) ext: ExtIx,
    pub(crate) ext: ExtIx,
    pub(crate) fields: Vec<Vec<Option<ExtIx>>>,
    pub(crate) fn bind(&mut self, b: NativeSort) {
    pub(crate) fn bind_op(&mut self, op: NativeOp) {
    pub(crate) fn get(&self, ix: ExtIx) -> Option<ExtensionRef> {
    pub(crate) fn op_of(&self, def: crate::syntax::DefId) -> Option<NativeOp> {
    pub(crate) fn ops(&self) -> &[NativeOp] {
    pub(crate) fn sort_of(&self, ext: ExtIx) -> Option<crate::syntax::SortRef> {
    pub(crate) fn unbound(set: NativeSet) -> NativeBindings {
    pub(crate) op: usize,
    pub(crate) result: crate::syntax::SortRef,
    pub(crate) sort: crate::syntax::SortRef,
    registry: NativeRegistry,
    set: NativeSet,
    sorts: Vec<NativeSort>,
    static ALL: [ExtensionRef; 3] = [&NAT, &LIST, &STR];
    static LIST: Ext = Ext("list", &["nat"]);
    static NAT: Ext = Ext("nat", &[]);
    static STR: Ext = Ext("str", &[]);
    struct Ext(&'static str, &'static [&'static str]);
    Unknown {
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
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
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
    },
#[cfg(test)]
#[derive(Clone, Copy)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug)]
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[derive(Clone, Copy, PartialEq, Eq, Debug)]
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash, Debug)]
#[derive(Clone, Debug)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, Debug, PartialEq, Eq)]
#[derive(Clone, PartialEq, Eq, Debug)]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//!
//!
//!
//!
//! **What an extension owes stands in one place: `docs/native-extensions.md`.** Where a comment here and that page differ, the page
//! `NativeExtension` interface, part of which is a name; a flag `--allow-native-ext ext1,ext2,...`
//! a kernel peels a literal into the constructor term it abbreviates wherever a rule
//! A native extension is a Rust value, compiled into the binary, that will give one data type
//! arguments are literals. Still to come: sequence
//! by the binary from the implementing crate's immutable list, which the binary names once, and
//! declared in an ordinary checked module (`Prim/Native/<Name>.antt`) a native representation of
//! definition bound as one of the extension's OPERATIONS takes the extension's answer when its
//! enables them, and its `--help` text shows all available extension names; the master map of
//! extensions makes sure the names don't collide, by inserting and unwrapping the optional old value.
//! handed down from there — nothing reaches for a global), the set a session has enabled and the
//! is meant, and the comment is to be mended.
//! its closed canonical forms and native computation of some of its operations on those forms —
//! line of description), the registry of everything compiled in ([`NativeRegistry`], built once
//! literals for lists. Three shipped extensions bind a sort: `nat`, `char` and `string` (crates/antt-native).
//! matches on a constructor; a constructor applied to literals folds back into one, and a
//! Native extensions — the kernel's side of `--allow-native-ext`.
//! naturals of any size (`nat`), lists with a native spine (`list`). The design: every extension satisfies a
//! parse / is_canonical over opaque canonical byte strings; the term arena interns the payloads, and
//! SCALAR LITERALS ([`ScalarLiterals`]): an extension
//! sorts bound to it ([`NativeSet`], [`NativeBindings`], fields of the session's tables), and
//! that contributes them names the checked data type they inhabit and supplies peel / print /
//! The trait lives here; its implementations live in `crates/antt-native`, where their dependencies go.
//! What exists of that design: the trait's IDENTITY (a name, the extensions it requires, one
///
///
///
/// ([`NativeModule`]): it tests their names, their types and their shape. So whoever
/// (`Prim.Native.Nat`) and its text. An operation's native answer must
/// (the binding rule makes each of them a sort that carries literals).
/// (ℕ: `zero`, `suc : ℕ → ℕ`; shape `[[], [Own]]`), and at which [`ScalarLiterals::witness`] opens
/// [`Field::Proof`] says, and panics if not. `--allow-native-ext` TRUSTS the rest: the law above,
/// [`ScalarLiterals::reduce`] agrees with its checked body, and, of a literal that nothing has
/// `Hash` for a cache key, when one is wanted, must hash the names likewise.
/// A bound native operation ([`crate::Globals::bind_native_op`]): the definition, which
/// A bound native sort: the enabled extension whose scalar literals inhabit it, the sort, and for
/// again a closed element of an empty type.
/// agree with the body written HERE, which is why the text ships with the extension.
/// all the way down to constructors, so that a literal's
/// An extension's module ([`NativeExtension::module`]): the name a file imports it by
/// An extension's place in its registry's list: how an enabled extension will be named inside
/// answer within `shape` (the kernel checks each answer against it and fails the task otherwise).
/// available.
/// binds answers for that. Bound to a definition of the right name and type with another body, an
/// bound, which has no cycle. Given that, conversion on literals is the inductive
/// compared by what is selected from them, not by address: two empty selections are equal
/// constructor term: by the binding rule, and at a proof field by the test that each peel makes).
/// constructor, by its index in the sort's declaration order, and its fields but for the proof
/// constructors, whose every constructor field is the sort itself, a sort bound earlier or a proof
/// each field of each of its constructors the extension whose literals inhabit the field's sort,
/// each one's literals and operations are bound to so far. A field of the session's tables. A session
/// equality is the value's equality): by induction over the sorts in the order in which they were
/// Every extension compiled into this binary, in the implementing crate's order, names checked
/// every task and thread of a session, never holding anything a task produced.
/// extension whose Rust keeps every other law above gives a closed element of an empty type. Bound
/// field ([`Field::Proof`]), whose constructors' fields are exactly [`ScalarLiterals::shape`]
/// fields, which have no payload — each the canonical payload of a literal of the field's sort
/// flag, which is the kernel exactly as it is without this module; a host that has a registry
/// How the kernel holds an extension: a reference to the implementing crate's constant.
/// in reach says [`NativeSet::none_of`] instead, so that the set can still name what was
/// inhabit is an ordinary checked data declaration; binding it ([`crate::Globals::bind_native_literals`])
/// key) spells the extension by NAME, never by index.
/// literals that the data type has no element for; and with an operation that answers at them,
/// mutually inverse on canonical payloads, that each operation's
/// One constructor layer peeled off a scalar literal ([`ScalarLiterals::peel`]): the
/// One native extension, as the kernel and the command line know it. Implementations are
/// one-layer expansion is a constructor of THAT declaration applied to literals of its fields'
/// opened, what [`Field::Proof`] says. A verdict can rest on such a literal.
/// operation of which extension answers for it, how many arguments it takes (each of a bound
/// or `None` for a proof field ([`crate::Globals::bind_native_literals`]).
/// order whatever order the flag named them in (the set, not its spelling, is the session's
/// payloads are equal iff their complete expansions are the same constructor term (so byte
/// property). `Copy`; the default is the empty set over the EMPTY registry — a session with no
/// renumbers — so anything written out (a literal in a `.core.antt` file, a report, a cache
/// requires it to be a single sort with no parameters, indices, level parameters or higher
/// sort) and the sort of its result.
/// sorts, and the sort is inhabited without literals. `peel` must
/// stateless values (unit structs in `antt-native`): `Send + Sync`, shared by reference between
/// strings. The type they
/// substitution (a literal is closed), with subject reduction (a peeled layer is a well-typed
/// that these are pure functions, that `print` and `parse` are
/// The enabled-set representation [`MAX_EXTENSIONS`] derives from.
/// The extensions a session has enabled: a subset of one registry, iterated in registration
/// The kernel CHECKS, at every peel and fold, only that `peel` and `construct` undo each other on
/// The kernel does not know whether those are the ones that the extension was written for
/// The last two are no statements about the extension's Rust alone. They say that the Rust AGREES
/// The LAW conversion on literals rests on: every payload has a finite `peel`-expansion, and two
/// The most extensions one registry holds: [`NativeSet`] is a [`Mask`] over the registry's list.
/// the payloads in hand, and at every peel that each proof field's type computes as
/// The spelling [`NativeExtension::name`] promises.
/// to a data type whose proof field is stricter than the extension's test of canonicity, it has
/// Two sets are equal when they enable the same names in the same order (registries are
/// type's own judgmental equality decided faster, and an equivalence, stable under
/// unique. Built once by the host (`antt`'s `main`, from `antt_native::ALL`) and passed to
/// values and terms (one byte). Stable for a given binary only — inserting into the list
/// What a native operation answers ([`ScalarLiterals::reduce`]).
/// What a session knows of its native extensions: the enabled set, and the sort and definitions
/// What one field of a constructor is, at a sort that carries literals ([`ScalarLiterals::shape`]).
/// What the kernel asks of an extension whose literals are SCALARS — opaque canonical byte
/// whatever reads the flag; `Copy`.
/// whatever they select from; one binary has one registry, so "same order" costs nothing). A
/// Why a `--allow-native-ext` argument was refused. An unknown name comes with the known ones.
/// with no flag holds the empty set and no binding, and then admits no term that holds a literal.
/// WITH THE DECLARATIONS THAT IT IS BOUND TO: the operations' bodies, and the proof fields' types.
fn comma_list<'a>(names: impl Iterator<Item = &'a str>) -> String {
fn well_spelled(name: &str) -> bool {
impl Default for NativeSet {
impl Eq for NativeSet {}
impl ExtIx {
impl fmt::Debug for NativeSet {
impl NativeBindings {
impl NativeRegistry {
impl NativeSet {
impl PartialEq for NativeSet {
mod tests {
pub const MAX_EXTENSIONS: usize = Mask::BITS as usize;
pub enum Field {
pub enum NativeSelectError {
pub enum Produced {
pub struct ExtIx(u8);
pub struct NativeBindings {
pub struct NativeModule {
pub struct NativeRegistry {
pub struct NativeSet {
pub struct Peeled {
pub trait NativeExtension: Send + Sync + fmt::Debug + 'static {
pub trait ScalarLiterals: Send + Sync {
pub type ExtensionRef = &'static dyn NativeExtension;
pub(crate) struct NativeOp {
pub(crate) struct NativeSort {
type Mask = u32;
use std::collections::BTreeMap;
use std::fmt;
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
}
