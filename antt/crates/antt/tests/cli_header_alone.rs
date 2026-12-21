// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! What a module's HEADER and its `open` lines learn of other modules is held by the module's checked file (docs/packaging.md §4.3a).
//! The incremental oracle makes every edit of its kinds in one fixture library. These are cases that were
//! made up one by one, most of them for a thing that such a line ALONE looks at, or that a report prints and no text writes: a name that no
//! declaration uses, a record's field, a fixity, a row that denotes a module, a qualifier spelled as a library is named.
//!
//! How a case is run, and what must be the same: `common/edited.rs`.
//!
//! Eighteen of the cases failed when they were written. In twelve the cache said yes to a text that a check from
//! scratch refuses; in one of those it accepted a theorem whose statement, as the text read after the edit, its proof did not prove.
//! In the other six nothing is refused, and a kept file's bytes had gone stale (in four of them, the words of a note).
//!
//! A case named "a witness for K: …" is there to fail if reads of kind K (`antt_elab::incr::ReadKind`) stopped being written down while
//! every other kind still was. The tree has no switch for that: a scratch build outside it drops one kind at a time, and
//! `ANTT_HEADER_CASES` picks the cases.
//!
//! The last test is of the other side, which the cases cannot see: that a row which nobody uses costs nobody anything.

mod common;

use common::edited::{Case, Under, all_tell_the_same};
use common::lib_summary;
use std::path::{Path, PathBuf};
use std::process::Command;

/// The natural numbers, which most of the cases' modules begin with.
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

/// [`NAT`] and a record with two fields.
const REC: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub record R : Type 0 where\n  pub f : ℕ\n  pub g : ℕ\n";

/// A declaration that uses nothing but `ℕ` and `zero`.
const N: &str = "\nabbrev pub n : ℕ\nn = zero\n";

/// [`NAT`] and a record whose body declares a fixity for a field.
const RECOP: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\npub record R : Type 0 where\n  infixl 6 ◌⊕◌\n  pub ◌⊕◌ : ℕ → ℕ → ℕ\n  pub g : ℕ\n";

/// [`NAT`] and an operator with its fixity.
const OPS: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\n◌+◌ n m = n\n";

/// [`NAT`], `◌+◌`, and a record with a field that is an operator.
const ROP: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\n◌+◌ n m = n\n\npub record R : Type 0 where\n  infixl 7 ◌⊕◌\n  pub ◌⊕◌ : ℕ → ℕ\n  pub g : ℕ\n";

/// Writes the field infix beside `◌+◌`: how it is read goes by the two fixities.
const USES: &str = "\nabbrev pub k : R → ℕ\nk r = r ⊕ zero + zero\n";

/// As [`ROP`], with a `◌+◌` that gives its second argument.
const ROP2: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\ninfixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\n◌+◌ n m = m\n\npub record R : Type 0 where\n  infixl 7 ◌⊕◌\n  pub ◌⊕◌ : ℕ → ℕ\n  pub g : ℕ\n";

/// A statement that holds by computation while `⊕` binds tighter than `+`, and not otherwise.
const THM: &str =
    "\nabbrev pub thm : (r : R) → Id ℕ (r ⊕ zero + suc zero) (suc zero)\nthm r = refl\n";

/// A data type and a definition of it, for a report to print.
const TAGS: &str = "pub data Tag : Type 0 where\n  tag : Tag\n  more : Tag → Tag → Tag\n\nabbrev pub t0 : Tag\nt0 = tag\n";

/// The one module of the second library.
const YS: &str = "pub data Y : Type 0 where\n  y0 : Y\n  y1 : Y\n";

/// A module that says nothing of interest.
const US: &str = "pub data U : Type 0 where\n  u : U\n";

/// A header whose qualifier is spelled as the second library is named. The note on `k` prints `t0`, behind the qualifier or whole.
const HD: &str = "use t.M as dep\nuse t.Mid\n\nabbrev pub k : dep.Tag\nk = search (dep.t0)\n";

/// Passes two rows of `M` on.
const AB: &str = "pub from t.M use Tag, t0\n\npub data U : Type 0 where\n  u : U\n";

/// Two data types of one declaration.
const MUT: &str = "mutual\n  pub data T : Type 0 where\n    t0 : T\n  pub data F : Type 0 where\n    f0 : F\n    f1 : F\n";

/// The natural numbers under other names, a record of one field, and a name for the record.
const REC1: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n\npub record R : Type 0 where\n  pub a : N\n\nabbrev pub R' : Type 0\nR' = R\n";

/// Makes a value of the record of [`REC1`], which it names by the other name alone.
const MAKES: &str = "\nabbrev pub mk : N → R'\nmk n = record { a = n }\n";

/// Two definitions that say the same, in one order and in the other.
const FQ: &str = "abbrev pub f : N → N\nf n = n\n\nabbrev pub q : N → N\nq n = n\n";
const QF: &str = "abbrev pub q : N → N\nq n = n\n\nabbrev pub f : N → N\nf n = n\n";

/// A data type of three constructors, a name for it, and a law whose statement holds the constructor `z`.
const LAWS: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n  o : N\n\nabbrev pub T : Type 0\nT = N\n\nabbrev pub naught : T\nnaught = z\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\na ≡ b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub Law : (T → T → T) → Type 0\nLaw g = (n : T) → g n z ≡ n\n";

/// The last line of [`LAWS`].
const LAW: &str = "Law g = (n : T) → g n z ≡ n\n";

/// A second data type with a constructor `z`.
const Z2: &str = "\npub data U : Type 0 where\n  z : U\n";

/// What the noted module's header brings of [`LAWS`]: neither `N` nor `z`.
const LAWS_USED: &str = "T, naught, ◌≡◌, Law";

/// `h` is admitted with a note, "`rw` took the first instance … `g a t.M.z`", whose spellings of the variable `a` and the constructor `z` go by
/// what surrounds `h`. The note is kept in the module's checked file.
const NOTED: &str = "\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) (a b : T)\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P a b x = rw e x\n";

/// [`NOTED`] with `a` and `b` implicit, so that the clause does not write them.
const NOTED_IMPLICIT: &str = "\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) {a b : T}\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P x = rw e x\n";

/// [`NOTED`] with `dep` for the variable `a`: the second library's name.
const NOTED_DEP: &str = "\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) (dep b : T)\n    → P dep (g b naught) → P (g dep naught) (g b naught)\nh g e P dep b x = rw e x\n";

/// [`NOTED`] with `a` and `b` written by another declaration alone: the clause has `_` for them, so in the note `a` is a name that antt makes
/// up from the hint.
const NOTED_HINTED: &str = "\nabbrev pub Sg : (T → T → T) → Type 1\nSg g = (e : Law g) (P : T → T → Type 0) (a b : T) → P a (g b naught) → P (g a naught) (g b naught)\n\n\
                            abbrev pub h : (g : T → T → T) → Sg g\nh g e P _ _ x = rw e x\n";

/// A module with one private item.
const SHUT: &str = "x : Type 1\nx = Type 0\n";

/// A shorthand `Al`, a public shorthand for a type that names it, and a definition with an implicit argument that nothing written tells.
const SHORT: &str = "pub data Tag : Type 0 where\n  tag : Tag\n\npub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n\n\
                     abbrev pub Al : Type 0\nAl = Tag\n\nabbrev pub W : Type 0\nW = Wrap Al\n\n\
                     abbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n";

/// Names neither `Al` nor `Tag`. The note on `k` prints the proof, `mk` at `Al`: by its name, or, if `Al` is private, as what it stands for.
const SH: &str = "from t.M use W, mk\n\nabbrev pub k : W\nk = search (mk)\n";

/// Two operators that are constructors, with their fixities; a type that holds a tree of them, written prefix, so that it says the same
/// whatever the fixities; and a value whose implicit argument a search solves to that tree.
const TREE: &str = "infixl 6 ◌+◌\ninfixl 7 ◌*◌\npub data E : Type 0 where\n  x : E\n  ◌+◌ : E → E → E\n  ◌*◌ : E → E → E\n\n\
                    pub data Wrap (e : E) : Type 0 where\n  w : Wrap e\n\nabbrev pub W : Type 0\nW = Wrap (◌+◌ x (◌*◌ x x))\n\n\
                    abbrev pub mk : {e : E} → Wrap e\nmk = w\n";

/// Writes neither operator. The note on `k` shows what the search found, with the implicit argument: `mk {e = x + x * x}`, or with
/// parentheses around the product if `◌*◌` does not bind tighter.
const FINDS_A_TREE: &str = "\nabbrev pub k : W\nk = search (mk)\n";

/// A record with a binary field, a value of it that does not unfold, and an `open` line that names the field as an operator, with a fixity line
/// for the name. `W` holds a tree of the field, written by projections, so that it says the same whatever the fixity.
const OPENS: &str = "data E : Type 0 where\n  x : E\n\nrecord R : Type 0 where\n  mul : E → E → E\n\nv : R\nv = record { mul = λ p q. p }\n\n\
                     infixl 7 ◌⊛◌\nopen v use mul as ◌⊛◌\n\ndata Wrap (e : E) : Type 0 where\n  w : Wrap e\n\n\
                     abbrev W : Type 0\nW = Wrap (v.mul (v.mul x x) x)\n\nabbrev mk : {e : E} → Wrap e\nmk = w\n";

/// Three data types, for a type that binds a variable.
const WRAP: &str = "pub data Tag : Type 0 where\n  tag : Tag\n\npub data D : Tag → Type 0 where\n  d : (t : Tag) → D t\n\npub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n\n";

/// A type whose body binds `x`, and a value whose implicit argument a search solves to it.
const BINDS: &str = "abbrev pub W : Type 0\nW = Wrap ((x : Tag) → D x)\n\nabbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n";

/// The note on `k` shows what the search found, with the implicit argument: `mk {A = (x : t.M.Tag) → t.M.D x}`.
const FINDS: &str = "\nabbrev pub k : W\nk = search (mk)\n";

/// A type, a public shorthand for a type that names it, and a definition with an implicit argument that nothing written tells.
const OUT_OF_REACH: &str = "pub data Tag : Type 0 where\n  tag : Tag\n\npub data Wrap (A : Type 0) : Type 0 where\n  w : Wrap A\n\n\
                            abbrev pub W : Type 0\nW = Wrap Tag\n\nabbrev pub mk : {A : Type 0} → Wrap A\nmk = w\n";

/// Names no `Tag`. The note on `k` prints the proof, `mk` at `Tag`.
const SH_THROUGH: &str = "from t.M use W, mk\n\nabbrev pub k : W\nk = search (mk)\n";

/// [`NAT`] and two definitions: a child of the module `F`.
const KID: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\nabbrev pub one : ℕ\none = suc zero\n\nunfoldable pub two : ℕ\ntwo = suc one\n";

/// `F` passes on all that its child `B` has.
const GLOB: &str = "mod B\npub from t.F.B use *\n";

/// Names `one` through `F`.
const THROUGH_F: &str = "use t.F\n\nabbrev pub k : F.ℕ\nk = F.one\n";

/// A module with a level that its names do not show.
const LEVELED: &str = "mod M {ℓ} where\n\npub data U : Type 0 where\n  u : U\n\npub T : Type 0\nT = U\n\npub v : T\nunfolding T\nv = u\n";
const AT_ONE: &str = "\npub k : t.M.T {1}\nk = v\n";

/// A module over a type, and what takes it at `U`.
const OVER_A_TYPE: &str =
    "mod M (A : Type 0) where\n\npub S : Type 0\nS = A\n\npub s : A → S\nunfolding S\ns a = a\n";
const TYPES: &str = "pub data U : Type 0 where\n  u : U\n\npub data V : Type 0 where\n  v : V\n";
const AT_U: &str = "\npub k : t.T.U → t.M.S (t.T.U → t.T.U)\nk x = s (λ y. x)\n";

/// Two records, and a module that passes each on under the name that it gives a module too: `A` for `M`, `B` for `Em`.
const BESIDE: &str = "pub record A : Type 1 where\n  pub f : Type 0\n\npub record B : Type 1 where\n  pub f : Type 0\n";
const PAIRS: &str = "pub use t.M as A\npub use t.Em as B\npub from t.Ty use A\npub from t.Ty use B\n\nabbrev pub y : Type 1\ny = Type 0\n";
const PRINTS_NOTHING: &str = "use t.F\n\nabbrev pub k : Type 1\nk = F.y\n";

/// A family by cases, and a text whose blank only a second run solves. The first run's words show the cases.
const BY_CASES: &str = "pub data R : Type 0 where\n  any : R\n  one : R\n\nabbrev pub In : R → Type 0\nIn any = R\nIn one = R → R\n\npub mk : (r : R) → (R → In r) → R\nmk r h = r\n";
const LEAVES_A_BLANK: &str =
    "from t.M use R, In, mk\n\npub k : (a : R) → (R → In a) → R\nk a h = mk _ h\n";

/// Likewise, but the first run meets its share of steps under `ff`'s deep cases, and its words show `any`.
const DEEP_CASES: &str = "pub data U : Type 0 where\n  uz : U\n  us : U → U\npub data Bool : Type 0 where\n  true false : Bool\npub data List : Type 0 where\n  nil : List\n  cons : U → List → List\npub data R : Type 0 where\n  any : R\n  one : R\npub data W : Type 0 where\n  w : R → W\npub data Tag (a : U) : Type 0 where\n  tag : Tag a\npub data Two (a : W) (b : Bool) : Type 0 where\n  two : Two a b\nabbrev pub d : W\nd = w any\nabbrev pub length : List → U\nlength nil = uz\nlength (cons x xs) = us (length xs)\nabbrev pub not : Bool → Bool\nnot true = false\nnot false = true\nabbrev pub even : U → Bool\neven uz = true\neven (us n) = not (even n)\nabbrev pub dbl : U → U\ndbl uz = uz\ndbl (us n) = us (us (dbl n))\nabbrev pub big : U\nbig = dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (dbl (us uz)))))))))))))))))\npub same : (l : List) → Tag (length l) → U\nsame l t = uz\nabbrev pub ff : List → Bool\nff nil = true\nff (cons x nil) = even big\nff (cons x (cons y l)) = false\npub tagf : {r : R} → (l : List) → Two (w r) (ff l) → U\ntagf l k = uz\n";
const MEETS_A_SHARE: &str = "from t.M use U, List, Tag, Two, d, length, same, ff, tagf\n\npub k : (xs : List) → Tag (length xs) → Two d (ff xs) → U\nk xs tl tf =\n  let l0 : List = _ in\n  let u : U = same _ tl in\n  let uf : U = tagf l0 tf in\n  let e : Id List l0 xs = refl in\n  u\n";

/// `F` passes on a module that is given a term. The note on `k` prints variables alone, one of them spelled like the qualifier.
const APPLIED: &[(&str, &[&str])] = &[
    ("T", &[TYPES]),
    (
        "M",
        &["mod M (X : Type 0) where\n\npub S : Type 0\nS = X\n"],
    ),
    ("Ty", &[BESIDE]),
    ("F", &["pub use t.M t.T.U as A\npub from t.Ty use A\n"]),
    (
        "H",
        &[
            "use t.F as a\n\nabbrev pub k : (B : Type 0) (g : B → B → B) (z : B) (e : (n : B) → Path B (g n z) n) (P : B → B → Type 0) {a b : B}\n",
            "    → P a (g b z) → P (g a z) (g b z)\nk B g z e P x = rw e x\n",
        ],
    ),
];

const CASES: &[Case] = &[
    Case {
        name: "a name that a line with terms brings becomes an instance",
        files: &[
            (
                "T",
                &[TYPES, "\npub record C : Type 0 where\n  pub it : U\n"],
            ),
            (
                "M",
                &[
                    "from t.T use C, u\nmod M (A : Type 0) where\n\ninstance pub a : C\na = record { it = u }\n\npub b : C\nb = a\n",
                ],
            ),
            (
                "H",
                &[
                    "from t.T use C, U\nfrom t.M U use a, b\n\npub k : ⦃c : C⦄ → U\nk ⦃c⦄ = c.it\n\npub n : U\nn = k\n",
                ],
            ),
        ],
        edit: ("M", &["pub b : C"], &["instance pub b : C"]),
        two_libraries: false,
    },
    Case {
        name: "the line of a set's member leaves its block",
        files: &[
            ("M", &[OVER_A_TYPE]),
            ("T", &[TYPES]),
            (
                "Mid",
                &[
                    "use t.M\n\nmod _ (B : Type 0) where\n  from M t.T.V use s\n  pub ruleset r = s\n\n  i : B → B\n  i x = x\n",
                ],
            ),
            (
                "Far",
                &["pub k : t.T.U → t.M.S t.T.U\nk x = search t.Mid.r\n"],
            ),
        ],
        edit: (
            "Mid",
            &["mod _ (B : Type 0) where\n  from M t.T.V use s\n"],
            &["mod _ where\n\nfrom M t.T.V use s\n\nmod _ (B : Type 0) where\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "an argument of a line comes to be refused",
        files: &[
            ("M", &[OVER_A_TYPE]),
            ("T", &[TYPES, "\nabbrev pub X : Type 0\nX = U\n"]),
            ("Mid", &["pub from t.M t.T.X use s\n"]),
            ("Far", &["pub k : t.T.U → t.M.S t.T.U\nk = t.Mid.s\n"]),
        ],
        edit: ("T", &["X = U"], &["X = u"]),
        two_libraries: false,
    },
    Case {
        name: "a name is passed on at another term",
        files: &[
            ("M", &[OVER_A_TYPE]),
            ("T", &[TYPES]),
            (
                "Mid",
                &["mod Mid (B : Type 0) where\npub from t.M (B → B) use s\n"],
            ),
            ("Far", &["from t.Mid t.T.U use s\n", AT_U]),
        ],
        edit: ("Mid", &["(B → B)"], &["(B → t.T.V)"]),
        two_libraries: false,
    },
    Case {
        name: "a module that is given a term gains a parameter",
        files: &[
            ("M", &[OVER_A_TYPE]),
            ("T", &[TYPES]),
            ("H", &["from t.M (t.T.U → t.T.U) use s\n", AT_U]),
        ],
        edit: ("M", &["(A : Type 0)"], &["(A B : Type 0)"]),
        two_libraries: false,
    },
    Case {
        name: "a line among declarations gives another term",
        files: &[
            ("M", &[OVER_A_TYPE]),
            ("T", &[TYPES]),
            (
                "H",
                &[
                    "infix 1 ◌!\n◌! : Type 0 → Type 0\nA ! = A\n\nfrom t.M (t.T.U → t.T.U) use s\n",
                    AT_U,
                ],
            ),
        ],
        edit: ("H", &["t.M (t.T.U → t.T.U)"], &["t.M (t.T.V → t.T.U)"]),
        two_libraries: false,
    },
    Case {
        name: "a module that is applied gains a level",
        files: &[("M", &[LEVELED]), ("H", &["use t.M {0} as O\n"])],
        edit: ("M", &["mod M {ℓ} where"], &["mod M {ℓ κ} where"]),
        two_libraries: false,
    },
    Case {
        name: "the same behind a module that passes its names on",
        files: &[
            ("M", &[LEVELED]),
            ("Mid", &["mod Mid {a} where\npub from t.M {a} use v\n"]),
            ("Far", &["from t.Mid {1} use v\n", AT_ONE]),
        ],
        edit: ("M", &["mod M {ℓ} where"], &["mod M {ℓ κ} where"]),
        two_libraries: false,
    },
    Case {
        name: "a name is passed on at another level",
        files: &[
            ("M", &[LEVELED]),
            ("Mid", &["mod Mid {a} where\npub from t.M {a} use v\n"]),
            ("Far", &["from t.Mid {1} use v\n", AT_ONE]),
        ],
        edit: ("Mid", &["t.M {a}"], &["t.M {a + 1}"]),
        two_libraries: false,
    },
    Case {
        name: "a module is passed on at another level",
        files: &[
            ("M", &[LEVELED]),
            ("Mid", &["mod Mid {a} where\npub use t.M {a} as O\n"]),
            ("Far", &["from t.Mid {1} use O.v\n", AT_ONE]),
        ],
        edit: ("Mid", &["t.M {a}"], &["t.M {a + 1}"]),
        two_libraries: false,
    },
    Case {
        name: "a set's member comes at another level",
        files: &[
            ("M", &[LEVELED]),
            ("Mid", &["from t.M {1} use v\n\npub ruleset s = v\n"]),
            (
                "Far",
                &["from t.Mid use s\n\npub k : t.M.T {1}\nk = search s\n"],
            ),
        ],
        edit: ("Mid", &["{1}"], &["{2}"]),
        two_libraries: false,
    },
    Case {
        name: "a file takes a module at another level",
        files: &[("M", &[LEVELED]), ("H", &["from t.M {1} use v\n", AT_ONE])],
        edit: ("H", &["t.M {1}"], &["t.M {2}"]),
        two_libraries: false,
    },
    Case {
        name: "control no edit that matters",
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        edit: ("M", &["  pub g : ℕ\n"], &["  pub g : ℕ\n\n-- a comment\n"]),
        two_libraries: false,
    },
    Case {
        name: "a field named by the header alone is removed",
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "the same brought as another name",
        files: &[
            ("M", &[REC]),
            ("H", &["from t.M use ℕ, zero, R.f as h\n", N]),
        ],
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "the field loses pub",
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        edit: ("M", &["  pub f : ℕ\n"], &["  f : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "pub use of a member and a reader of that",
        files: &[
            ("M", &[REC]),
            ("Mid", &["pub from t.M use ℕ, zero, R.f\n", N]),
            (
                "Far",
                &["from t.Mid use ℕ, zero, f\n\nabbrev pub k : ℕ\nk = zero\n"],
            ),
        ],
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "the record itself is removed",
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        edit: (
            "M",
            &["pub record R : Type 0 where\n  pub f : ℕ\n  pub g : ℕ\n"],
            &[],
        ),
        two_libraries: false,
    },
    Case {
        name: "a name named by the header alone is removed",
        files: &[
            ("M", &[NAT, "abbrev pub a : ℕ\na = zero\n"]),
            ("H", &["from t.M use ℕ, zero, a\n", N]),
        ],
        edit: ("M", &["abbrev pub a : ℕ\na = zero\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "it loses pub",
        files: &[
            ("M", &[NAT, "abbrev pub a : ℕ\na = zero\n"]),
            ("H", &["from t.M use ℕ, zero, a\n", N]),
        ],
        edit: ("M", &["abbrev pub a"], &["abbrev a"]),
        two_libraries: false,
    },
    Case {
        name: "a module row named by the header alone loses pub",
        files: &[
            ("M", &[NAT]),
            ("Mid", &["pub use t.M as MM\npub from t.M use ℕ, zero\n", N]),
            (
                "H",
                &["from t.Mid use ℕ, zero\nuse t.Mid.MM\n\nabbrev pub k : ℕ\nk = zero\n"],
            ),
        ],
        edit: ("Mid", &["pub use t.M as MM"], &["use t.M as MM"]),
        two_libraries: false,
    },
    Case {
        name: "an operator brought and never used changes its fixity",
        files: &[
            (
                "M",
                &[NAT, "infixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nn + m = n\n"],
            ),
            ("H", &["from t.M use ℕ, zero, ◌+◌\n", N]),
        ],
        edit: ("M", &["infixl 6 ◌+◌"], &["infixr 7 ◌+◌"]),
        two_libraries: false,
    },
    Case {
        name: "two operators brought and one gains a part of the other",
        files: &[
            (
                "M",
                &[
                    NAT,
                    "infixl 6 ◌+◌\nabbrev pub ◌+◌ : ℕ → ℕ → ℕ\nn + m = n\n\ninfixl 6 ◌*◌\nabbrev pub ◌*◌ : ℕ → ℕ → ℕ\nn * m = n\n",
                ],
            ),
            (
                "H",
                &["from t.M use ℕ, zero, ◌+◌, ◌*◌\n\nabbrev pub k : ℕ\nk = zero + zero * zero\n"],
            ),
        ],
        edit: ("M", &["infixl 6 ◌*◌"], &["infixl 5 ◌*◌"]),
        two_libraries: false,
    },
    Case {
        name: "a constructor named by the header alone is removed",
        files: &[
            (
                "M",
                &[NAT, "pub data C : Type 0 where\n  red : C\n  blue : C\n"],
            ),
            ("H", &["from t.M use ℕ, zero, red\n", N]),
        ],
        edit: ("M", &["  red : C\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "a name brought twice comes to clash",
        files: &[
            ("M", &[NAT, "abbrev pub a : ℕ\na = zero\n"]),
            (
                "K",
                &["from t.M use ℕ, zero\n\nabbrev pub b : ℕ\nb = zero\n"],
            ),
            ("H", &["from t.M use ℕ, zero, a\nfrom t.K use b as c\n", N]),
        ],
        edit: (
            "K",
            &["abbrev pub b : ℕ\nb = zero\n"],
            &["abbrev pub b : ℕ\nb = zero\n\nabbrev pub a : ℕ\na = zero\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "unfoldable passed on and the mark goes",
        files: &[
            ("M", &[NAT, "unfoldable pub a : ℕ\na = zero\n"]),
            (
                "H",
                &["unfoldable from t.M use a\nfrom t.M use ℕ, zero\n", N],
            ),
        ],
        edit: ("M", &["unfoldable pub a"], &["pub a"]),
        two_libraries: false,
    },
    Case {
        name: "the fixity of a field brought by the header alone",
        files: &[
            ("M", &[RECOP]),
            ("H", &["from t.M use ℕ, zero, R.◌⊕◌\n", N]),
        ],
        edit: ("M", &["  infixl 6 ◌⊕◌\n"], &["  infixr 7 ◌⊕◌\n"]),
        two_libraries: false,
    },
    Case {
        name: "a pub rulesets member of another module loses pub",
        files: &[
            (
                "M",
                &[
                    NAT,
                    "abbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub lem : Path ℕ zero zero\nlem = λ i. zero\n",
                ],
            ),
            ("Mid", &["pub from t.M use ℕ, zero, lem\n", N]),
            (
                "H",
                &["from t.Mid use ℕ, zero, lem\n\npub ruleset S = lem\n"],
            ),
        ],
        edit: (
            "Mid",
            &["pub from t.M use ℕ, zero, lem"],
            &["pub from t.M use ℕ, zero\nfrom t.M use lem"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the infix line of a brought operator goes and a reader writes it infix",
        files: &[
            ("M", &[OPS]),
            (
                "H",
                &["from t.M use ℕ, zero, ◌+◌\n\nabbrev pub k : ℕ\nk = zero + zero\n"],
            ),
        ],
        edit: ("M", &["infixl 6 ◌+◌\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "the same and the reader brings it and never writes it",
        files: &[("M", &[OPS]), ("H", &["from t.M use ℕ, zero, ◌+◌\n", N])],
        edit: ("M", &["infixl 6 ◌+◌\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "the same through a pub use",
        files: &[
            ("M", &[OPS]),
            ("Mid", &["pub from t.M use ℕ, zero, ◌+◌\n", N]),
            (
                "H",
                &["from t.Mid use ℕ, zero, ◌+◌\n\nabbrev pub k : ℕ\nk = zero + zero\n"],
            ),
        ],
        edit: ("M", &["infixl 6 ◌+◌\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "an open at the top of a file and a field goes",
        files: &[
            (
                "M",
                &[
                    REC,
                    "\nabbrev pub r : R\nr = record { f = zero; g = zero }\n",
                ],
            ),
            ("H", &["from t.M use ℕ, zero, R, r\n\nopen r use f\n", N]),
        ],
        edit: (
            "M",
            &["  pub f : ℕ\n  pub g : ℕ\n\nabbrev pub r : R\nr = record { f = zero; g = zero }\n"],
            &["  pub g : ℕ\n\nabbrev pub r : R\nr = record { g = zero }\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the same and two fields change names",
        files: &[
            (
                "M",
                &[
                    REC,
                    "\nabbrev pub r : R\nr = record { f = zero; g = suc zero }\n",
                ],
            ),
            ("H", &["from t.M use ℕ, zero, R, r\n\nopen r use f\n", N]),
        ],
        edit: (
            "M",
            &["  pub f : ℕ\n  pub g : ℕ\n"],
            &["  pub g : ℕ\n  pub f : ℕ\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "a field named by the header alone changes its type",
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        edit: ("M", &["  pub f : ℕ\n"], &["  pub f : ℕ → ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "a fields fixity changes and its reader writes it infix",
        files: &[
            ("M", &[ROP]),
            ("H", &["from t.M use ℕ, zero, ◌+◌, R, R.◌⊕◌\n", USES]),
        ],
        edit: ("M", &["  infixl 7 ◌⊕◌\n"], &["  infix 6 ◌⊕◌\n"]),
        two_libraries: false,
    },
    Case {
        name: "the same through a pub use of the member",
        files: &[
            ("M", &[ROP]),
            ("Mid", &["pub from t.M use ℕ, zero, ◌+◌, R, R.◌⊕◌\n", N]),
            ("H", &["from t.Mid use ℕ, zero, ◌+◌, R, ◌⊕◌\n", USES]),
        ],
        edit: ("M", &["  infixl 7 ◌⊕◌\n"], &["  infix 6 ◌⊕◌\n"]),
        two_libraries: false,
    },
    Case {
        name: "the record gains a field and the header names another",
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        edit: ("M", &["  pub g : ℕ\n"], &["  pub g : ℕ\n  pub h : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "the record becomes a data type of that name",
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        edit: (
            "M",
            &["pub record R : Type 0 where\n  pub f : ℕ\n  pub g : ℕ\n"],
            &["pub data R : Type 0 where\n  f : R\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the record gains a parameter",
        files: &[("M", &[REC]), ("H", &["from t.M use ℕ, zero, R.f\n", N])],
        edit: (
            "M",
            &["pub record R : Type 0 where"],
            &["pub record R (A : Type 0) : Type 0 where"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the record is passed on so the member is of a module not imported",
        files: &[
            ("M", &[REC]),
            ("Mid", &["pub from t.M use ℕ, zero, R\n", N]),
            (
                "H",
                &["from t.Mid use ℕ, zero, R.f\n\nabbrev pub k : ℕ\nk = zero\n"],
            ),
        ],
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "the same through a row that denotes a module",
        files: &[
            ("M", &[REC]),
            ("Mid", &["pub use t.M as MM\nfrom t.M use ℕ, zero\n", N]),
            ("H", &["from t.Mid use MM.ℕ, MM.zero, MM.R.f\n", N]),
        ],
        edit: ("M", &["  pub f : ℕ\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "a private use of a field and a module below writes it infix",
        files: &[
            ("M", &[ROP]),
            ("H", &["mod Sub\nfrom t.M use ℕ, zero, ◌+◌, R, R.◌⊕◌\n", N]),
            ("H/Sub", &["from t.H use ℕ, zero, ◌+◌, R, ◌⊕◌\n", USES]),
        ],
        edit: ("M", &["  infixl 7 ◌⊕◌\n"], &["  infix 6 ◌⊕◌\n"]),
        two_libraries: false,
    },
    Case {
        name: "a statement that the text no longer makes true",
        files: &[
            ("M", &[ROP2]),
            (
                "Mid",
                &["pub from t.M use ℕ, zero, suc, ◌+◌, R, R.◌⊕◌\n", N],
            ),
            ("H", &["from t.Mid use ℕ, zero, suc, ◌+◌, R, ◌⊕◌\n", THM]),
        ],
        edit: ("M", &["  infixl 7 ◌⊕◌\n"], &["  infixl 5 ◌⊕◌\n"]),
        two_libraries: false,
    },
    Case {
        name: "a witness for ModuleNamed: a qualifier spelled like a library that comes to be reached pub",
        files: &[
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/K", &[YS]),
            ("M", &[TAGS]),
            ("Mid", &[US]),
            ("H", &[HD]),
        ],
        edit: (
            "Mid",
            &["pub data U"],
            &["pub from dep.K use y0\n\npub data U"],
        ),
        two_libraries: true,
    },
    Case {
        name: "the same not pub",
        files: &[
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/K", &[YS]),
            ("M", &[TAGS]),
            ("Mid", &[US]),
            ("H", &[HD]),
        ],
        edit: ("Mid", &["pub data U"], &["from dep.K use y0\n\npub data U"]),
        two_libraries: true,
    },
    Case {
        name: "turned round the library is no longer reached pub",
        files: &[
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/K", &[YS]),
            ("M", &[TAGS]),
            ("Mid", &["pub from dep.K use y0\n\n", US]),
            ("H", &[HD]),
        ],
        edit: ("Mid", &["pub from dep.K use y0\n\n"], &[]),
        two_libraries: true,
    },
    Case {
        name: "turned round not pub",
        files: &[
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/K", &[YS]),
            ("M", &[TAGS]),
            ("Mid", &["from dep.K use y0\n\n", US]),
            ("H", &[HD]),
        ],
        edit: ("Mid", &["from dep.K use y0\n\n"], &[]),
        two_libraries: true,
    },
    Case {
        name: "the librarys one module loses its last item",
        files: &[
            ("@dep/Lib", &["pub mod K\n"]),
            ("@dep/K", &[YS]),
            ("M", &[TAGS]),
            (
                "H",
                &[
                    "use t.M as dep\nuse package.dep.K\n\nabbrev pub k : dep.Tag\nk = search (dep.t0)\n",
                ],
            ),
        ],
        edit: ("@dep/K", &[YS], &["-- nothing left\n"]),
        two_libraries: true,
    },
    Case {
        name: "two qualifiers and the first loses the row",
        files: &[
            ("M", &[TAGS]),
            ("A", &[AB]),
            ("B", &[AB]),
            (
                "H",
                &[
                    "from t.M use Tag\nuse t.A as P\nuse t.B as Q\n\nabbrev pub k : Tag\nk = search (Q.t0)\n",
                ],
            ),
        ],
        edit: (
            "A",
            &["pub from t.M use Tag, t0"],
            &["pub from t.M use Tag"],
        ),
        two_libraries: false,
    },
    Case {
        name: "a module row of the fields name comes",
        files: &[
            ("M", &[REC]),
            ("X", &[NAT]),
            ("H", &["from t.M use ℕ, zero, R.f\n", N]),
        ],
        edit: (
            "M",
            &["pub data ℕ : Type 0 where"],
            &["pub use t.X as f\n\npub data ℕ : Type 0 where"],
        ),
        two_libraries: false,
    },
    Case {
        name: "an empty view and a binder of the qualifiers name",
        files: &[
            ("M", &["data U : Type 0 where\n  u : U\n"]),
            ("K", &["pub data W : Type 0 where\n  w : W\n"]),
            (
                "H",
                &["use t.M as Q\nfrom t.K use W\n\nabbrev pub k : (Q : W) → W\nk Q = Q\n"],
            ),
        ],
        edit: ("M", &["data U"], &["pub data U"]),
        two_libraries: false,
    },
    // (What is learned by GOING THROUGH a table. The reader stands below `K.M` and `K`. It names `lem` by `K.M`'s private row, and the set may be
    // `pub` because `K`'s table lists `lem` as `pub`: a row that the reader never asked for by name.)
    Case {
        name: "a pub rulesets member is pub by another table than the one that names it",
        files: &[
            (
                "K",
                &[
                    "pub mod M\n\n",
                    NAT,
                    "abbrev pub Path : (A : Type 0) → A → A → Type 0\nPath A a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\npub lem : Path ℕ zero zero\nlem = λ i. zero\n",
                ],
            ),
            ("K/M", &["pub mod Sub\nfrom t.K use ℕ, zero, lem\n", N]),
            (
                "K/M/Sub",
                &["from t.K.M use lem\nfrom t.K use ℕ\n\npub ruleset S = lem\n"],
            ),
        ],
        edit: ("K", &["pub lem :"], &["lem :"]),
        two_libraries: false,
    },
    // (A header looks at a constructor's OWN type: two `use` items may share a spelling only if they are constructors of different types. A
    // constructor's stable name has the first type of its declaration alone.)
    Case {
        name: "a constructor moves to the other type of its mutual block and two use items share a spelling",
        files: &[
            ("M", &[MUT]),
            (
                "H",
                &["from t.M use t0 as c, f0 as c\n\npub data U : Type 0 where\n  u : U\n"],
            ),
        ],
        edit: (
            "M",
            &[MUT],
            &[
                "mutual\n  pub data T : Type 0 where\n    t0 : T\n    f0 : T\n  pub data F : Type 0 where\n    f1 : F\n",
            ],
        ),
        two_libraries: false,
    },
    Case {
        name: "the same passed on and the two change types",
        files: &[
            ("M", &[MUT]),
            (
                "H",
                &["pub from t.M use t0 as c, f0 as c\n\npub data U : Type 0 where\n  u : U\n"],
            ),
            ("G", &["from t.H use U\n\nabbrev pub g : Type 0\ng = U\n"]),
        ],
        edit: (
            "M",
            &[MUT],
            &[
                "mutual\n  pub data T : Type 0 where\n    f0 : T\n  pub data F : Type 0 where\n    t0 : F\n    f1 : F\n",
            ],
        ),
        two_libraries: false,
    },
    // (the controls of the two before: a declaration uses the shared name)
    Case {
        name: "the same and a declaration uses the shared name",
        files: &[
            ("M", &[MUT]),
            (
                "H",
                &["from t.M use T, F, t0 as c, f0 as c\n\nabbrev pub k : F\nk = c\n"],
            ),
        ],
        edit: (
            "M",
            &[MUT],
            &[
                "mutual\n  pub data T : Type 0 where\n    t0 : T\n    f0 : T\n  pub data F : Type 0 where\n    f1 : F\n",
            ],
        ),
        two_libraries: false,
    },
    Case {
        name: "the same and a declaration uses it at the type that stays",
        files: &[
            ("M", &[MUT]),
            (
                "H",
