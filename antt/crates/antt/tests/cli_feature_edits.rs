// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! Features of the language, held over the cache: tactics and sets
//! of lemmas, `unfolding` lines and the marks `unfoldable` and `abbrev`, `pub`, `use` and `mod`, `do`, quoted texts, a constructor behind
//! the name of its data type, `rw`'s rules for a side condition, the names that antt makes up. The incremental oracle makes every edit of
//! its kinds in one fixture library, and `cli_header_alone.rs` has what a header alone looks at; these cases were made up one by one. In
//! most of them a module is edited so that a check from scratch says something else of a READER: another module, whose text stays.
//!
//! A NOTE is what antt prints on an accepted declaration and keeps in the module's checked file. A HINT is a binder's name in a type, by
//! which antt shows a variable that a clause binds as `_`: a MADE-UP name. A module SHOWS what it has `pub`. A set is a `ruleset`.
//!
//! How a case is run, and what must be the same: `common/edited.rs`. `ANTT_FEATURE_CASES=words` runs only the cases whose names hold those
//! words (`ANTT_ONE_FILE_CASES` for the second test). A case named "the same …" or "turned round …" goes by a case shortly before it.

mod common;

use common::edited::{Case, Under, all_tell_the_same};

/// The natural numbers.
const NAT: &str = "pub data ℕ : Type 0 where\n  zero : ℕ\n  suc : ℕ → ℕ\n\n";

/// Paths as `std.Path` has them, and the constant path.
const PATH: &str = "infix 4 ◌≡◌\nabbrev pub ◌≡◌ {ℓ} : {A : Type ℓ} → A → A → Type ℓ\n◌≡◌ {A = A} a b = (i : 𝕀) → A [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub rfl {ℓ} : {A : Type ℓ} {a : A} → a ≡ a\nrfl {a = a} = λ _. a\n\n";

/// Three functions, each marked `unfoldable`, so that they unfold only where a line says so, and four lemmas about them: `f-id`, `g-id` and
/// `h-id` (each function is the identity) and `f-g`.
const FNS: &str = "unfoldable pub f : ℕ → ℕ\nf n = n\n\nunfoldable pub g : ℕ → ℕ\ng n = n\n\nunfoldable pub h : ℕ → ℕ\nh n = n\n\npub f-id : (n : ℕ) → f n ≡ n\nunfolding f\nf-id n = rfl\n\npub g-id : (n : ℕ) → g n ≡ n\nunfolding g\ng-id n = rfl\n\npub h-id : (n : ℕ) → h n ≡ n\nunfolding h\nh-id n = rfl\n\npub f-g : (n : ℕ) → f n ≡ g n\nunfolding f g\nf-g n = rfl\n\n";

/// What a reader brings of a module that holds [`NAT`], [`PATH`] and [`FNS`].
const USEB: &str = "from t.B use ℕ, zero, suc, ◌≡◌, rfl, f, g, h, f-id, g-id, h-id, f-g\n";

/// A statement that `f-id` proves, and the start of its clause: each case writes the proof.
const THM: &str = "\npub thm : (n : ℕ) → suc (f n) ≡ suc n\nthm n = ";

/// A proof that holds where `L` opens `f`, and a definition that does so.
const BY_L: &str = "\nby-l : (n : ℕ) → f n ≡ n\nunfolding L\nby-l n = rfl\n\n";
const OLD_L: &str = "unfoldable pub L : ℕ\nunfolding f\nL = zero\n";

/// A predicate, a function that proves it of a successor, and an equation that has it as a side condition.
const POS: &str = "pub data Pos : ℕ → Type 0 where\n  pos : (n : ℕ) → Pos (suc n)\n\npub pos-suc : (n : ℕ) → Pos (suc n)\npos-suc n = pos n\n\npub k-id : (n : ℕ) → Pos n → h n ≡ n\nunfolding h\nk-id n _ = rfl\n\n";

/// A box, and a bind for it.
const MON: &str = "pub data Box (A : Type 0) : Type 0 where\n  box : A → Box A\n\ninfixl 1 ◌>>=◌\nabbrev pub ◌>>=◌ : {A C : Type 0} → Box A → (A → Box C) → Box C\n◌>>=◌ (box a) k = k a\n\n";

/// `cli_header_alone.rs`'s `LAWS`: a data type of three constructors, a name for it, and a law whose statement holds the constructor `z`.
const LAWS: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n  o : N\n\nabbrev pub T : Type 0\nT = N\n\nabbrev pub naught : T\nnaught = z\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\na ≡ b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub Law : (T → T → T) → Type 0\nLaw g = (n : T) → g n z ≡ n\n";

/// The first declaration of [`LAWS`], and the rest of it: for a case that keeps the two in two modules.
const LAWS_N: &str = "pub data N : Type 0 where\n  z : N\n  s : N → N\n  o : N\n";
const LAWS_OVER_N: &str = "abbrev pub T : Type 0\nT = N\n\nabbrev pub naught : T\nnaught = z\n\ninfix 4 ◌≡◌\nabbrev pub ◌≡◌ : T → T → Type 0\na ≡ b = (i : 𝕀) → T [ i = 0 ↦ a | i = 1 ↦ b ]\n\nabbrev pub Law : (T → T → T) → Type 0\nLaw g = (n : T) → g n z ≡ n\n";

/// An item `a`, to stand after [`LAWS`].
const LAWS_A: &str = "\nabbrev pub a : T\na = naught\n";

/// A second data type with a constructor `z`.
const Z2: &str = "\npub data U : Type 0 where\n  z : U\n";

/// What the noted module's header brings of [`LAWS`]: neither `N` nor `z`.
const USED: &str = "T, naught, ◌≡◌, Law";

/// `h` is admitted with a note, "`rw` took the first instance … `g a t.M.z`", which is kept in the module's checked file.
const NOTED: &str = "\nabbrev pub h : (g : T → T → T) (e : Law g) (P : T → T → Type 0) (a b : T)\n    → P a (g b naught) → P (g a naught) (g b naught)\nh g e P a b x = rw e x\n";

/// One function marked like those of [`FNS`].
const FDEF: &str = "unfoldable pub f : ℕ → ℕ\nf n = n\n";

/// What a reader brings of [`NAT`] and [`PATH`].
const USEU: &str = "from t.B use ℕ, zero, suc, ◌≡◌, rfl\n";

/// `g`, which unfolds `f` by its own line.
const G_OVER_F: &str = "from t.B use f\n\nunfoldable pub g : ℕ → ℕ\nunfolding f\ng n = f n\n";

/// `gg`, which unfolds `g` by its own line.
const GG_OVER_G: &str = "from t.M1 use g\n\nunfoldable pub gg : ℕ → ℕ\nunfolding g\ngg n = g n\n";

/// It holds while to unfold `gg` is to unfold `g` and `f`.
const GG_THM: &str =
    "from t.M2 use gg\n\npub thm : (n : ℕ) → gg n ≡ n\nunfolding gg\nthm n = rfl\n";

/// A definition in a block with a parameter.
const BLK: &str = "mod _ (k : ℕ) where\n  abbrev pub addk : ℕ → ℕ\n  addk n = k\n";

/// A record of two fields.
const REC: &str = "pub record R : Type 0 where\n  pub a : ℕ\n  pub b : ℕ\n";

/// An abbreviation for the successor.
const P_SUC: &str = "abbrev pub p : ℕ → ℕ\np n = suc n\n\n";

/// The same name for the identity.
const P_ID: &str = "abbrev pub p : ℕ → ℕ\np n = n\n\n";

/// A predicate and two lemmas: `l1` proves it of `p n`, `l2` of `n`.
const OKS: &str = "pub data Ok : ℕ → Type 0 where\n  ok : (n : ℕ) → Ok n\n\npub l1 : (n : ℕ) → Ok (p n)\nl1 n = ok (p n)\n\npub l2 : (n : ℕ) → Ok n\nl2 n = ok n\n";

/// `search` takes the first lemma listed that fits.
const SEARCHED: &str = "\npub thm : (n : ℕ) → Ok n\nthm n = search (l1, l2)\n";

/// A family one of whose constructors lands at the index `p n`.
const VC: &str = "pub data Vc : ℕ → Type 0 where\n  v0 : Vc zero\n  v1 : (n : ℕ) → Vc (p n)\n";

/// An equation with a side condition about `p`.
const SIDE: &str = "unfoldable pub h : ℕ → ℕ\nh n = n\n\npub c-id : (n m : ℕ) → p m ≡ suc zero → h n ≡ n\nunfolding h\nc-id n m _ = rfl\n";

/// Two data types that share a constructor, and a name for one of them.
const SHARED: &str = "pub data N : Type 0 where\n  z : N\n\npub data U : Type 0 where\n  z : U\n\nabbrev pub T : Type 0\nT = N\n";

/// An equation about `f (suc n)`, and a family of two indices.
const RW: &str = "unfoldable pub f : ℕ → ℕ\nf n = n\n\npub f-id : (n : ℕ) → f (suc n) ≡ suc n\nunfolding f\nf-id n = rfl\n\npub data Two : ℕ → ℕ → Type 0 where\n  two : (a b : ℕ) → Two a b\n";

/// A type whose binders `a` and `b` a clause of that type need not name.
const SG: &str = "abbrev pub Sg : (T → T → T) → Type 1\nSg g = (e : Law g) (P : T → T → Type 0) (a b : T) → P a (g b naught) → P (g a naught) (g b naught)\n";

/// `h` binds those two as `_`, so its note, "`rw` took the first instance … `g a t.M.z`", shows a made-up name.
const HINTED: &str = "\nabbrev pub h : (g : T → T → T) → Sg g\nh g e P _ _ x = rw e x\n";

/// A module that shows nothing.
const EM: &str = "x : Type 1\nx = Type 0\n";

/// A hole under a variable that the clause binds as `_` and whose hint is `Q`.
const HOLE: &str = "\npub k : (Q : T) → T\nk _ = ?\n";

const CASES: &[Case] = &[
    // Tactics and sets of lemmas; rw's rules for a side condition; unfolding; a constructor behind the name of its data
    // type; do, numerals, coverage.
    Case {
        name: "control: simp by a set of another module, and a comment comes",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (f-id, g-id)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
        ],
        edit: ("M", &["pub ruleset S"], &["-- a comment\npub ruleset S"]),
        two_libraries: false,
    },
    Case {
        name: "a name leaves a bundle of a bundle that another module unfolds",
        files: &[
            ("B", &[NAT, PATH, FNS, "pub unfolding K = (f, g)\n"]),
            ("M", &["from t.B use K\n\npub unfolding L = K\n"]),
            ("D", &[USEB, "from t.M use L\n", BY_L]),
        ],
        edit: ("B", &["K = (f, g)"], &["K = g"]),
        two_libraries: false,
    },
    Case {
        name: "a definition with a line becomes a bundle",
        files: &[
            ("B", &[NAT, PATH, FNS, OLD_L]),
            ("D", &[USEB, "from t.B use L\n", BY_L, "x : ℕ\nx = L\n"]),
        ],
        edit: ("B", &[OLD_L], &["pub unfolding L = f\n"]),
        two_libraries: false,
    },
    Case {
        name: "a lemma leaves a set by which another module's simp closes its goal",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (f-id, g-id)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
        ],
        edit: ("M", &["(f-id, g-id)"], &["(g-id)"]),
        two_libraries: false,
    },
    Case {
        name: "the same by rw",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (f-id)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "rw S rfl\n"]),
        ],
        edit: ("M", &["(f-id)"], &["(g-id)"]),
        two_libraries: false,
    },
    Case {
        name: "a set of a set of a module that the reader does not import loses a lemma",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M2", &[USEB, "\npub ruleset T = (f-id, g-id)\n"]),
            ("M", &["from t.M2 use T\n\npub ruleset S = (T)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
        ],
        edit: ("M2", &["(f-id, g-id)"], &["(g-id)"]),
        two_libraries: false,
    },
    Case {
        name: "two lemmas of a set change places and the first that fits is another",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (f-id, f-g)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
        ],
        edit: ("M", &["(f-id, f-g)"], &["(f-g, f-id)"]),
        two_libraries: false,
    },
    Case {
        name: "the same and both orders close the goal",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (f-id, f-g, g-id)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
        ],
        edit: ("M", &["(f-id, f-g, g-id)"], &["(f-g, f-id, g-id)"]),
        two_libraries: false,
    },
    Case {
        name: "a lemma of a set is turned round",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (f-g, g-id)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
        ],
        edit: ("M", &["(f-g, g-id)"], &["(← f-g, g-id)"]),
        two_libraries: false,
    },
    Case {
        name: "a lemma that a set holds and that fitted nowhere comes to fit first",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (h-id, f-id)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
        ],
        edit: (
            "B",
            &["pub h-id : (n : ℕ) → h n ≡ n\nunfolding h\n"],
            &["pub h-id : (n : ℕ) → f n ≡ h n\nunfolding f h\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the same with the lemma written in the call",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("D", &[USEB, THM, "simp (h-id, f-id) rfl\n"]),
        ],
        edit: (
            "B",
            &["pub h-id : (n : ℕ) → h n ≡ n\nunfolding h\n"],
            &["pub h-id : (n : ℕ) → f n ≡ h n\nunfolding f h\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "a lemma comes into a set and fits first",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (f-id)\n"]),
            ("D", &[USEB, "from t.M use S\n", THM, "simp S rfl\n"]),
        ],
        edit: ("M", &["(f-id)"], &["(f-g, f-id)"]),
        two_libraries: false,
    },
    Case {
        name: "search by a set, and the lemma that proved the goal leaves it",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("M", &[USEB, "\npub ruleset S = (f-id, g-id)\n"]),
            (
                "D",
                &[
                    USEB,
                    "from t.M use S\n\npub thm : (n : ℕ) → f n ≡ n\nthm n = search S\n",
                ],
            ),
        ],
        edit: ("M", &["(f-id, g-id)"], &["(g-id)"]),
        two_libraries: false,
    },
    Case {
        name: "search by a set, and a lemma that proves the goal comes before the one that did",
        files: &[
            (
                "B",
                &[
                    NAT,
                    PATH,
                    FNS,
                    "pub f-id' : (n : ℕ) → f n ≡ n\nunfolding f\nf-id' n = rfl\n",
                ],
            ),
            (
                "M",
                &[USEB, "from t.B use f-id'\n\npub ruleset S = (f-id)\n"],
            ),
            (
                "D",
                &[
                    USEB,
                    "from t.M use S\n\npub thm : (n : ℕ) → f n ≡ n\nthm n = search S\n",
                ],
            ),
        ],
        edit: ("M", &["(f-id)"], &["(f-id', f-id)"]),
        two_libraries: false,
    },
    Case {
        name: "an unfolding line names a definition of another module, which loses its mark",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            (
                "D",
                &[
                    USEB,
                    "\npub thm : (n : ℕ) → suc (f n) ≡ suc n\nunfolding f\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("B", &["unfoldable pub f : ℕ → ℕ"], &["pub f : ℕ → ℕ"]),
        two_libraries: false,
    },
    Case {
        name: "cc by a lemma of another module whose statement changes",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            ("D", &[USEB, THM, "cc (f-id n)\n"]),
        ],
        edit: (
            "B",
            &["pub f-id : (n : ℕ) → f n ≡ n\nunfolding f\n"],
            &["pub f-id : (n : ℕ) → g n ≡ n\nunfolding g\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "rw's rule for a side condition comes from another module and proves it no longer",
        files: &[
            ("B", &[NAT, PATH, FNS, POS]),
            (
                "D",
                &[
                    USEB,
                    "from t.B use Pos, pos-suc, k-id\n\npub thm : (n : ℕ) → h (suc n) ≡ suc n\nthm n = rw (k-id, pos-suc) rfl\n",
                ],
            ),
        ],
        edit: (
            "B",
            &["pub pos-suc : (n : ℕ) → Pos (suc n)\npos-suc n = pos n\n"],
            &["pub pos-suc : (n : ℕ) → Pos (suc (suc n))\npos-suc n = pos (suc n)\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the same with the rule in a set",
        files: &[
            ("B", &[NAT, PATH, FNS, POS]),
            (
                "M",
                &[
                    USEB,
                    "from t.B use Pos, pos-suc, k-id\n\npub ruleset S = (k-id, pos-suc)\n",
                ],
            ),
            (
                "D",
                &[
                    USEB,
                    "from t.M use S\n\npub thm : (n : ℕ) → h (suc n) ≡ suc n\nthm n = rw S rfl\n",
                ],
            ),
        ],
        edit: ("M", &["(k-id, pos-suc)"], &["(k-id)"]),
        two_libraries: false,
    },
    Case {
        name: "a definition that is unfolded by a line changes its clause",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            (
                "D",
                &[
                    USEB,
                    "\npub thm : (n : ℕ) → f n ≡ n\nunfolding f\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("B", &["f n = n\n"], &["f n = suc n\n"]),
        two_libraries: false,
    },
    Case {
        name: "to unfold gg is to unfold what its own line names, and that line goes",
        files: &[
            (
                "B",
                &[
                    NAT,
                    PATH,
                    FNS,
                    "unfoldable pub gg : ℕ → ℕ\nunfolding f\ngg n = f n\n",
                ],
            ),
            (
                "D",
                &[
                    USEB,
                    "from t.B use gg\n\npub thm : (n : ℕ) → gg n ≡ n\nunfolding gg\nthm n = rfl\n",
                ],
            ),
        ],
        edit: (
            "B",
            &["unfoldable pub gg : ℕ → ℕ\nunfolding f\n"],
            &["unfoldable pub gg : ℕ → ℕ\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the same turned round: the line comes",
        files: &[
            (
                "B",
                &[NAT, PATH, FNS, "unfoldable pub gg : ℕ → ℕ\ngg n = f n\n"],
            ),
            (
                "D",
                &[
                    USEB,
                    "from t.B use gg\n\npub thm : (n : ℕ) → gg n ≡ f n\nunfolding gg\nthm n = rfl\n",
                ],
            ),
        ],
        edit: (
            "B",
            &["unfoldable pub gg : ℕ → ℕ\n"],
            &["unfoldable pub gg : ℕ → ℕ\nunfolding f\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "an abbreviation with a line of its own: the line gains a name, and the clause a call of it",
        files: &[
            (
                "B",
                &[
                    NAT,
                    PATH,
                    FNS,
                    "unfoldable abbrev pub ab : ℕ → ℕ\nunfolding f\nab n = f n\n",
                ],
            ),
            (
                "D",
                &[
                    USEB,
                    "from t.B use ab\n\npub thm : (n : ℕ) → ab n ≡ n\nunfolding f\nthm n = rfl\n",
                ],
            ),
        ],
        edit: (
            "B",
            &["unfoldable abbrev pub ab : ℕ → ℕ\nunfolding f\nab n = f n\n"],
            &["unfoldable abbrev pub ab : ℕ → ℕ\nunfolding f g\nab n = f (g n)\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "an abbreviation becomes abstract",
        files: &[
            ("B", &[NAT, PATH, FNS, "abbrev pub ab : ℕ → ℕ\nab n = n\n"]),
            (
                "D",
                &[
                    USEB,
                    "from t.B use ab\n\npub thm : (n : ℕ) → ab n ≡ n\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("B", &["abbrev pub ab"], &["pub ab"]),
        two_libraries: false,
    },
    Case {
        name: "unfold in a signature, and the definition's clause changes",
        files: &[
            ("B", &[NAT, PATH, FNS]),
            (
                "D",
                &[
                    USEB,
                    "\npub thm : (n : ℕ) → unfold f in (f n ≡ n)\nunfolding f\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("B", &["f n = n\n"], &["f n = suc n\n"]),
        two_libraries: false,
    },
    Case {
        name: "rw looks at the goal as it computes, and an abbreviation two modules down changes",
        files: &[
            (
                "B",
                &[NAT, PATH, FNS, "abbrev pub ab : ℕ → ℕ\nab n = f n\n"],
            ),
            (
                "M",
                &[
                    USEB,
                    "from t.B use ab\n\nabbrev pub ab2 : ℕ → ℕ\nab2 n = ab n\n",
                ],
            ),
            (
                "D",
                &[
                    "from t.B use ℕ, zero, suc, ◌≡◌, rfl, f-id\nfrom t.M use ab2\n\npub thm : (n : ℕ) → suc (ab2 n) ≡ suc n\nthm n = rw f-id rfl\n",
                ],
            ),
        ],
        edit: ("B", &["ab n = f n\n"], &["ab n = g n\n"]),
        two_libraries: false,
    },
    Case {
        name: "N.z and the constructor gets another name",
        files: &[
            ("M", &[NAT]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = ℕ.zero\n"]),
        ],
        edit: ("M", &["  zero : ℕ\n"], &["  zer0 : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "N.z through a module that passes the type on",
        files: &[
            ("M", &[NAT]),
            ("Mid", &["pub from t.M use ℕ\n"]),
            ("D", &["from t.Mid use ℕ\n\npub k : ℕ\nk = ℕ.zero\n"]),
        ],
        edit: ("M", &["  zero : ℕ\n"], &["  zer0 : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "N.z under another name for the type",
        files: &[
            ("M", &[NAT]),
            (
                "D",
                &["from t.M use ℕ as N\n\npub k : N\nk = N.suc N.zero\n"],
            ),
        ],
        edit: (
            "M",
            &["  zero : ℕ\n  suc : ℕ → ℕ\n"],
            &["  suc : ℕ → ℕ\n  zero : ℕ\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "N.z in a pattern",
        files: &[
            ("M", &[NAT]),
            (
                "D",
                &["from t.M use ℕ\n\npub k : ℕ → ℕ\nk ℕ.zero = ℕ.zero\nk (ℕ.suc n) = n\n"],
            ),
        ],
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "N.z behind a qualifier",
        files: &[
            ("M", &[NAT]),
            ("D", &["use t.M\n\npub k : M.ℕ\nk = M.ℕ.zero\n"]),
        ],
        edit: ("M", &["  zero : ℕ\n"], &["  zer0 : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "N.z and the constructor takes an argument more",
        files: &[
            ("M", &[NAT]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = ℕ.suc ℕ.zero\n"]),
        ],
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ → ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "a constructor comes with the spelling of a derived definition",
        files: &[
            ("M", &[NAT]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = ℕ.zero\n"]),
        ],
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  below : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "the data type becomes a record with a field of the constructor's name",
        files: &[
            (
                "M",
                &[
                    "pub data U : Type 0 where\n  u : U\n\npub data T : Type 0 where\n  mk : U → T\n",
                ],
            ),
            ("D", &["from t.M use T, U, u\n\npub k : U → T\nk = T.mk\n"]),
        ],
        edit: (
            "M",
            &["pub data T : Type 0 where\n  mk : U → T\n"],
            &["pub record T : Type 0 where\n  pub mk : U\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "a constructor moves from one data type to the other",
        files: &[
            (
                "M",
                &[
                    "pub data A : Type 0 where\n  a0 : A\n  z : A\n\npub data C : Type 0 where\n  c0 : C\n",
                ],
            ),
            ("D", &["from t.M use A, C\n\npub k : A\nk = A.z\n"]),
        ],
        edit: (
            "M",
            &["  a0 : A\n  z : A\n\npub data C : Type 0 where\n  c0 : C\n"],
            &["  a0 : A\n\npub data C : Type 0 where\n  c0 : C\n  z : C\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "a do block, and the bind that the header brings takes its arguments the other way round",
        files: &[
            ("M", &[NAT, MON]),
            (
                "D",
                &[
                    "from t.M use ℕ, zero, Box, box, ◌>>=◌\n\npub k : Box ℕ\nk = do\n  x ← box zero\n  box x\n",
                ],
            ),
        ],
        edit: (
            "M",
            &[
                "abbrev pub ◌>>=◌ : {A C : Type 0} → Box A → (A → Box C) → Box C\n◌>>=◌ (box a) k = k a\n",
            ],
            &[
                "abbrev pub ◌>>=◌ : {A C : Type 0} → (A → Box C) → Box A → Box C\n◌>>=◌ k (box a) = k a\n",
            ],
        ),
        two_libraries: false,
    },
    Case {
        name: "a numeral at a data type of another module, which gains a constructor",
        files: &[
            ("M", &[NAT]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = 3\n"]),
        ],
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "a numeral, and the two constructors change places",
        files: &[
            ("M", &[NAT]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ\nk = 3\n"]),
        ],
        edit: (
            "M",
            &["  zero : ℕ\n  suc : ℕ → ℕ\n"],
            &["  suc : ℕ → ℕ\n  zero : ℕ\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "a numeral through a module that passes the type on",
        files: &[
            ("M", &[NAT]),
            ("Mid", &["pub from t.M use ℕ\n"]),
            ("D", &["from t.Mid use ℕ\n\npub k : ℕ\nk = 2\n"]),
        ],
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ → ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "clauses that cover a data type of another module, which gains a constructor",
        files: &[
            ("M", &[NAT]),
            (
                "D",
                &["from t.M use ℕ, zero, suc\n\npub k : ℕ → ℕ\nk zero = zero\nk (suc n) = n\n"],
            ),
        ],
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        two_libraries: false,
    },
    // The warning of a pattern's variable that is spelled like a constructor of its type comes and goes with another module's edit.
    Case {
        name: "a clause's variable at a data type of another module, which gains a constructor of that name",
        files: &[
            ("M", &[NAT]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ → ℕ\nk top = top\n"]),
        ],
        edit: ("M", &["  suc : ℕ → ℕ\n"], &["  suc : ℕ → ℕ\n  top : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "turned round: the constructor of that name gets another",
        files: &[
            ("M", &[NAT, "pub data T : Type 0 where\n  top : T\n"]),
            ("D", &["from t.M use T\n\npub k : T → T\nk top = top\n"]),
        ],
        edit: ("M", &["  top : T\n"], &["  tip : T\n"]),
        two_libraries: false,
    },
    Case {
        name: "a clause's variable at an abbreviation of another module, which comes to stand for a type with such a constructor",
        files: &[
            (
                "M",
                &[
                    NAT,
                    "pub data O : Type 0 where\n  o : O\n\nabbrev pub T : Type 0\nT = O\n",
                ],
            ),
            ("D", &["from t.M use T\n\npub k : T → T\nk zero = zero\n"]),
        ],
        edit: ("M", &["T = O\n"], &["T = ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "an unused variable beside a module's name, which gains a `pattern abbrev` of that spelling",
        files: &[
            ("M", &[NAT, "pattern abbrev pub tip : ℕ\ntip = zero\n"]),
            ("D", &["use t.M\n\npub k : M.ℕ → M.ℕ\nk top = M.zero\n"]),
        ],
        edit: ("M", &["tip : ℕ\ntip ="], &["top : ℕ\ntop ="]),
        two_libraries: false,
    },
    Case {
        name: "the same, where a definition of that spelling comes to be marked",
        files: &[
            ("M", &[NAT, "abbrev pub top : ℕ\ntop = zero\n"]),
            ("D", &["use t.M\n\npub k : M.ℕ → M.ℕ\nk top = M.zero\n"]),
        ],
        edit: ("M", &["abbrev pub top"], &["pattern abbrev pub top"]),
        two_libraries: false,
    },
    Case {
        name: "the same, where the `pattern abbrev` of that spelling gains an argument",
        files: &[
            ("M", &[NAT, "pattern abbrev pub top : ℕ\ntop = zero\n"]),
            ("D", &["use t.M\n\npub k : M.ℕ → M.ℕ\nk top = M.zero\n"]),
        ],
        edit: (
            "M",
            &["top : ℕ\ntop = zero"],
            &["top : ℕ → ℕ\ntop n = suc n"],
        ),
        two_libraries: false,
    },
    // A declared constructor shares its name with those that a line names.
    Case {
        name: "a name that a constructor shares with an imported one comes to be a definition there",
        files: &[
            (
                "M",
                &["pub data T : Type 0 where\n  o : T\n", "  top : T\n"],
            ),
            (
                "D",
                &[
                    "from t.M use T, top\n\npub data U : Type 0 where\n  top : U\n\npub k : T\nk = top\n",
                ],
            ),
        ],
        edit: ("M", &["  top : T\n"], &["\npub top : T\ntop = o\n"]),
        two_libraries: false,
    },
    Case {
        name: "the header comes to name a constructor that is spelled like one of the file's, which a note prints",
        files: &[
            ("M", &[Z2]),
            (
                "D",
                &[
                    "from t.M use U\n\n",
                    PATH,
                    LAWS_N,
                    "\nabbrev pub h : (g : Type 0 → N) (e : (A : Type 0) → g A ≡ N.o) (P : N → N → Type 0) (a : N) (B : Type 0)\n    → P N.o (g B) → P (g (N.z ≡ a)) (g B)\nh g e P a B x = rw e x\n",
                ],
            ),
        ],
        edit: ("D", &["from t.M use U\n"], &["from t.M use U, z\n"]),
        two_libraries: false,
    },
    // Behind its type's name a constructor comes before a derived definition of that spelling, which takes a prime.
    Case {
        name: "a pattern writes a constructor spelled like a derived definition behind its type, which loses it",
        files: &[
            (
                "M",
                &["pub data W : Type 0 where\n  below : W\n  up : W → W\n"],
            ),
            (
                "D",
                &["from t.M use W, up\n\npub k : W → W → W\nk d W.below = d\nk d (up n) = n\n"],
            ),
        ],
        edit: ("M", &["  below : W\n"], &["  low : W\n"]),
        two_libraries: false,
    },
    Case {
        name: "a term names a derived definition, and its type gains a constructor of that name",
        files: &[
            (
                "M",
                &["pub data W : Type 0 where\n  low : W\n  up : W → W\n"],
            ),
            (
                "D",
                &["from t.M use W\n\npub k : W → Type 0\nk = W.Below (λ _. W)\n"],
            ),
        ],
        edit: ("M", &["  low : W\n"], &["  Below : W\n"]),
        two_libraries: false,
    },
    Case {
        name: "a term names a derived definition that gave way, and its type loses the constructor",
        files: &[
            (
                "M",
                &["pub data W : Type 0 where\n  Below : W\n  up : W → W\n"],
            ),
            (
                "D",
                &["from t.M use W\n\npub k : W → Type 0\nk = W.Below' (λ _. W)\n"],
            ),
        ],
        edit: ("M", &["  Below : W\n"], &["  low : W\n"]),
        two_libraries: false,
    },
    Case {
        name: "a term writes such a constructor behind its type, which loses it",
        files: &[
            (
                "M",
                &["pub data Rel : Type 0 → Type 1 where\n  diag : Rel ⊥\n  other : Rel ⊥\n"],
            ),
            ("D", &["from t.M use Rel\n\npub k : Rel ⊥\nk = Rel.diag\n"]),
        ],
        edit: ("M", &["  diag : Rel ⊥\n"], &["  dg : Rel ⊥\n"]),
        two_libraries: false,
    },
    // (its words name the type as the file's header lets it be written)
    Case {
        name: "the warning names the type whole, and the file's own header comes to bring the type",
        files: &[
            ("M", &[NAT, "abbrev pub T : Type 0\nT = ℕ\n"]),
            ("H", &["from t.M use T\n\npub k : T → T\nk zero = zero\n"]),
        ],
        edit: ("H", &["from t.M use T"], &["from t.M use ℕ, T"]),
        two_libraries: false,
    },
    Case {
        name: "turned round: the warning names the type short, and the header brings it no longer",
        files: &[
            ("M", &[NAT, "abbrev pub T : Type 0\nT = ℕ\n"]),
            (
                "H",
                &["from t.M use ℕ, T\n\npub k : T → T\nk zero = zero\n"],
            ),
        ],
        edit: ("H", &["from t.M use ℕ, T"], &["from t.M use T"]),
        two_libraries: false,
    },
    // What a kept note prints: a shared constructor behind its type's name, so how the TYPE can be written counts
    // too. Then idle names on an unfolding line, and the root's lines.
    Case {
        name: "a shared constructor that a note prints behind its type: the file's own header comes to bring the type",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
        ],
        edit: ("H", &["from t.M use T,"], &["from t.M use N, T,"]),
        two_libraries: false,
    },
    Case {
        name: "turned round: the header brings the type no longer",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use N, ", USED, "\n", NOTED]),
        ],
        edit: ("H", &["from t.M use N, T,"], &["from t.M use T,"]),
        two_libraries: false,
    },
    Case {
        name: "the header comes to bring the type under another name",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
        ],
        edit: ("H", &["from t.M use T,"], &["from t.M use N as Q, T,"]),
        two_libraries: false,
    },
    Case {
        name: "the other name for the type changes",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use N as Q, ", USED, "\n", NOTED]),
        ],
        edit: ("H", &["N as Q"], &["N as R"]),
        two_libraries: false,
    },
    Case {
        name: "a qualifier comes for the type's module",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
        ],
        edit: ("H", &["from t.M use T,"], &["use t.M\nfrom t.M use T,"]),
        two_libraries: false,
    },
    Case {
        name: "turned round: the qualifier goes",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["use t.M\nfrom t.M use ", USED, "\n", NOTED]),
        ],
        edit: ("H", &["use t.M\nfrom t.M use T,"], &["from t.M use T,"]),
        two_libraries: false,
    },
    Case {
        name: "the qualifier gets another name",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["use t.M as A\nfrom t.M use ", USED, "\n", NOTED]),
        ],
        edit: ("H", &["use t.M as A"], &["use t.M as C"]),
        two_libraries: false,
    },
    Case {
        name: "the header brings the OTHER type that shares the constructor",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
        ],
        edit: ("H", &["from t.M use T,"], &["from t.M use U, T,"]),
        two_libraries: false,
    },
    Case {
        name: "control: a module between comes to pass the type on, and the noted file does not bring it",
        files: &[
            ("M", &[LAWS, Z2]),
            ("Mid", &["pub from t.M use ", USED, "\n"]),
            ("H", &["from t.Mid use ", USED, "\n", NOTED]),
        ],
        edit: ("Mid", &["pub from t.M use T,"], &["pub from t.M use N, T,"]),
        two_libraries: false,
    },
    Case {
        name: "an item of the type's name comes in the noted file",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
        ],
        edit: (
            "H",
            &["\nabbrev pub h :"],
            &["\nabbrev pub N : T\nN = naught\n\nabbrev pub h :"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the header brings the type, and another item of its module comes under the type's name instead",
        files: &[
            ("M", &[LAWS, Z2, "\nabbrev pub other : T\nother = naught\n"]),
            ("H", &["from t.M use N, ", USED, "\n", NOTED]),
        ],
        edit: (
            "H",
            &["from t.M use N, T,"],
            &["from t.M use other as N, T,"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the sharing type stands in another module, and its constructor gets another name",
        files: &[
            ("M", &[LAWS]),
            ("M3", &["pub data U : Type 0 where\n  z : U\n"]),
            ("H", &["from t.M use ", USED, "\nfrom t.M3 use U\n", NOTED]),
        ],
        edit: ("M3", &["  z : U\n"], &["  zz : U\n"]),
        two_libraries: false,
    },
    Case {
        name: "the second type's constructor gets another name, so that nothing is shared",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
        ],
        edit: (
            "M",
            &["pub data U : Type 0 where\n  z : U\n"],
            &["pub data U : Type 0 where\n  zz : U\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the same and the header brings the type",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use N, ", USED, "\n", NOTED]),
        ],
        edit: (
            "M",
            &["pub data U : Type 0 where\n  z : U\n"],
            &["pub data U : Type 0 where\n  zz : U\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the type gets another name in its module, and no text of the noted file writes it",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["from t.M use ", USED, "\n", NOTED]),
        ],
        edit: (
            "M",
            &[
                "pub data N : Type 0 where\n  z : N\n  s : N → N\n  o : N\n\nabbrev pub T : Type 0\nT = N\n",
            ],
            &[
                "pub data NN : Type 0 where\n  z : NN\n  s : NN → NN\n  o : NN\n\nabbrev pub T : Type 0\nT = NN\n",
            ],
        ),
        two_libraries: false,
    },
    Case {
        name: "the type loses pub, and no text of the noted file writes it",
        // (What is `abbrev pub` over the type stands in a module below `M`. In `M` itself it would be refused once the type is private: that rule leaves the
        // module below as a gap. When that is closed, this case wants another road or goes.)
        files: &[
            ("M", &["pub mod Kid\n\n", LAWS_N, Z2]),
            ("M/Kid", &["from t.M use N, z\n\n", LAWS_OVER_N]),
            ("H", &["from t.M.Kid use ", USED, "\n", NOTED]),
        ],
        edit: ("M", &["pub data N : Type 0"], &["data N : Type 0"]),
        two_libraries: false,
    },
    Case {
        name: "a declaration stands above the noted one, and the header comes to bring the type",
        files: &[
            ("M", &[LAWS, Z2]),
            (
                "H",
                &[
                    "from t.M use ",
                    USED,
                    "\n\nabbrev pub first : T\nfirst = naught\n",
                    NOTED,
                ],
            ),
        ],
        edit: ("H", &["from t.M use T,"], &["from t.M use N, T,"]),
        two_libraries: false,
    },
    Case {
        name: "a name on an unfolding line is idle while it is an abbreviation, and the mark goes",
        files: &[
            ("B", &[NAT, PATH, "abbrev pub ab : ℕ → ℕ\nab n = n\n"]),
            (
                "D",
                &[
                    "from t.B use ℕ, ◌≡◌, rfl, ab\n\npub thm : (n : ℕ) → ab n ≡ n\nunfolding ab\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("B", &["abbrev pub ab"], &["unfoldable pub ab"]),
        two_libraries: false,
    },
    Case {
        name: "turned round: the mark comes",
        files: &[
            ("B", &[NAT, PATH, "unfoldable pub ab : ℕ → ℕ\nab n = n\n"]),
            (
                "D",
                &[
                    "from t.B use ℕ, ◌≡◌, rfl, ab\n\npub thm : (n : ℕ) → ab n ≡ n\nunfolding ab\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("B", &["unfoldable pub ab"], &["abbrev pub ab"]),
        two_libraries: false,
    },
    Case {
        name: "the root's line for a module goes",
        files: &[
            ("M", &[NAT]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ → ℕ\nk n = n\n"]),
        ],
        edit: ("Lib", &["pub mod M\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "the root's line for a module loses pub",
        files: &[
            ("M", &[NAT]),
            ("D", &["from t.M use ℕ\n\npub k : ℕ → ℕ\nk n = n\n"]),
        ],
        edit: ("Lib", &["pub mod M\n"], &["mod M\n"]),
        two_libraries: false,
    },
    Case {
        name: "a module below another, whose line for it loses pub",
        files: &[
            ("M", &["pub mod In\n"]),
            ("M/In", &[NAT]),
            ("D", &["from t.M.In use ℕ\n\npub k : ℕ → ℕ\nk n = n\n"]),
        ],
        edit: ("M", &["pub mod In\n"], &["mod In\n"]),
        two_libraries: false,
    },
    Case {
        name: "a dependency leaves the project file's list",
        files: &[
            ("@dep/Lib", &["pub mod Y\n"]),
            ("@dep/Y", &["pub data Y : Type 0 where\n  y0 : Y\n"]),
            ("D", &["from dep.Y use Y\n\npub k : Y → Y\nk y = y\n"]),
        ],
        edit: (
            "@antt-project.json",
            &[",\"mounts\":{\"dep\":\"dep\"}"],
            &[],
        ),
        two_libraries: true,
    },
    Case {
        name: "a constructor that a note prints behind a qualifier, and a second data type comes with a constructor of that name",
        files: &[
            ("M", &[LAWS]),
            ("H", &["use t.M as Q\nfrom t.M use ", USED, "\n", NOTED]),
        ],
        edit: (
            "M",
            &["Law g = (n : T) → g n z ≡ n\n"],
            &["Law g = (n : T) → g n z ≡ n\n", Z2],
        ),
        two_libraries: false,
    },
    Case {
        name: "turned round: the second data type goes",
        files: &[
            ("M", &[LAWS, Z2]),
            ("H", &["use t.M as Q\nfrom t.M use ", USED, "\n", NOTED]),
        ],
        edit: ("M", &[Z2], &[]),
        two_libraries: false,
    },
    // Chains of unfolding and of passing on; a block with a parameter; an argument given by name; records; a where-bound lemma.
    Case {
        name: "unfoldable is passed on twice, and the first hop loses the mark",
        files: &[
            ("B", &[NAT, PATH, FDEF]),
            ("Mid1", &["unfoldable pub from t.B use f\n"]),
            ("Mid2", &["unfoldable pub from t.Mid1 use f\n"]),
            (
                "D",
                &[
                    USEU,
                    "from t.Mid2 use f\n\npub thm : (n : ℕ) → f n ≡ n\nunfolding f\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("Mid1", &["unfoldable pub from"], &["pub from"]),
        two_libraries: false,
    },
    Case {
        name: "the same and the second hop loses it",
        files: &[
            ("B", &[NAT, PATH, FDEF]),
            ("Mid1", &["unfoldable pub from t.B use f\n"]),
            ("Mid2", &["unfoldable pub from t.Mid1 use f\n"]),
            (
                "D",
                &[
                    USEU,
                    "from t.Mid2 use f\n\npub thm : (n : ℕ) → f n ≡ n\nunfolding f\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("Mid2", &["unfoldable pub from"], &["pub from"]),
        two_libraries: false,
    },
    Case {
        name: "a child module passes its parent's definition on with the right to unfold it, and the parent takes the mark off",
        files: &[
            ("B", &["pub mod Kid\n\n", NAT, PATH, FDEF]),
            ("B/Kid", &["unfoldable pub from t.B use f\n"]),
            (
                "D",
                &[
                    USEU,
                    "from t.B.Kid use f\n\npub thm : (n : ℕ) → f n ≡ n\nunfolding f\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("B", &["unfoldable pub f"], &["pub f"]),
        two_libraries: false,
    },
    Case {
        name: "three definitions in three modules, each unfolding the one below by its line, and the lowest line goes",
        files: &[
            ("B", &[NAT, PATH, FDEF]),
            ("M1", &[USEU, G_OVER_F]),
            ("M2", &[USEU, GG_OVER_G]),
            ("D", &[USEU, GG_THM]),
        ],
        edit: (
            "M1",
            &["unfoldable pub g : ℕ → ℕ\nunfolding f\n"],
            &["unfoldable pub g : ℕ → ℕ\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "the same and the lowest definition's clause changes",
        files: &[
            ("B", &[NAT, PATH, FDEF]),
            ("M1", &[USEU, G_OVER_F]),
            ("M2", &[USEU, GG_OVER_G]),
            ("D", &[USEU, GG_THM]),
        ],
        edit: ("B", &["f n = n\n"], &["f n = suc n\n"]),
        two_libraries: false,
    },
    Case {
        name: "the same and the lowest definition loses unfoldable",
        files: &[
            ("B", &[NAT, PATH, FDEF]),
            ("M1", &[USEU, G_OVER_F]),
            ("M2", &[USEU, GG_OVER_G]),
            ("D", &[USEU, GG_THM]),
        ],
        edit: ("B", &["unfoldable pub f"], &["pub f"]),
        two_libraries: false,
    },
    Case {
        name: "an abbreviation over an abbreviation, three modules, and the lower one becomes abstract",
        files: &[
            ("B", &[NAT, PATH, FDEF]),
            (
                "M1",
                &[
                    USEU,
                    "from t.B use f\n\nabbrev pub a1 : ℕ → ℕ\na1 n = suc n\n",
                ],
            ),
            (
                "M2",
                &[
                    USEU,
                    "from t.M1 use a1\n\nabbrev pub a2 : ℕ → ℕ\na2 n = a1 n\n",
                ],
            ),
            (
                "D",
                &[
                    USEU,
                    "from t.M2 use a2\n\npub thm : (n : ℕ) → a2 n ≡ suc n\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("M1", &["abbrev pub a1"], &["pub a1"]),
        two_libraries: false,
    },
    Case {
        name: "a child module unfolds its parent's private definition, which changes",
        files: &[
            ("B", &[NAT, PATH, FDEF]),
            ("M", &[USEU, "pub mod In\n\np : ℕ → ℕ\np n = n\n"]),
            (
                "M/In",
                &[
                    USEU,
                    "from t.M use p\n\nthm : (n : ℕ) → p n ≡ n\nunfolding p\nthm n = rfl\n",
                ],
            ),
        ],
        edit: ("M", &["p n = n\n"], &["p n = suc n\n"]),
        two_libraries: false,
    },
    Case {
        name: "a definition of a block with a parameter, and the block gains a parameter",
        files: &[
            ("B", &[NAT, PATH, FDEF, "\n", BLK]),
            (
                "D",
                &[
                    USEU,
                    "from t.B use addk\n\npub thm : addk zero (suc zero) ≡ zero\nthm = rfl\n",
                ],
            ),
        ],
        edit: ("B", &["mod _ (k : ℕ) where"], &["mod _ (k j : ℕ) where"]),
        two_libraries: false,
    },
    Case {
        name: "an implicit argument that the reader gives by name gets another name",
        files: &[
            (
                "B",
                &[
                    NAT,
                    PATH,
                    FDEF,
                    "\nabbrev pub idf : {X : Type 0} → X → X\nidf x = x\n",
                ],
            ),
            (
                "D",
                &[
                    USEU,
                    "from t.B use idf\n\npub k : ℕ\nk = idf {X = ℕ} zero\n",
                ],
            ),
        ],
        edit: ("B", &["{X : Type 0} → X → X"], &["{Y : Type 0} → Y → Y"]),
        two_libraries: false,
    },
    Case {
        name: "a record value by fields, and a field is added",
        files: &[
            ("B", &[NAT, PATH, FDEF, "\n", REC]),
            (
                "D",
                &[
                    USEU,
                    "from t.B use R\n\npub r : R\nr = record { a = zero; b = zero }\n",
                ],
            ),
        ],
        edit: ("B", &["  pub b : ℕ\n"], &["  pub b : ℕ\n  pub c : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "a projection by name, and the fields change places",
        files: &[
            ("B", &[NAT, PATH, FDEF, "\n", REC]),
            ("D", &[USEU, "from t.B use R\n\npub k : R → ℕ\nk r = r.a\n"]),
        ],
        edit: (
            "B",
            &["  pub a : ℕ\n  pub b : ℕ\n"],
            &["  pub b : ℕ\n  pub a : ℕ\n"],
        ),
        two_libraries: false,
    },
    Case {
        name: "a field loses pub, and the reader makes a value",
        files: &[
            ("B", &[NAT, PATH, FDEF, "\n", REC]),
            (
                "D",
                &[
                    USEU,
                    "from t.B use R\n\npub r : R\nr = record { a = zero; b = zero }\n",
                ],
            ),
        ],
        edit: ("B", &["  pub b : ℕ\n"], &["  b : ℕ\n"]),
        two_libraries: false,
    },
    Case {
        name: "rw by a where-bound lemma that calls a lemma of another module, whose statement changes",
        files: &[
            (
                "B",
                &[
                    NAT,
                    PATH,
                    FDEF,
                    "\npub f-id : (n : ℕ) → f n ≡ n\nunfolding f\nf-id n = rfl\n",
                ],
            ),
            (
                "D",
                &[
                    USEU,
                    "from t.B use f, f-id\n",
                    THM,
                    "rw lem rfl\n  where\n    lem : f n ≡ n\n    lem = f-id n\n",
                ],
            ),
        ],
        edit: (
            "B",
            &["pub f-id : (n : ℕ) → f n ≡ n\nunfolding f\nf-id n = rfl\n"],
            &["pub f-id : (n : ℕ) → n ≡ f n\nunfolding f\nf-id n = rfl\n"],
        ),
        two_libraries: false,
    },
    // How a path is resolved, and a term that names an item by its module's whole path.
    Case {
        name: "a term names an item by its module's whole path, and the item goes",
        files: &[
            (
                "M",
                &[
                    NAT,
                    "abbrev pub a : ℕ\na = zero\n\nabbrev pub b : ℕ\nb = zero\n",
                ],
            ),
            ("D", &["from t.M use ℕ, a\n\npub k : ℕ\nk = t.M.b\n"]),
        ],
        edit: ("M", &["abbrev pub b : ℕ\nb = zero\n"], &[]),
        two_libraries: false,
    },
    Case {
        name: "the same and the item loses pub",
        files: &[
            (
                "M",
                &[
                    NAT,
                    "abbrev pub a : ℕ\na = zero\n\nabbrev pub b : ℕ\nb = zero\n",
                ],
            ),
            ("D", &["from t.M use ℕ, a\n\npub k : ℕ\nk = t.M.b\n"]),
        ],
