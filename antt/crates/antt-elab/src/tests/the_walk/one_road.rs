// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! One path, one answer: a table of texts, each read four ways from one file. A `use` line through another module's re-export, a `use` line by the module's own path, a dotted name through
//! the re-export in a declaration, and a dotted name by the module's own path. Each family says the answer that all of its columns are to give: the verdict, the item that the name means
//! (by the normal form of the text's definition) and whether the file is warned. A family's text is its column's header, then its declaration, ending in the column's name.

use super::*;

/// What a column of a family gives.
#[derive(Clone, Copy)]
enum Want<'a> {
    /// admitted, and the definition `g` or `t` has this normal form. With a warning or not.
    Means(&'a str, bool),
    /// admitted, with nothing to read. With a warning or not.
    Admitted(bool),
    Refused,
}
use Want::{Admitted, Means, Refused};

impl Want<'_> {
    fn words(self) -> String {
        match self {
            Means(item, warned) => format!("admitted, `{item}`, warned: {warned}"),
            Admitted(warned) => format!("admitted, warned: {warned}"),
            Refused => "refused".to_string(),
        }
    }
}

/// `columns`: a `use` line through the re-export, and by the module's own path, then a dotted name through it, and by the module's own path, each as the file's header and the name behind
/// `decl`. A family with fewer columns has no term to hold beside the line.
struct Family {
    name: &'static str,
    files: &'static [(&'static str, &'static str)],
    reader: &'static str,
    decl: &'static str,
    columns: &'static [(&'static str, &'static str)],
    want: Want<'static>,
}

const X: (&str, &str) = ("src/X.antt", "pub use lib.D as DD\n");
const P_BELOW: &str =
    "pub mod K\n\nabbrev p : Type 1\np = Type 0\n\nabbrev pub y : Type 1\ny = Type 0\n";
const P_BESIDE: &str = "abbrev p : Type 1\np = Type 0\n\nabbrev pub y : Type 1\ny = Type 0\n";
const BELOW: &[(&str, &str)] = &[("src/D.antt", P_BELOW), X];
const BESIDE: &[(&str, &str)] = &[("src/D.antt", P_BESIDE), X];
const CONSTRUCTORS: &[(&str, &str)] = &[
    (
        "src/D.antt",
        "pub mod K\n\npub data A : Type 0 where\n  zero : A\n\ndata B : Type 0 where\n  zero : B\n",
    ),
    X,
];
const RECORD: (&str, &str) = (
    "src/P.antt",
    "pub record T : Type 2 where\n  pub x : Type 1\n",
);
const HAS_X: (&str, &str) = (
    "src/M.antt",
    "from lib.P use T\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
);
const Q: (&str, &str) = ("src/Q.antt", "pub use lib.R as RR\n");
const ITEM_BESIDE_MODULE: &[(&str, &str)] = &[
    RECORD,
    HAS_X,
    (
        "src/R.antt",
        "pub mod K\nfrom lib.P use T\npub use lib.M as T\n",
    ),
    Q,
];
const THE_SAME_FROM_OUTSIDE: &[(&str, &str)] = &[
    RECORD,
    HAS_X,
    ("src/R.antt", "from lib.P use T\npub use lib.M as T\n"),
    Q,
];
const ITEM_BY_A_PRIVATE_ROW: &[(&str, &str)] = &[
    RECORD,
    HAS_X,
    ("src/Hm.antt", "pub from lib.P use T\n"),
    ("src/R.antt", "pub mod K\nuse lib.Hm as H\n"),
    Q,
];
const ADVICE: &[(&str, &str)] = &[
    (
        "src/R.antt",
        "pub mod Kid\n\nabbrev hid : Type 1\nhid = Type 0\n",
    ),
    (
        "src/P.antt",
        "pub record T : Type 1 where\n  pub hid : Type 0\n",
    ),
    ("src/Q.antt", "pub use lib.R as T\npub from lib.P use T\n"),
];
const OPEN: (&str, &str) = ("src/D/Open.antt", "abbrev pub o : Type 1\no = Type 0\n");
const CHILD_BELOW: &[(&str, &str)] = &[("src/D.antt", "pub mod K\npub mod Open\n"), OPEN, X];
const PRIVATE_CHILD: &[(&str, &str)] = &[("src/D.antt", "pub mod K\nmod Open\n"), OPEN, X];
const CHILD_BESIDE: &[(&str, &str)] = &[("src/D.antt", "pub mod Open\n"), OPEN, X];
const CHILD_BY_A_ROW: &[(&str, &str)] = &[
    (
        "src/D.antt",
        "pub mod K\npub mod Open\npub use lib.D.Open\n",
    ),
    OPEN,
    X,
];
const GLOB: &[(&str, &str)] = &[
    (
        "src/D.antt",
        "pub mod K\nuse lib.D.K.Sub as LL\n\nabbrev pub y : Type 1\ny = Type 0\n",
    ),
    X,
    (
        "src/D/K/Sub.antt",
        "abbrev pub w : Type 1\nw = Type 0\n\nabbrev hw : Type 1\nhw = Type 0\n",
    ),
];
const S: (&str, &str) = (
    "src/S.antt",
    "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub hid : U\n",
);
const T_OF_KID: (&str, &str) = (
    "src/R/Kid/T.antt",
    "pub use lib.R as R\npub from lib.S use R\n",
);
const COVERED_PRIVATE: &[(&str, &str)] = &[
    S,
    (
        "src/R.antt",
        "pub mod Kid\n\nabbrev hid : Type 1\nhid = Type 0\n",
    ),
    T_OF_KID,
];
const COVERED_PUB: &[(&str, &str)] = &[
    S,
    (
        "src/R.antt",
        "pub mod Kid\n\nabbrev pub hid : Type 1\nhid = Type 0\n",
    ),
    T_OF_KID,
];
const SUB: (&str, &str) = ("src/M/Sub.antt", "abbrev pub z : Type 1\nz = Type 0\n");
const ALIAS_DEEP: &[(&str, &str)] = &[
    RECORD,
    (
        "src/M.antt",
        "from lib.P use T\npub mod Sub\npub use lib.M.Sub as Sb\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
    ),
    SUB,
    (
        "src/R.antt",
        "pub mod K\nfrom lib.P use T\npub use lib.M as T\n",
    ),
    Q,
];
const ALIAS_GLOB: &[(&str, &str)] = &[
    RECORD,
    (
        "src/R.antt",
        "pub mod K\nfrom lib.P use T\npub use lib.R.K.Sub as T\n",
    ),
    Q,
    (
        "src/R/K/Sub.antt",
        "from lib.P use T\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
    ),
];

const TYPE: &str = "abbrev pub g : Type 1\ng = ";
const MEMBER: &str = "abbrev pub g : lib.P.T → Type 1\ng = ";
const NO_TYPE: &str =
    "abbrev k : {T : Type 0} → T → Type 1\nk x = Type 0\n\nabbrev pub t : Type 1\nt = k ";
const GIVEN: &str = "abbrev pub t : lib.D.A\nt = ";
const K: &str = "src/D/K.antt";
const R_K: &str = "src/R/K.antt";
const OUT: &str = "src/Out.antt";
const THE_MODULES: &str = "λ r. Type 0";
const THE_FIELD: &str = "λ r. r.x";
const THE_GLOBS: &str = "pub mod T\nfrom lib.R.Kid.T use *\n\nabbrev k {ℓ} : {A : Type ℓ} → A → Type 0\nk _ = ⊥\n\nabbrev pub s : Type 0\ns = k R.hid\n";

const FAMILIES: &[Family] = &[
    Family {
        name: "a private name from below",
        files: BELOW,
        reader: K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD use p\n", "p"),
            ("from lib.D use p\n", "p"),
            ("", "lib.X.DD.p"),
            ("", "lib.D.p"),
        ],
    },
    Family {
        name: "a private name from outside",
        files: BESIDE,
        reader: OUT,
        decl: TYPE,
        want: Refused,
        columns: &[
            ("from lib.X.DD use p\n", "p"),
            ("from lib.D use p\n", "p"),
            ("", "lib.X.DD.p"),
            ("", "lib.D.p"),
        ],
    },
    Family {
        name: "a pub name from below",
        files: BELOW,
        reader: K,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD use y\n", "y"),
            ("from lib.D use y\n", "y"),
            ("", "lib.X.DD.y"),
            ("", "lib.D.y"),
        ],
    },
    Family {
        name: "a pub name from outside",
        files: BESIDE,
        reader: OUT,
        decl: TYPE,
        want: Means("Type 0", false),
        columns: &[
            ("from lib.X.DD use y\n", "y"),
            ("from lib.D use y\n", "y"),
            ("", "lib.X.DD.y"),
            ("", "lib.D.y"),
        ],
    },
    Family {
        name: "a pub and a private constructor of one spelling, no type to tell",
        files: CONSTRUCTORS,
        reader: K,
        decl: NO_TYPE,
        want: Refused,
        columns: &[
            ("from lib.X.DD use zero\n", "zero"),
            ("from lib.D use zero\n", "zero"),
            ("", "lib.X.DD.zero"),
            ("", "lib.D.zero"),
        ],
    },
    Family {
        name: "the same, with the type given",
        files: CONSTRUCTORS,
        reader: K,
        decl: GIVEN,
        want: Means("lib.D.A.zero", false),
        columns: &[
            ("from lib.X.DD use zero\n", "zero"),
            ("from lib.D use zero\n", "zero"),
            ("", "lib.X.DD.zero"),
            ("", "lib.D.zero"),
        ],
    },
    Family {
        name: "pub use of a constructor that a private one shares",
        files: CONSTRUCTORS,
        reader: K,
        decl: "",
        want: Refused,
        columns: &[
            ("pub from lib.X.DD use zero\n", ""),
            ("pub from lib.D use zero\n", ""),
        ],
    },
    Family {
        name: "a private item beside a pub row for a module",
        files: ITEM_BESIDE_MODULE,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_FIELD, true),
        columns: &[
            ("from lib.Q.RR.T use x\n", "x"),
            ("from lib.R.T use x\n", "x"),
            ("", "lib.Q.RR.T.x"),
            ("", "lib.R.T.x"),
        ],
    },
    Family {
        name: "the same from outside: the module's name",
        files: THE_SAME_FROM_OUTSIDE,
        reader: OUT,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("from lib.Q.RR.T use x\n", "x"),
            ("from lib.R.T use x\n", "x"),
            ("", "lib.Q.RR.T.x"),
            ("", "lib.R.T.x"),
        ],
    },
    Family {
        name: "a name for the module, then a line",
        files: ITEM_BESIDE_MODULE,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("use lib.Q.RR.T as TT\nfrom TT use x\n", "x"),
            ("use lib.R.T as TT\nfrom TT use x\n", "x"),
            ("use lib.Q.RR.T as TT\n", "TT.x"),
            ("use lib.R.T as TT\n", "TT.x"),
        ],
    },
    Family {
        name: "the line above the line that names the module",
        files: ITEM_BESIDE_MODULE,
        reader: R_K,
        decl: MEMBER,
        want: Means(THE_MODULES, false),
        columns: &[
            ("from TT use x\nuse lib.Q.RR.T as TT\n", "x"),
            ("from TT use x\nuse lib.R.T as TT\n", "x"),
            ("use lib.Q.RR.T as TT\n", "TT.x"),
            ("use lib.R.T as TT\n", "TT.x"),
        ],
    },
    Family {
        name: "the warning's advice, read back",
        files: ADVICE,
        reader: "src/R/Kid.antt",
        decl: TYPE,
        want: Means("Type 0", false),
