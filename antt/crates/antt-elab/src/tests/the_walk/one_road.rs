









                "use lib.Q.RR.T as TT\nfrom lib.P use T as TT\nfrom TT use x\n",
                "use lib.R.T as TT\nfrom lib.P use T as TT\nfrom TT use x\n",
                "x",
                "x",
            "four-columns-{}-{k}",
            (
            (
            ("", "lib.D.Open.o"),
            ("", "lib.D.Open.o"),
            ("", "lib.D.Open.o"),
            ("", "lib.D.Open.o"),
            ("", "lib.D.p"),
            ("", "lib.D.p"),
            ("", "lib.D.y"),
            ("", "lib.D.y"),
            ("", "lib.D.zero"),
            ("", "lib.D.zero"),
            ("", "lib.Q.RR.T.x"),
            ("", "lib.Q.RR.T.x"),
            ("", "lib.R.T.x"),
            ("", "lib.R.T.x"),
            ("", "lib.X.DD.Open.o"),
            ("", "lib.X.DD.Open.o"),
            ("", "lib.X.DD.Open.o"),
            ("", "lib.X.DD.Open.o"),
            ("", "lib.X.DD.p"),
            ("", "lib.X.DD.p"),
            ("", "lib.X.DD.y"),
            ("", "lib.X.DD.y"),
            ("", "lib.X.DD.zero"),
            ("", "lib.X.DD.zero"),
            ("", "package.lib.R.hid"),
            ("from lib.D use p\n", "p"),
            ("from lib.D use p\n", "p"),
            ("from lib.D use y\n", "y"),
            ("from lib.D use y\n", "y"),
            ("from lib.D use zero\n", "zero"),
            ("from lib.D use zero\n", "zero"),
            ("from lib.D.Open use o\n", "o"),
            ("from lib.D.Open use o\n", "o"),
            ("from lib.D.Open use o\n", "o"),
            ("from lib.Q.RR.H use T\nuse lib.M as T\n", "T.x"),
            ("from lib.Q.RR.H use T\nuse lib.M as T\nfrom T use x\n", "x"),
            ("from lib.Q.RR.T use x\n", "x"),
            ("from lib.Q.RR.T use x\n", "x"),
            ("from lib.R.H use T\nuse lib.M as T\n", "T.x"),
            ("from lib.R.H use T\nuse lib.M as T\nfrom T use x\n", "x"),
            ("from lib.R.T use x\n", "x"),
            ("from lib.R.T use x\n", "x"),
            ("from lib.X.DD use p\n", "p"),
            ("from lib.X.DD use p\n", "p"),
            ("from lib.X.DD use y\n", "y"),
            ("from lib.X.DD use y\n", "y"),
            ("from lib.X.DD use zero\n", "zero"),
            ("from lib.X.DD use zero\n", "zero"),
            ("from lib.X.DD.Open use o\n", "o"),
            ("from lib.X.DD.Open use o\n", "o"),
            ("from lib.X.DD.Open use o\n", "o"),
            ("from package.lib.R use hid\n", "hid"),
            ("from TT use x\nuse lib.Q.RR.T as TT\n", "x"),
            ("from TT use x\nuse lib.R.T as TT\n", "x"),
            ("pub from lib.D use zero\n", ""),
            ("pub from lib.X.DD use zero\n", ""),
            ("pub mod Sub\n", "lib.D.LL.w"),
            ("pub mod Sub\n", "lib.X.DD.LL.w"),
            ("pub mod Sub\nfrom lib.D use *\n", ""),
            ("pub mod Sub\nfrom lib.D use y\nfrom lib.D use *\n", ""),
            ("pub mod Sub\nfrom lib.D use y\nfrom lib.X.DD use *\n", ""),
            ("pub mod Sub\nfrom lib.D.LL use *\n", "w"),
            ("pub mod Sub\nfrom lib.X.DD use *\n", ""),
            ("pub mod Sub\nfrom lib.X.DD.LL use *\n", "w"),
            ("pub mod Sub\npub from lib.D use *\n", ""),
            ("pub mod Sub\npub from lib.X.DD use *\n", ""),
            ("pub mod Sub\nuse lib.Q.RR.T as TT\n", "TT.x"),
            ("pub mod Sub\nuse lib.Q.RR.T as TT\nfrom TT use *\n", "x"),
            ("pub mod Sub\nuse lib.R.T as TT\n", "TT.x"),
            ("pub mod Sub\nuse lib.R.T as TT\nfrom TT use *\n", "x"),
            ("pub use lib.D.Open as Oo\n", ""),
            ("pub use lib.D.Open\n", ""),
            ("pub use lib.X.DD.Open as Oo\n", ""),
            ("pub use lib.X.DD.Open\n", ""),
            ("src/D.antt", "pub mod K\nmod H\n"),
            ("src/D/H.antt", "pub mod I\n"),
            ("src/D/H/I.antt", "abbrev pub o : Type 1\no = Type 0\n"),
            ("use lib.D as Zd\npub use Zd.Open\n", ""),
            ("use lib.D.Open\n", "Open.o"),
            ("use lib.M as TT\n", "TT.x"),
            ("use lib.M as TT\nfrom TT use x\n", "x"),
            ("use lib.Q.RR.T as TT\n", "TT.Sb.z"),
            ("use lib.Q.RR.T as TT\n", "TT.x"),
            ("use lib.Q.RR.T as TT\n", "TT.x"),
            ("use lib.Q.RR.T as TT\n", "TT.x"),
            ("use lib.Q.RR.T as TT\nfrom lib.P use T as TT\n", "TT.x"),
            ("use lib.Q.RR.T as TT\nfrom TT use x\n", "x"),
            ("use lib.Q.RR.T as TT\nfrom TT use x\n", "x"),
            ("use lib.Q.RR.T as TT\nfrom TT.Sb use z\n", "z"),
            ("use lib.Q.RR.T as TT\npub from TT use x\n", ""),
            ("use lib.Q.RR.T as TT\nuse TT as T2\n", "T2.x"),
            ("use lib.Q.RR.T as TT\nuse TT as T2\nfrom T2 use x\n", "x"),
            ("use lib.Q.T as Tm\n", "Tm.hid"),
            ("use lib.Q.T as Tm\nfrom Tm use hid\n", "hid"),
            ("use lib.R.T as TT\n", "TT.Sb.z"),
            ("use lib.R.T as TT\n", "TT.x"),
            ("use lib.R.T as TT\n", "TT.x"),
            ("use lib.R.T as TT\n", "TT.x"),
            ("use lib.R.T as TT\nfrom lib.P use T as TT\n", "TT.x"),
            ("use lib.R.T as TT\nfrom TT use x\n", "x"),
            ("use lib.R.T as TT\nfrom TT use x\n", "x"),
            ("use lib.R.T as TT\nfrom TT.Sb use z\n", "z"),
            ("use lib.R.T as TT\npub from TT use x\n", ""),
            ("use lib.R.T as TT\nuse TT as T2\n", "T2.x"),
            ("use lib.R.T as TT\nuse TT as T2\nfrom T2 use x\n", "x"),
            ("use lib.X.DD as Zd\npub use Zd.Open\n", ""),
            ("use lib.X.DD.Open\n", "Open.o"),
            ),
            ),
            Admitted(warned) => format!("admitted, warned: {warned}"),
            f.name.replace([' ', ':', '\'', '(', ')'], "-")
            false => Admitted(warned).words(),
            let wanted = f.want.words();
            Means(item, warned) => format!("admitted, `{item}`, warned: {warned}"),
            off.push(format!("{}: wanted {wanted:?}, said {said:?}", f.name));
            Refused => "refused".to_string(),
            return Refused.words();
            true => Means(&c.normal_form(probe).expect("it is admitted"), warned).words(),
            X,
        "" => header.to_string(),
        "abbrev pub w : Type 1\nw = Type 0\n\nabbrev hw : Type 1\nhw = Type 0\n",
        "from lib.P use T\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
        "from lib.P use T\npub mod Sub\npub use lib.M.Sub as Sb\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
        "g"
        "pub mod K\n\npub data A : Type 0 where\n  zero : A\n\ndata B : Type 0 where\n  zero : B\n",
        "pub mod K\nfrom lib.P use T\npub use lib.M as T\n",
        "pub mod K\nfrom lib.P use T\npub use lib.M as T\n",
        "pub mod K\nfrom lib.P use T\npub use lib.R.K.Sub as T\n",
        "pub mod K\npub mod Open\npub use lib.D.Open\n",
        "pub mod K\nuse lib.D.K.Sub as LL\n\nabbrev pub y : Type 1\ny = Type 0\n",
        "pub mod Kid\n\nabbrev hid : Type 1\nhid = Type 0\n",
        "pub mod Kid\n\nabbrev hid : Type 1\nhid = Type 0\n",
        "pub mod Kid\n\nabbrev pub hid : Type 1\nhid = Type 0\n",
        "pub record T : Type 1 where\n  pub hid : Type 0\n",
        "src/D.antt",
        "src/D.antt",
        "src/D.antt",
        "src/D/K/Sub.antt",
        "src/M.antt",
        "src/P.antt",
        "src/R.antt",
        "src/R.antt",
        "src/R.antt",
        "src/R.antt",
        "src/R.antt",
        "src/R.antt",
        "src/R/K/Sub.antt",
        "t"
        "{} of {} families:\n{}",
        &files,
        &format!(
        (!name.contains('/')).then(|| format!("pub mod {name}\n"))
        ),
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        ],
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[
        columns: &[("pub use lib.X.DD.H.I\n", ""), ("pub use lib.D.H.I\n", "")],
        columns: &[(THE_GLOBS, "")],
        columns: &[(THE_GLOBS, "")],
        decl => format!("{header}\n{decl}{name}\n"),
        decl: "",
        decl: "",
        decl: "",
        decl: "",
        decl: "",
        decl: "",
        decl: "",
        decl: "",
        decl: "",
        decl: "",
        decl: GIVEN,
        decl: MEMBER,
        decl: MEMBER,
        decl: MEMBER,
        decl: MEMBER,
        decl: MEMBER,
        decl: MEMBER,
        decl: MEMBER,
        decl: MEMBER,
        decl: MEMBER,
        decl: MEMBER,
        decl: NO_TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        decl: TYPE,
        FAMILIES.len(),
        files: &[
        files: ADVICE,
        files: ALIAS_DEEP,
        files: ALIAS_DEEP,
        files: ALIAS_DEEP,
        files: ALIAS_DEEP,
        files: ALIAS_DEEP,
        files: ALIAS_GLOB,
        files: BELOW,
        files: BELOW,
        files: BESIDE,
        files: BESIDE,
        files: CHILD_BELOW,
        files: CHILD_BESIDE,
        files: CHILD_BY_A_ROW,
        files: CONSTRUCTORS,
        files: CONSTRUCTORS,
        files: CONSTRUCTORS,
        files: COVERED_PRIVATE,
        files: COVERED_PUB,
        files: GLOB,
        files: GLOB,
        files: GLOB,
        files: GLOB,
        files: ITEM_BESIDE_MODULE,
        files: ITEM_BESIDE_MODULE,
        files: ITEM_BESIDE_MODULE,
        files: ITEM_BY_A_PRIVATE_ROW,
        files: PRIVATE_CHILD,
        files: PRIVATE_CHILD,
        files: PRIVATE_CHILD,
        files: THE_SAME_FROM_OUTSIDE,
        files: THE_SAME_FROM_OUTSIDE,
        if c.stopped.is_some() || c.decls.iter().any(|d| d.status != Status::Admitted) {
        if said.iter().any(|said| *said != f.want.words()) {
        let c = crate::session::check_path(&path, &src, opts(stack));
        let name = file.0.strip_prefix("src/")?.strip_suffix(".antt")?;
        let said: Vec<String> = (0..f.columns.len()).map(|k| reads(f, k)).collect();
        let src = std::fs::read_to_string(&path).unwrap();
        let warned = !c.header_warnings.is_empty();
        match has_a_body {
        match self {
        name: "a child behind a row, from below",
        name: "a child behind a row, from outside",
        name: "a glob of a module that the file stands below",
        name: "a glob through a private row to a module below the file",
        name: "a name for a module below the file, then a glob",
        name: "a name for a module by its own path",
        name: "a name for the module that an item shares: the member comes first",
        name: "a name for the module, from outside",
        name: "a name for the module, then a line two names deep",
        name: "a name for the module, then a line",
        name: "a private child, with no pub",
        name: "a private item beside a pub row for a module",
        name: "a private name from below",
        name: "a private name from outside",
        name: "a private name that a member covers, by a glob",
        name: "a pub and a private constructor of one spelling, no type to tell",
        name: "a pub name from below",
        name: "a pub name from outside",
        name: "a second name for a module is refused by every road",
        name: "a table's row brings the child itself",
        name: "an item by a private row beside a module under one name",
        name: "pub use behind a name for the module",
        name: "pub use of a constructor that a private one shares",
        name: "pub use of a private child",
        name: "pub use of a private child, under another name, and behind a name for its parent",
        name: "pub use of a pub child of a private child",
        name: "the line above the line that names the module",
        name: "the same beside a line that names the module",
        name: "the same from outside: the module's name",
        name: "the same with a pub name",
        name: "the same, a pub glob",
        name: "the same, with the type given",
        name: "the warning's advice, read back",
        off.is_empty(),
        off.join("\n")
        off.len(),
        reader: "src/R/Kid.antt",
        reader: "src/R/Kid.antt",
        reader: "src/R/Kid.antt",
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: K,
        reader: OUT,
        reader: OUT,
        reader: OUT,
        reader: OUT,
        reader: OUT,
        reader: R_K,
        reader: R_K,
        reader: R_K,
        reader: R_K,
        reader: R_K,
        reader: R_K,
        reader: R_K,
        reader: R_K,
        reader: R_K,
        reader: R_K,
        want: Admitted(false),
        want: Admitted(false),
        want: Admitted(true),
        want: Admitted(true),
        want: Means("lib.D.A.zero", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means("Type 0", false),
        want: Means(THE_FIELD, true),
        want: Means(THE_FIELD, true),
        want: Means(THE_FIELD, true),
        want: Means(THE_MODULES, false),
        want: Means(THE_MODULES, false),
        want: Means(THE_MODULES, false),
        want: Means(THE_MODULES, false),
        want: Means(THE_MODULES, false),
        want: Means(THE_MODULES, false),
        want: Refused,
        want: Refused,
        want: Refused,
        want: Refused,
        want: Refused,
        want: Refused,
        want: Refused,
        want: Refused,
        want: Refused,
        }
        }
        }
        }
    "abbrev k : {T : Type 0} → T → Type 1\nk x = Type 0\n\nabbrev pub t : Type 1\nt = k ";
    "from lib.P use T\n\nabbrev pub x : T → Type 1\nx r = Type 0\n",
    "pub data U : Type 0 where\n  u : U\n\npub record R : Type 0 where\n  pub hid : U\n",
    "pub mod K\n\nabbrev p : Type 1\np = Type 0\n\nabbrev pub y : Type 1\ny = Type 0\n";
    "pub record T : Type 2 where\n  pub x : Type 1\n",
    "pub use lib.R as R\npub from lib.S use R\n",
    "src/M.antt",
    "src/P.antt",
    "src/R/Kid/T.antt",
    "src/S.antt",
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    (
    ("src/Hm.antt", "pub from lib.P use T\n"),
    ("src/Q.antt", "pub use lib.R as T\npub from lib.P use T\n"),
    ("src/R.antt", "from lib.P use T\npub use lib.M as T\n"),
    ("src/R.antt", "pub mod K\nuse lib.Hm as H\n"),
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
    );
    );
    // (the modules at the top, for the library's root, and the project's own file is no module)
    /// admitted, and the definition `g` or `t` has this normal form. With a warning or not.
    /// admitted, with nothing to read. With a warning or not.
    Admitted(bool),
    antt_terms::with_large_stack(move |stack| {
    assert!(
    columns: &'static [(&'static str, &'static str)],
    decl: &'static str,
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    Family {
    files.extend_from_slice(f.files);
    files.push(("src/Lib.antt", &root));
    files.push((f.reader, &text));
    files: &'static [(&'static str, &'static str)],
    fn words(self) -> String {
    for f in FAMILIES {
    HAS_X,
    HAS_X,
    HAS_X,
    let (header, name) = f.columns[k];
    let (path, has_a_body) = (tree.path(f.reader), !f.decl.is_empty());
    let at_the_top = |file: &&(&str, &str)| {
    let mut files = vec![LIB];
    let mut off: Vec<String> = Vec::new();
    let probe = if f.decl.contains("abbrev pub t") {
    let root: String = files.iter().filter_map(|file| at_the_top(&file)).collect();
    let text = match f.decl {
    let tree = Tree::new(
    Means(&'a str, bool),
    name: &'static str,
    OPEN,
    Q,
    Q,
    Q,
    Q,
    Q,
    reader: &'static str,
    RECORD,
    RECORD,
    RECORD,
    RECORD,
    RECORD,
    Refused,
    S,
    S,
    SUB,
    T_OF_KID,
    T_OF_KID,
    want: Want<'static>,
    X,
    X,
    X,
    }
    }
    } else {
    })
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    },
    };
    };
    };
#[derive(Clone, Copy)]
#[test]
);
);
);
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! (by the normal form of the text's definition) and whether the file is warned. A family's text is its column's header, then its declaration, ending in the column's name.
//! One path, one answer: a table of texts, each read four ways from one file. A `use` line through another module's re-export, a `use` line by the module's own path, a dotted name through
//! the re-export in a declaration, and a dotted name by the module's own path. Each family says the answer that all of its columns are to give: the verdict, the item that the name means
/// `columns`: a `use` line through the re-export, and by the module's own path, then a dotted name through it, and by the module's own path, each as the file's header and the name behind
/// `decl`. A family with fewer columns has no term to hold beside the line.
/// Every family's columns give what the family says.
/// What a column gives, of the family `f`: the column `k`.
/// What a column of a family gives.
];
];
];
];
];
];
];
];
];
];
];
];
const ADVICE: &[(&str, &str)] = &[
const ALIAS_DEEP: &[(&str, &str)] = &[
const ALIAS_GLOB: &[(&str, &str)] = &[
const BELOW: &[(&str, &str)] = &[("src/D.antt", P_BELOW), X];
const BESIDE: &[(&str, &str)] = &[("src/D.antt", P_BESIDE), X];
const CHILD_BELOW: &[(&str, &str)] = &[("src/D.antt", "pub mod K\npub mod Open\n"), OPEN, X];
const CHILD_BESIDE: &[(&str, &str)] = &[("src/D.antt", "pub mod Open\n"), OPEN, X];
const CHILD_BY_A_ROW: &[(&str, &str)] = &[
const CONSTRUCTORS: &[(&str, &str)] = &[
const COVERED_PRIVATE: &[(&str, &str)] = &[
const COVERED_PUB: &[(&str, &str)] = &[
const FAMILIES: &[Family] = &[
const GIVEN: &str = "abbrev pub t : lib.D.A\nt = ";
const GLOB: &[(&str, &str)] = &[
const HAS_X: (&str, &str) = (
const ITEM_BESIDE_MODULE: &[(&str, &str)] = &[
const ITEM_BY_A_PRIVATE_ROW: &[(&str, &str)] = &[
const K: &str = "src/D/K.antt";
const MEMBER: &str = "abbrev pub g : lib.P.T → Type 1\ng = ";
const NO_TYPE: &str =
const OPEN: (&str, &str) = ("src/D/Open.antt", "abbrev pub o : Type 1\no = Type 0\n");
const OUT: &str = "src/Out.antt";
const P_BELOW: &str =
const P_BESIDE: &str = "abbrev p : Type 1\np = Type 0\n\nabbrev pub y : Type 1\ny = Type 0\n";
const PRIVATE_CHILD: &[(&str, &str)] = &[("src/D.antt", "pub mod K\nmod Open\n"), OPEN, X];
const Q: (&str, &str) = ("src/Q.antt", "pub use lib.R as RR\n");
const R_K: &str = "src/R/K.antt";
const RECORD: (&str, &str) = (
const S: (&str, &str) = (
const SUB: (&str, &str) = ("src/M/Sub.antt", "abbrev pub z : Type 1\nz = Type 0\n");
const T_OF_KID: (&str, &str) = (
const THE_FIELD: &str = "λ r. r.x";
const THE_GLOBS: &str = "pub mod T\nfrom lib.R.Kid.T use *\n\nabbrev k {ℓ} : {A : Type ℓ} → A → Type 0\nk _ = ⊥\n\nabbrev pub s : Type 0\ns = k R.hid\n";
const THE_MODULES: &str = "λ r. Type 0";
const THE_SAME_FROM_OUTSIDE: &[(&str, &str)] = &[
const TYPE: &str = "abbrev pub g : Type 1\ng = ";
const X: (&str, &str) = ("src/X.antt", "pub use lib.D as DD\n");
enum Want<'a> {
fn one_path_has_one_answer_by_every_road() {
fn reads(f: &Family, k: usize) -> String {
impl Want<'_> {
struct Family {
use super::*;
use Want::{Admitted, Means, Refused};
}
}
}
}
}
