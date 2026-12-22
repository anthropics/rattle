














                format!("{}/{fields}", name.rsplit('.').next().expect("a name"))
            "{wide}"
            ("above", ErrorKind::NotYetSupported),
            ("down", ErrorKind::NotYetSupported),
            ("given", ErrorKind::UnknownDefinition),
            ("none", ErrorKind::UnknownDefinition),
            ("stuck", ErrorKind::NotYetSupported),
            ..CheckOptions::on(stack)
            antt_terms::native::NativeRegistry::new(antt_native::ALL).select("nat,char,string");
            assert_eq!(value(name).expect_err(name).kind, kind, "{name}");
            Datum::Constructor { name, fields } => {
            Datum::Literal { extension, bytes } => format!("{extension} {bytes:?}"),
            Datum::Record { labels } => format!("{labels:?}"),
            natives: natives.expect("they are offered"),
            wide.contains("one operation alone was charged more"),
            }
        );
        // (a host may ask inside a region of its own)
        // (a number, a character and a text are literals, however they were made)
        // (and the session's arena keeps none of it)
        ] {
        assert!(
        assert!(value("made").is_ok() && checked.normal_form("made").is_ok());
        assert_eq!(made.join(" "), wanted);
        assert_eq!(nodes(), before);
        assert_eq!(spelled.join(" "), wanted);
        assert_eq!(two.join(" "), wanted);
        assert_eq!(value("many").expect("data").len(), 200_001);
        drop(region);
        for (name, kind) in [
        let before = nodes();
        let checked = check_file_with(TEXT, options);
        let made: Vec<String> = value("made").expect("data").iter().map(short).collect();
        let natives =
        let nodes = || checked.globals.terms().final_lengths();
        let options = CheckOptions {
        let region = checked.globals.terms().scratch();
        let short = |it: &Datum| match it {
        let spelled: Vec<String> = value("spelled").expect("data").iter().map(short).collect();
        let two: Vec<String> = value("two").expect("data").iter().map(short).collect();
        let value = |name| KernelItems::of(&checked.globals).value(&checked.kernel_name(name));
        let wanted = "cons/2 nat [] cons/2 nat [3] cons/2 nat [0, 1] cons/2 nat [0, 0, 0, 0, 0, 0, 0, 0, 1] nil/0";
        let wanted = r#"["0", "1", "2"] char [97] string [98, 99, 100] string []"#;
        let wanted = r#"["0", "1"] cons/2 nat [255] cons/2 nat [0, 1] nil/0 []"#;
        let wide = value("wide").expect_err("a limit").message;
        }
        };
        };
    antt_terms::with_large_stack(|stack| {
    });
  cons : A → List A → List A
  nil : List A
";
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! What a definition computes to, as data (`antt_elab::items::KernelItems::value`).
above : ℕ
above = suc (suc given)
axiom given : ℕ
const TEXT: &str = "from Prim.Native.Nat use ℕ, zero, suc, ◌+◌, ◌^◌
data List (A : Type 0) : Type 0 where
down (suc n) rest = down n (cons (n + 255) rest)
down : ℕ → List ℕ → List ℕ
down zero rest = rest
fn a_value_is_listed_node_by_node_through_abstract_definitions() {
from Prim.Native.Char use Char, char
from Prim.Native.String use String, [], ◌∷◌
length (cons _ rest) = suc (length rest)
length : List ℕ → ℕ
length nil = zero
made : List ℕ
made = cons zero (cons (suc (1 + 1)) (cons (length (down 256 nil)) (cons (suc 18446744073709551615) nil)))
many : List ℕ
many = down 100000 nil
spelled : Char × String × String
spelled = (char (96 + 1) tt, char 98 tt ∷ \"c\" ∷ \"d\", [])
stuck : List ℕ
stuck = cons given nil
two : List ℕ × Unit {0}
two = (down 2 nil, tt)
use antt_elab::items::{Datum, KernelItems};
use antt_elab::session::{CheckOptions, check_file_with};
use antt_terms::ErrorKind;
wide : ℕ
wide = 3 ^ 4000000000
}
