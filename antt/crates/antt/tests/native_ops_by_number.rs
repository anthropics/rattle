

















                    "abbrev {name} : (i : 𝕀) → ({types}) [ i = 0 ↦ ({calls}) | i = 1 ↦ ({answers}) ]\n{name} i = ({answers})\n\n"
                );
                [("right", Status::Admitted, right)].into_iter().chain(twin)
                expected.push((name, status, calls.clone()));
                let call = format!("{op} {a} {} {}", from.0, to.0);
                let name = format!("{verdict}-{k}-{n}");
                src += &format!(
                text(call, &slice(&x, from.1, to.1))
                |part: fn(&Claim) -> &str, by| Vec::from_iter(some.iter().map(part)).join(by);
            ..CheckOptions::on(stack)
            .chain([(far.clone(), usize::MAX)])
            .expect("they are offered");
            .map(|i| (i.to_string(), i))
            .select("nat,char,string")
            Claim(format!("{op} {a} {written}"), "Char", answer, quoted("!"))
            counts().map(one).collect()
            counts().map(one).collect()
            for (verdict, status, answers) in
            let (types, calls) = (join(|c| c.1, " × "), join(|c| &c.0, ", "));
            let answer = quoted(&char_at(&x, i).to_string());
            let join =
            let last = &some[some.len() - 1];
            let one = |&c: &char| count(format!("{op} {}", quoted(&c.to_string())), width(c));
            let one = |k| number(format!("{op} {a} {k}"), &x.div_rem(&two_to(k)).0);
            let one = |k| number(format!("{op} {a} {k}"), &x.mul(&two_to(k)));
            let one = |to: (String, usize)| {
            let right = join(|c| &c.2, ", ");
            let to = places().step_by(3);
            let twin = (n % 8 == 0).then_some(("wrong", Status::Rejected, wrong));
            let wrong = format!("{}{}", &right[..right.len() - last.2.len()], last.3);
            natives,
            Vec::from_iter(to.map(one))
            x.iter().map(one).collect()
            {
            }
            };
         bit_xor, shift_left, shift_right, log2\n\
         from Prim.Native.Char use Char, len_utf8\n\
         from Prim.Native.String use String, ◌++◌, len, count, compare, char_at, slice, find\n\n",
        "bit_and" => named(&x.bytewise(y, |a, b| a & b)),
        "bit_or" => named(&x.bytewise(y, |a, b| a | b)),
        "bit_xor" => named(&x.bytewise(y, |a, b| a ^ b)),
        "char_at" => Vec::from_iter(places().map(|(written, i)| {
        "compare" => vec![order(format!("compare {a} {b}"), x.cmp(&y))],
        "compare" => vec![order(format!("compare_ℕ {a} {b}"), x.compare(y))],
        "count" => vec![count(format!("count {a}"), x.len())],
        "find" => vec![count(format!("find {a} {b}"), find(&x, &y))],
        "from Prim.Native.Nat use ℕ, Ordering, ◌+◌, ◌*◌, ◌-◌, ◌/◌, ◌%◌, ◌^◌, compare as compare_ℕ, min, max, bit_and, bit_or, \
        "len" => vec![count(format!("len {a}"), len(&x))],
        "len_utf8" => {
        "len_utf8" | "len" | "count" | "char_at" | "slice" if !once => vec![],
        "log2" => vec![],
        "log2" if y.is_zero() => vec![count(format!("log2 {a}"), x.bits().max(1) as usize - 1)],
        "max" => named(if less { y } else { x }),
        "min" => named(if less { x } else { y }),
        "shift_left" => {
        "shift_left" if x.is_zero() => named(x),
        "shift_right" => {
        "shift_right" if by.is_none() => named(&Big::from_u128(0)),
        "slice" => Vec::from_iter(places().flat_map(|from| {
        "◌%◌" => infix("%", x.div_rem(y).1),
        "◌*◌" => infix("*", x.mul(y)),
        "◌++◌" => vec![text(format!("{a} ++ {b}"), &[x, y].concat())],
        "◌+◌" => infix("+", x.add(y)),
        "◌-◌" => infix("-", x.monus(y)),
        "◌/◌" => infix("/", x.div_rem(y).0),
        "◌^◌" => Vec::from_iter(counts().map(|k| number(format!("{a} ^ {k}"), &x.pow(k)))),
        "◌^◌" if x.bits() <= 1 && !y.is_zero() => infix("^", x.clone()),
        "◌^◌" if x.bits() > 130 => vec![],
        (0..len(&x) + 2)
        .chain(antt_native::string::OPS);
        .count()
        .filter(|&&n| c as u32 >= n)
        .into_iter()
        .iter()
        0 => vec![],
        0 if width(*c) <= b => [&[*c][..], &after].concat(),
        [] => 1,
        [c, ..] if i == 0 => *c,
        [c, rest @ ..] => width(*c) + find(rest, t),
        [c, rest @ ..] if i >= width(*c) => char_at(rest, i - width(*c)),
        _ => '\0',
        _ => after,
        _ => panic!("no claim for nat's {op}"),
        _ => panic!("no claim for the texts' {op}"),
        _ if s.starts_with(t) => 0,
        a.saturating_sub(width(*c)),
        assert!(amiss.is_empty(), "not as the oracle has it: {amiss:?}");
        assert!(caught.is_empty(), "antt caught a panic: {caught:?}");
        assert!(checked.stopped.is_none(), "{:?}", checked.stopped);
        assert!(claims.len() >= 13, "operation {k} has few claims");
        b.saturating_sub(width(*c)),
        by_op.push(pairs.flat_map(|(s, t)| of_texts(op, s, t)).collect());
        by_op.push(pairs.flat_map(|(x, y)| of_nat(op, x, y)).collect());
        Claim(call, "String", quoted(&answer), quoted(&(answer + "!")))
        for (n, some) in claims.chunks(16).enumerate() {
        let amiss = expected.iter().filter(|it| status(&it.0) != Some(&it.1));
        let amiss = Vec::from_iter(amiss.take(3));
        let answer = String::from_iter(answer);
        let caught = checked.all_caught();
        let checked = check_file_with(&src, options);
        let natives = antt_terms::native::NativeRegistry::new(antt_native::ALL)
        let options = CheckOptions {
        let pairs = all.iter().flat_map(|x| all.iter().map(move |y| (x, y)));
        let pairs = TEXTS.iter().flat_map(|s| TEXTS.iter().map(move |t| (s, t)));
        let status = |name: &str| Some(&checked.decls.iter().find(|d| d.name == name)?.status);
        Ordering::Equal => ("Ordering.eq", "Ordering.gt"),
        Ordering::Greater => ("Ordering.gt", "Ordering.lt"),
        Ordering::Less => ("Ordering.lt", "Ordering.eq"),
        rest,
        }
        }
        }
        }
        })),
        })),
        };
    "",
    "\u{7f}\u{80}\u{7ff}\u{800}\u{ffff}\u{10000}",
    "\u{d7ff}\u{e000}\u{10ffff}",
    "a",
    "a\0",
    "aab",
    "abcdefg",
    "abcdefgh",
    "abcdefgh\0",
    "abcdefghabcdefghab",
    "abcdefgλh",
    "aλb",
    "→𝕀",
    (small.into_iter().chain(edges.flat_map(around)).chain(wide)).collect()
    );
    );
    // Sixteen claims to a declaration; in one declaration of eight's twin the last answer is wrong.
    1 + [0x80, 0x800, 0x10000]
    antt_terms::with_large_stack(move |stack| {
    Big::from_u128(2).pow(k)
    Claim(call, "Ordering", right.into(), wrong.into())
    Claim(call, "ℕ", answer.to_decimal(), wrong.to_decimal())
    for (k, claims) in by_op.iter().enumerate() {
    for op in nat {
    for op in texts.map(bare) {
    let (a, b, less) = (x.to_decimal(), y.to_decimal(), x.compare(y).is_lt());
    let (a, b, once) = (quoted(s), quoted(t), t.is_empty());
    let (right, wrong) = match answer {
    let (x, y) = (Vec::from_iter(s.chars()), Vec::from_iter(t.chars()));
    let [c, rest @ ..] = s else { return vec![] };
    let after = slice(
    let all = numbers();
    let around = |k| [two_to(k).monus(&one), two_to(k), two_to(k).add(&one)];
    let bare = |op: &'static str| op.rsplit_once('.').expect("a module").1;
    let by = y.to_u128().filter(|&k| k <= 64).map(|k| k as u64);
    let counts = || by.into_iter().flat_map(|k| [k, k + 63, k + 127]);
    let edges = [32, 59, 62, 63, 64, 127, 128, 1024].into_iter();
    let far = "18446744073709551616".to_string();
    let infix = |sign: &str, answer: Big| vec![number(format!("{a} {sign} {b}"), &answer)];
    let mut by_op: Vec<Vec<Claim>> = Vec::new();
    let mut expected = Vec::new();
    let mut src = String::from(
    let named = |answer: &Big| vec![number(format!("{op} {a} {b}"), answer)];
    let nat = antt_native::nat::OPS.map(bare);
    let one = Big::from_u128(1);
    let places = || {
    let quoted = antt_text::quoted::write;
    let small = [0, 1, 2, 10, 64].map(Big::from_u128);
    let text = |call, answer: &[char]| {
    let texts = antt_native::char::OPS
    let wide = [(3, 300), (7, 500), (10, 40)].map(|(b, e)| Big::from_u128(b).pow(e));
    let wrong = answer.add(&Big::from_u128(1));
    match a {
    match op {
    match op {
    match s {
    match s {
    number(call, &Big::from_u128(answer as u128))
    s.iter().map(|&c| width(c)).sum()
    }
    }
    }
    }
    }
    }
    }
    }
    });
    };
    };
    };
#[path = "../../antt-native/tests/nat_second_oracle/big.rs"]
#[test]
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! by its number in the list alone, so an operation that is listed and has no claim here fails the test.
//! Every operation that the extensions list, through the kernel that decides: at the edges of machine words and at wide
//! numerals against `big::Big`, and at texts against the modules' clauses, written out here. The kernel knows an operation
/// A call, its type, the right answer and a wrong one.
/// One to four bytes a character; lengths about the words in which a kernel may hold a text; a beginning that repeats.
/// The claims of `nat`'s operation at x, and at y if it takes any second number.
];
const TEXTS: [&str; 13] = [
fn char_at(s: &[char], i: usize) -> char {
fn count(call: String, answer: usize) -> Claim {
fn every_listed_operation_gives_the_oracles_answer_and_no_other() {
fn find(s: &[char], t: &[char]) -> usize {
fn len(s: &[char]) -> usize {
fn number(call: String, answer: &Big) -> Claim {
fn numbers() -> Vec<Big> {
fn of_nat(op: &str, x: &Big, y: &Big) -> Vec<Claim> {
fn of_texts(op: &str, s: &str, t: &str) -> Vec<Claim> {
fn order(call: String, answer: Ordering) -> Claim {
fn slice(s: &[char], a: usize, b: usize) -> Vec<char> {
fn two_to(k: u64) -> Big {
fn width(c: char) -> usize {
mod big;
struct Claim(String, &'static str, String, String);
use antt_elab::session::{CheckOptions, Status, check_file_with};
use big::Big;
use std::cmp::Ordering;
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
