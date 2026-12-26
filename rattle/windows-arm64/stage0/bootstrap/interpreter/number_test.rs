// Compares number.rt, which is also Rust, with the processor's floats.
#![allow(dead_code)]
#[path = "number.rt"]
mod number;
use number::Number;

fn same(what: &str, a: f64, b: f64, got: Number, want: f64) {
    let got = f64::from_bits(got.to_bits());
    let good = got.to_bits() == want.to_bits() || got.is_nan() && want.is_nan();
    assert!(good, "{what} of {a:e} and {b:e} is {got:e}, not {want:e}");
}

// The C library of some targets rounds the number just below a half up.
fn nearest(a: f64) -> f64 {
    let (near, rest) = (a.trunc(), (a - a.trunc()).abs());
    if rest >= 0.5 { near + 1f64.copysign(a) } else { near }
}

fn main() {
    let mut state = 0x9e3779b97f4a7c15u64;
    let mut next = || { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state };
    let special = [0.0, -0.0, 1.0, -1.0, 0.5, 1.5, 2.5, -2.5, 0.49999999999999994, 4503599627370497.5, 9007199254740993.0,
        f64::MAX, f64::MIN, f64::MIN_POSITIVE, 5e-324, -5e-324, f64::INFINITY, f64::NEG_INFINITY, f64::NAN,
        f32::MAX as f64, 3.4028235677973366e38, f32::MIN_POSITIVE as f64, 1e-45, 7e-46, 7.006492321624085e-46, 1e-50];
    let rounds: usize = 3_000_000;
    for turn in 0..rounds + special.len() * special.len() {
        let mut pick = |other: u64| {
            let bits = next();
            match next() % 5 {
                0 => f64::from_bits(bits),
                // Near the other, so that sums cancel.
                1 => f64::from_bits((other ^ bits >> 40).wrapping_add((next() % 7) << 52)),
                2 => (bits as i64 >> (next() % 60)) as f64 / 8.0,
                3 => f32::from_bits(bits as u32) as f64,
                _ => f64::from_bits(bits >> 12 & bits | (1023 - 60 + next() % 120) << 52 | bits & 1 << 63),
            }
        };
        let (a, b) = if turn < rounds { let a = pick(0x3ff << 52); (a, pick(a.to_bits())) } else {
            let at = turn - rounds; (special[at / special.len()], special[at % special.len()])
        };
        let (x, y) = (Number::from_bits(a.to_bits()), Number::from_bits(b.to_bits()));
        same("sum", a, b, x.add(y), a + b);
        same("difference", a, b, x.sub(y), a - b);
        same("product", a, b, x.mul(y), a * b);
        same("quotient", a, b, x.div(y), a / b);
        same("trunc", a, b, x.trunc(), a.trunc());
        same("floor", a, b, x.floor(), a.floor());
        same("ceil", a, b, x.ceil(), a.ceil());
        same("round", a, b, x.round(), nearest(a));
        same("even", a, b, x.round_ties_even(), a.round_ties_even());
        assert_eq!((x.compare(y), x.is_equal(y), x.is_nan()), (a.partial_cmp(&b), a == b, a.is_nan()), "{a:e} {b:e}");
        assert_eq!(x.magnitude(), a.abs() as u128, "{a:e}");
        if !a.is_nan() {
            assert_eq!(x.to_short(), (a as f32).to_bits(), "{a:e}");
            same("shortened", a, b, x.shortened(), a as f32 as f64);
        }
        let short = a.to_bits() as u32;
        same("lengthened", a, b, Number::from_short(short), f32::from_bits(short) as f64);
        let whole = (a.to_bits() as u128) << 64 | b.to_bits() as u128;
        let whole = whole >> (b.to_bits() % 128) as u32;
        same("whole", a, b, Number::from_whole(whole), whole as f64);
        same("short whole", a, b, Number::from_whole_shortened(whole), whole as f32 as f64);
    }
    println!("{rounds} pairs agree");
}
