// Compares lib.rt, which is also Rust, with Rust's own library.
#![allow(dead_code, unstable_name_collisions, unused_imports)]
#[path = "lib.rt"]
mod more;
use more::*;
use std::cmp::Ordering;

fn main() {
    let mut state = 0x9e3779b97f4a7c15u64;
    let mut next = || { state ^= state << 13; state ^= state >> 7; state ^= state << 17; state };
    let special = [0, 1, u128::MAX, u128::MAX - 1, 1 << 127, 1 << 64, (1 << 64) - 1];
    for _ in 0..2_000_000 {
        let mut pick = || match next() % 4 {
            0 => special[next() as usize % special.len()],
            _ => ((next() as u128) << 64 | next() as u128) >> (next() % 128),
        };
        let (a, b, c) = (pick(), pick(), pick());
        let (amount, flag) = ((next() % 140) as u32, next() & 1 == 1);
        assert_eq!(MoreBits::overflowing_add(a, b), a.overflowing_add(b));
        assert_eq!(MoreBits::overflowing_sub(a, b), a.overflowing_sub(b));
        let (sum, one) = a.overflowing_add(b);
        let (sum, two) = sum.overflowing_add(flag as u128);
        assert_eq!(MoreBits::carrying_add(a, b, flag), (sum, one || two));
        let (rest, one) = a.overflowing_sub(b);
        let (rest, two) = rest.overflowing_sub(flag as u128);
        assert_eq!(MoreBits::borrowing_sub(a, b, flag), (rest, one || two));
        assert_eq!(MoreBits::unbounded_shl(a, amount), a.checked_shl(amount).unwrap_or(0));
        assert_eq!(MoreBits::unbounded_shr(a, amount), a.checked_shr(amount).unwrap_or(0));
        assert_eq!(MoreBits::swap_bytes(a), a.swap_bytes());
        assert_eq!(MoreBits::reverse_bits(a), a.reverse_bits());
        assert_eq!(MoreBits::wrapping_mul(a, b), a.wrapping_mul(b));
        assert_eq!(MoreBits::leading_zeros(a), a.leading_zeros());
        assert_eq!(MoreBits::trailing_zeros(a), a.trailing_zeros());
        assert_eq!(Rotate::rotate_right(a as u32, amount), (a as u32).rotate_right(amount));
        let few = b % 5;
        assert_eq!(Division::checked_div(a, few), a.checked_div(few));
        assert_eq!(Division::checked_rem(a, b), a.checked_rem(b));
        assert_eq!(Division::checked_div(a as usize, few as usize), (a as usize).checked_div(few as usize));
        assert_eq!(Division::checked_rem(a as usize, few as usize), (a as usize).checked_rem(few as usize));
        let (least, most) = ((b as u64).min(c as u64), (b as u64).max(c as u64));
        assert_eq!(MoreSizes::clamp(a as u64, least, most), Ord::clamp(a as u64, least, most));
        assert_eq!(MoreSizes::div_ceil(a as u64, few as u64 + 1), (a as u64).div_ceil(few as u64 + 1));
        // Checks the wide product modulo 2^128 and modulo a prime.
        let (low, high) = MoreBits::carrying_mul(a, b, c);
        assert_eq!(low, a.wrapping_mul(b).wrapping_add(c));
        let prime = (1u128 << 61) - 1;
        let at = |x: u128| x % prime;
        let wrap = at(at(u128::MAX) + 1);
        assert_eq!(at(at(at(high) * wrap) + at(low)), at(at(at(a) * at(b)) + at(c)));
        let (x, y) = (a as u64, b as u64 % 5000);
        assert_eq!(NextMultiple::checked_next_multiple_of(x, y), if y == 0 { None } else { x.checked_add((y - x % y) % y) });
        assert_eq!(Multiples::is_multiple_of(x, y), if y == 0 { x == 0 } else { x % y == 0 });
    }
    let mut all = vec![1, 1, 2, 3, 3, 3, 1];
    MoreVec::dedup_by_key(&mut all, |it| *it);
    assert_eq!(all, [1, 2, 3, 1]);
    assert_eq!((MoreVec::swap_remove(&mut all, 0), all.clone()), (1, vec![1, 2, 3]));
    assert_eq!((MoreVec::swap_remove(&mut all, 2), all.clone()), (3, vec![1, 2]));
    assert_eq!(MoreOrder::then_with(Ordering::Equal, || Ordering::Less), Ordering::Less);
    let (good, bad): (Result<u8, u8>, Result<u8, u8>) = (Ok(1), Err(2));
    assert_eq!((MoreResult::or(good, bad), MoreResult::or(bad, good), MoreResult::or(bad, Err(3))), (Ok(1), Ok(1), Err(3)));
    assert_eq!((MoreResult::err(good), MoreResult::err(bad), MoreResult::unwrap(good)), (None, Some(2), 1));
    assert_eq!((MoreResult::map(good, |it| it + 1), MoreResult::map(bad, |it| it + 1)), (Ok(2), Err(2)));
    assert_eq!((MoreResult::ok(good), MoreResult::ok(bad)), (Some(1), None));
    let checks = [(good, 1), (good, 2), (bad, 2)].map(|(it, wanted)| MoreResult::is_ok_and(it, |it| it == wanted));
    assert_eq!(checks, [true, false, false]);
    assert_eq!(chunks(&[1, 2, 3, 4, 5], 2).map(|it| it.len()).collect::<Vec<_>>(), [2, 2, 1]);
    let mut queue: more::VecDeque<u8> = [7, 8].iter().copied().collect();
    assert_eq!((queue.len(), queue.pop_front(), queue.pop_front(), queue.pop_front()), (2, Some(7), Some(8), None));
    println!("more agrees");
}
