// A branchy scan of a 1 MiB array, repeated, the same as the Rattle one.
fn count_below(items: &[u8], limit: u8) -> u32 {
    items.iter().filter(|&&x| x < limit).count() as u32
}

fn main() {
    let size = 1_000_000usize;
    let mut items = vec![0u8; size];
    for (i, x) in items.iter_mut().enumerate() {
        *x = (i % 251) as u8;
    }
    let mut total = 0u32;
    for _ in 0..100 {
        total = total.wrapping_add(count_below(&items, 128));
    }
    println!("{}", total);
}
