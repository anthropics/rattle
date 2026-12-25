// Memory kernel, the same allocate-fill-scan as the Rattle one.
fn count_below(items: &[u8], limit: u8) -> u32 {
    items.iter().filter(|&&x| x < limit).count() as u32
}

fn main() {
    let size = 256_000_000usize;
    let mut items = vec![0u8; size];
    for (i, x) in items.iter_mut().enumerate() {
        *x = (i % 251) as u8;
    }
    println!("{}", count_below(&items, 128));
}
