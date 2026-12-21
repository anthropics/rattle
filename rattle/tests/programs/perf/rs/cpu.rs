// CPU kernel, the same loop as the Rattle one.
fn burn(n: u32) -> u32 {
    let mut i = 0u32;
    let mut acc = 0u32;
    while i < n {
        acc ^= i;
        i += 1;
    }
    acc
}

fn main() {
    println!("{}", burn(200_000_000));
}
