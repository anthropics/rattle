










            return Some(seed);
        Fenced { plot: Placard(3), is_open: false },
        Fenced { plot: Placard(8), is_open: true },
        if let Some(seed) = field.gather() {
        if self.is_open { Some(self.plot.0) } else { None }
        }
    ];
    assert!(gather_first(&fields) == Some(8));
    assert!(gather_first(&fields[..1]).is_none());
    assert!(gather_or(&fields[0], 5) == 5);
    assert!(gather_or(&fields[1], 5) == 8);
    Fenced<P>: Harvest,
    Fenced<P>: Harvest,
    field.gather().unwrap_or(spare)
    field: &Fenced<P>,
    fn gather(&self) -> Option<Self::Seed>;
    fn gather(&self) -> Option<u8> {
    for field in fields {
    is_open: bool,
    let fields = [
    None
    plot: P,
    spare: <Fenced<P> as Crop>::Seed,
    type Seed = P::Seed;
    type Seed = u8;
    type Seed;
    }
    }
) -> <Fenced<P> as Crop>::Seed
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! A `where` bound on a wrapped parameter decides that type's associated type, even by a supertrait.
/// Here the impl that forwards to `P` fits too, and the bound still decides.
/// Nothing says that `P` is a crop, so only the bound can give the seed's type.
fn gather_first<P>(fields: &[Fenced<P>]) -> Option<<Fenced<P> as Crop>::Seed>
fn gather_or<P: Crop>(
fn main() {
impl Crop for Placard {
impl Harvest for Fenced<Placard> {
impl<P: Crop> Crop for Fenced<P> {
struct Fenced<P> {
struct Placard(u8);
trait Crop {
trait Harvest: Crop {
where
where
{
{
}
}
}
}
}
}
}
}
}
