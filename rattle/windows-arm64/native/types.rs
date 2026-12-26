//! Types with their generic arguments filled in, and how they lie in memory.
//!
//! The layout has to be the one that `logic/semantics/language/src/Layout` defines. The compiler
//! computes constants, so a program's MIR already holds sizes and offsets that follow it.
use crate::mir::*;
use std::collections::HashMap;
use std::rc::Rc;

/// An index into `World::concrete`. Equal types have equal numbers.
pub type C = u32;

#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Concrete {
    Unit,
    Bool,
    RawPointer,
    NonNull,
    Int(IntTy),
    Float(Format),
    MaybeNan(Format),
    Array(C, u64),
    Simd(C, u32),
    MaybeUninit(C),
    Named(Id, Rc<[C]>),
    Const(u64),
    Witness(Id, Rc<[C]>),
}

/// Numbers that some bytes of a valid value never hold. They may run past the largest, and wrap.
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Niche {
    pub start: u64,
    pub size: u64,
    pub first: u128,
    pub count: u128,
}

impl Niche {
    fn moved(self, offset: u64) -> Niche {
        Niche { start: self.start + offset, ..self }
    }
    fn end(self) -> u64 {
        self.start + self.size
    }
}

#[derive(Debug, Default)]
pub struct Layout {
    pub size: u64,
    pub align: u64,
    pub inhabited: bool,
    pub niche: Niche,
    /// Each variant's field offsets and types. An array or a vector has none here.
    pub variants: Vec<Vec<(u64, C)>>,
    pub tag_start: u64,
    pub tag_size: u64,
    pub tags: Vec<Option<u128>>,
    pub untagged: Option<u32>,
}

type Shared = Rc<Layout>;

/// A type can nest without end, and then it has no layout.
const MAX_DEPTH: u32 = 128;

pub struct World<'a> {
    pub functions: HashMap<Id, Packed<'a>>,
    pub declared: HashMap<Id, Packed<'a>>,
    parsed: HashMap<Id, Rc<Declaration>>,
    pub concrete: Vec<Concrete>,
    numbers: HashMap<Concrete, C>,
    layouts: HashMap<C, Option<Shared>>,
    parts: HashMap<(C, u32), Option<C>>,
    depth: u32,
}

pub type Environment = Rc<[Option<C>]>;

fn power(size: u64) -> u128 {
    1u128 << (8 * size)
}

pub fn round_up(n: u64, align: u64) -> u64 {
    n.div_ceil(align) * align
}

/// The last item with the highest score.
fn last_best<T: Copy>(items: impl IntoIterator<Item = T>, score: impl Fn(T) -> u128) -> Option<T> {
    let mut best: Option<T> = None;
    for item in items {
        if best.is_none_or(|it| score(item) >= score(it)) {
            best = Some(item);
        }
    }
    best
}

fn best_niche(size: u64, niches: &[Niche]) -> Niche {
    let most = niches.iter().map(|it| it.count).max().unwrap_or(0).max(1);
    let equals: Vec<Niche> = niches.iter().copied().filter(|it| it.count >= most).collect();
    let first = last_best(equals.iter().copied(), |it| size.saturating_sub(it.start) as u128);
    let last = last_best(equals.iter().copied(), |it| it.start as u128);
    match (first, last) {
        (Some(first), Some(last)) => {
            if first.start > 0 && size.saturating_sub(first.end()) < last.start { last } else { first }
        }
        _ => Niche::default(),
    }
}

struct Case {
    index: u32,
    discriminant: i128,
    order: Vec<u32>,
    fields: Vec<Shared>,
    size: u64,
    align: u64,
    niche: Niche,
}

impl Case {
    fn has_no_values(&self) -> bool {
        self.fields.iter().any(|it| !it.inhabited)
    }
    fn is_present(&self) -> bool {
        !(self.has_no_values() && self.fields.iter().all(|it| takes_no_room(it)))
    }
    fn first_field(&self) -> Option<&Shared> {
        let order: Vec<&Shared> = if self.order.is_empty() {
            self.fields.iter().collect()
        } else {
            self.order.iter().filter_map(|it| self.fields.get(*it as usize)).collect()
        };
        order.into_iter().find(|it| !takes_no_room(it))
    }
}

fn takes_no_room(it: &Layout) -> bool {
    it.size == 0 && it.align == 1
}

/// Each field's offset by its number, and where the last one ends.
fn place(order: &[u32], start: u64, fields: &[Shared]) -> (Vec<u64>, u64) {
    let mut offsets = vec![start; fields.len()];
    let mut at = start;
    let by_number: Vec<u32> = (0..fields.len() as u32).collect();
    for &number in if order.is_empty() { &by_number } else { order } {
        let field = &fields[number as usize];
        let offset = round_up(at, field.align);
        offsets[number as usize] = offset;
        at = offset + field.size;
    }
    let end = offsets.iter().zip(fields).map(|(at, it)| at + it.size).max().unwrap_or(0);
    (offsets, end)
}

fn fits_in(size: u64, numbers: &[i128]) -> bool {
    let below_zero = numbers.iter().map(|it| (-it).max(0) as u128).max().unwrap_or(0);
    let limit = if below_zero == 0 { power(size) } else { power(size) / 2 };
    below_zero <= limit && numbers.iter().all(|it| (*it).max(0) as u128 <= limit - 1)
}

fn longest_gap(size: u64, used: &[u128]) -> Niche {
    let count = power(size);
    let steps = |from: u128, to: u128| (to + count - from - 1) % count;
    let greatest = used.iter().copied().max().unwrap_or(0);
    let gaps = used.iter().map(|&n| {
        let free = used.iter().map(|&to| steps(n, to)).min().unwrap_or(count).min(count);
        (n, free)
    });
    // The score is `free * count + steps`, which doesn't fit a `u128` for eight bytes.
    let mut best: Option<(u128, u128)> = None;
    for (n, free) in gaps {
        let is_better = best.is_none_or(|(old, most)| {
            (free, steps(n, greatest)) >= (most, steps(old, greatest))
        });
        if is_better {
            best = Some((n, free));
        }
    }
    let (first, free) = match best {
        Some((n, free)) => ((n + 1) % count, free),
        None => (1, count - 1),
    };
    Niche { start: 0, size, first, count: free }
}

fn takes_the_end(gap: Niche, wanted: u128) -> bool {
    let count = power(gap.size);
    let end = gap.first + gap.count;
    let first_valid = end % count;
    let last_valid = (gap.first + count - 1) % count;
    let from_zero = |n: u128| (n % count).min(count - n % count);
    let is_like_bool = first_valid == 0 && last_valid == 1;
    if wanted == 1 && !is_like_bool {
        return from_zero(end.saturating_sub(1)) <= from_zero(gap.first);
    }
    first_valid <= last_valid
        && if first_valid + last_valid < count {
            wanted <= first_valid
        } else {
            count < last_valid + wanted
        }
}

struct Plan {
    size: u64,
    align: u64,
    starts: Vec<u64>,
    tag_start: u64,
    tag_size: u64,
    tags: Vec<Option<u128>>,
    untagged: Option<u32>,
    niche: Niche,
}

fn cases_align(cases: &[Case]) -> u64 {
    cases.iter().map(|it| it.align).max().unwrap_or(1).max(1)
}

fn with_no_tag(cases: &[Case]) -> Plan {
    let align = cases_align(cases);
    let only = cases.iter().find(|it| it.is_present());
    Plan {
        size: round_up(cases.iter().map(|it| it.size).max().unwrap_or(0), align),
        align,
        starts: vec![0; cases.len()],
        tag_start: 0,
        tag_size: 0,
        tags: vec![None; cases.len()],
        untagged: only.map(|it| it.index),
        niche: only.map(|it| it.niche).unwrap_or_default(),
    }
}

fn with_tag_in_front(cases: &[Case], size: u64) -> Plan {
    let align = size.min(16).max(cases_align(cases));
    let number = |it: i128| it.rem_euclid(power(size) as i128) as u128;
    let last = cases.iter().map(|it| place(&it.order, size, &it.fields).1).max().unwrap_or(0);
    let used: Vec<u128> =
        cases.iter().filter(|it| !it.has_no_values()).map(|it| number(it.discriminant)).collect();
    Plan {
        size: round_up(size.max(last), align),
        align,
        starts: vec![size; cases.len()],
        tag_start: 0,
        tag_size: size,
        tags: cases
            .iter()
            .map(|it| (!it.has_no_values()).then(|| number(it.discriminant)))
            .collect(),
        untagged: None,
        niche: longest_gap(size, &used),
    }
}

fn with_tag_in_niche(cases: &[Case]) -> Option<Plan> {
    let host = last_best(cases.iter(), |it| it.size as u128)?;
    let gap = host.niche;
    let is_host = |it: &Case| it.index == host.index;
    let guests = || cases.iter().filter(|it| it.is_present() && !is_host(it)).map(|it| it.index);
    let lowest = guests().min().unwrap_or(cases.len() as u32).min(cases.len() as u32);
    let count = (guests().max().unwrap_or(0) + 1).saturating_sub(lowest);
    if count as u128 > gap.count {
        return None;
    }
    let left = gap.count - count as u128;
    let at_end = takes_the_end(gap, count as u128);
    let first_tag = gap.first + if at_end { left } else { 0 };
    let align = cases_align(cases);
    let size = round_up(host.size, align);
    let starts: Vec<u64> = cases
        .iter()
        .map(|it| {
            if is_host(it) || it.size <= gap.start { 0 } else { round_up(gap.end(), it.align) }
        })
        .collect();
    if cases.iter().zip(&starts).any(|(it, start)| start + it.size > size) {
        return None;
    }
    Some(Plan {
        size,
        align,
        starts,
        tag_start: gap.start,
        tag_size: gap.size,
        tags: cases
            .iter()
            .map(|it| {
                let is_tagged = (lowest..lowest + count).contains(&it.index) && !is_host(it);
                is_tagged.then(|| (first_tag + (it.index - lowest) as u128) % power(gap.size))
            })
            .collect(),
        untagged: Some(host.index),
        niche: Niche { first: gap.first + if at_end { 0 } else { count as u128 }, count: left, ..gap },
    })
}

fn best_plan(cases: &[Case]) -> Plan {
    if cases.iter().filter(|it| it.is_present()).count() <= 1 {
        return with_no_tag(cases);
    }
    let discriminants: Vec<i128> =
        cases.iter().filter(|it| !it.has_no_values()).map(|it| it.discriminant).collect();
    let room =
        cases.iter().map(|it| it.first_field().map_or(32, |it| it.align)).min().unwrap_or(32).min(32);
    let narrowest =
        [1, 2, 4].into_iter().find(|it| fits_in(*it, &discriminants)).unwrap_or(8);
    let size = if room <= 16 { narrowest.max(room.min(8)) } else { narrowest };
    let plain = with_tag_in_front(cases, size);
    match with_tag_in_niche(cases) {
        Some(it)
            if it.size < plain.size
                || it.size == plain.size && plain.niche.count < it.niche.count =>
        {
            it
        }
        _ => plain,
    }
}

fn arrange(repr: &Repr, variants: &[Vec<(Shared, C)>]) -> Option<Layout> {
    let mut cases = Vec::new();
    for (index, fields) in variants.iter().enumerate() {
        let order = repr.orders.get(index).cloned().unwrap_or_default();
        if !order.is_empty() && order.len() != fields.len() {
            return None;
        }
        let fields: Vec<Shared> = fields.iter().map(|it| it.0.clone()).collect();
        let (offsets, end) = place(&order, 0, &fields);
        let align = fields.iter().map(|it| it.align).max().unwrap_or(1).max(repr.align).max(1);
        let size = round_up(end, align);
        let niches: Vec<Niche> =
            offsets.iter().zip(&fields).map(|(at, it)| it.niche.moved(*at)).collect();
        cases.push(Case {
            index: index as u32,
            discriminant: repr.discriminants.get(index).map_or(index as i128, |it| *it as i128),
            order,
            size,
            align,
            niche: best_niche(size, &niches),
            fields,
        });
    }
    let plan = match repr.tag {
        Some(ty) => with_tag_in_front(&cases, width(ty) as u64 / 8),
        None => best_plan(&cases),
    };
    Some(Layout {
        size: plan.size,
        align: plan.align,
        inhabited: !cases.iter().all(|it| it.has_no_values()),
        niche: plan.niche,
        variants: cases
            .iter()
            .zip(variants)
            .map(|(case, types)| {
                let offsets = place(&case.order, plan.starts[case.index as usize], &case.fields).0;
                offsets.into_iter().zip(types.iter().map(|it| it.1)).collect()
            })
            .collect(),
        tag_start: plan.tag_start,
        tag_size: plan.tag_size,
        tags: plan.tags,
        untagged: plan.untagged,
    })
}

pub fn width(ty: IntTy) -> u32 {
    match ty {
        IntTy::U8 | IntTy::I8 => 8,
        IntTy::U16 | IntTy::I16 => 16,
        IntTy::U32 | IntTy::I32 => 32,
        IntTy::U64 | IntTy::I64 => 64,
        IntTy::U128 | IntTy::I128 => 128,
    }
}

pub fn is_signed(ty: IntTy) -> bool {
    matches!(ty, IntTy::I8 | IntTy::I16 | IntTy::I32 | IntTy::I64 | IntTy::I128)
}

fn scalar(size: u64, niche: Niche) -> Layout {
    Layout { size, align: size.max(1), inhabited: true, niche, untagged: Some(0), ..Layout::default() }
}

impl<'a> World<'a> {
    pub fn new(units: Units<'a>) -> World<'a> {
        // Two crates can each hold a copy of what they both use. The copies are the same.
        let mut functions = HashMap::new();
        for it in units.functions {
            functions.entry(it.id).or_insert(it);
        }
        let mut declared = HashMap::new();
        for it in units.declarations {
            declared.entry(it.id).or_insert(it);
        }
        World {
            functions,
            declared,
            parsed: HashMap::new(),
            concrete: Vec::new(),
            numbers: HashMap::new(),
            layouts: HashMap::new(),
            parts: HashMap::new(),
            depth: 0,
        }
    }

    pub fn number(&mut self, it: Concrete) -> C {
        if let Some(number) = self.numbers.get(&it) {
            return *number;
        }
        let number = self.concrete.len() as C;
        self.concrete.push(it.clone());
        self.numbers.insert(it, number);
        number
    }

    pub fn declaration(&mut self, id: Id) -> Result<Rc<Declaration>> {
        if let Some(found) = self.parsed.get(&id) {
            return Ok(found.clone());
        }
        let packed = self.declared.get(&id).ok_or_else(|| format!("no item has the id {id:#x}"))?;
        let item = packed.parse::<Declaration>()?;
        self.parsed.insert(id, item.clone());
        Ok(item)
    }

    pub fn find_impl(&mut self, id: Id) -> Result<Rc<Declaration>> {
        let found = self.declaration(id)?;
        match &*found {
            Declaration::Impl(_) => Ok(found),
            _ => Err(format!("the item {id:#x} is not an impl")),
        }
    }

    pub fn concrete_type(&mut self, environment: &[Option<C>], ty: Ty) -> Option<C> {
        let it = match ty {
            Ty::Unit => Concrete::Unit,
            Ty::Bool => Concrete::Bool,
            Ty::Usize => Concrete::Int(IntTy::U64),
            Ty::Isize => Concrete::Int(IntTy::I64),
            Ty::RawPointer => Concrete::RawPointer,
            Ty::NonNull => Concrete::NonNull,
            Ty::Int(it) => Concrete::Int(it),
            Ty::Float(it) => Concrete::Float(it),
            Ty::MaybeNan(it) => Concrete::MaybeNan(it),
            Ty::Term(index) => return *environment.get(index as usize)?,
        };
        Some(self.number(it))
    }

    fn as_const(&self, it: C) -> Option<u64> {
        match self.concrete[it as usize] {
            Concrete::Const(n) => Some(n),
            _ => None,
        }
    }

    fn arguments(environment: &[Option<C>], indices: &[TermIndex]) -> Option<Rc<[C]>> {
        indices.iter().map(|it| environment.get(*it as usize).copied().flatten()).collect()
    }

    fn concrete_term(&mut self, earlier: &[Option<C>], term: &Term) -> Result<Option<C>> {
        let at = |index: TermIndex| earlier.get(index as usize).copied().flatten();
        let it = match term {
            Term::Type(ty) => return Ok(self.concrete_type(earlier, *ty)),
            Term::FixedArray(ty, n) => self.concrete_type(earlier, *ty).map(|it| Concrete::Array(it, *n)),
            Term::FixedSimd(ty, n) => self.concrete_type(earlier, *ty).map(|it| Concrete::Simd(it, *n)),
            Term::MaybeUninit(ty) => self.concrete_type(earlier, *ty).map(Concrete::MaybeUninit),
            Term::Named(id, args) => {
                Self::arguments(earlier, args).map(|args| Concrete::Named(*id, args))
            }
            Term::Const(n) => Some(Concrete::Const(*n)),
            Term::Array(element, count) => match (at(*element), at(*count)) {
                (Some(ty), Some(n)) => self.as_const(n).map(|n| Concrete::Array(ty, n)),
                _ => None,
            },
            Term::Simd(lane, count) => match (at(*lane), at(*count)) {
                (Some(ty), Some(n)) => self.as_const(n).map(|n| Concrete::Simd(ty, n as u32)),
                _ => None,
            },
            Term::Impl(id, args) => {
                Self::arguments(earlier, args).map(|args| Concrete::Witness(*id, args))
            }
            Term::Part(witness, index) => {
                return match at(*witness) {
                    Some(witness) => self.part(witness, *index),
                    None => Ok(None),
                };
            }
            Term::Apply(witness, args) => match (at(*witness), Self::arguments(earlier, args)) {
                (Some(witness), Some(more)) => match self.concrete[witness as usize].clone() {
                    Concrete::Witness(id, own) => {
                        Some(Concrete::Witness(id, own.iter().chain(more.iter()).copied().collect()))
                    }
                    _ => None,
                },
                _ => None,
            },
        };
        Ok(it.map(|it| self.number(it)))
    }

    pub fn add_terms(&mut self, environment: &mut Vec<Option<C>>, terms: &[Term]) -> Result<()> {
        for term in terms {
            let value = self.concrete_term(environment, term)?;
            environment.push(value);
        }
        Ok(())
    }

    pub fn instantiate(&mut self, generics: &Generics, args: &[C]) -> Result<Option<Environment>> {
        if args.len() != generics.parameter_count as usize {
            return Ok(None);
        }
        let mut environment: Vec<Option<C>> = args.iter().copied().map(Some).collect();
        self.add_terms(&mut environment, &generics.terms)?;
        Ok(Some(environment.into()))
    }

    /// A witness's `Self`, associated type or supertrait.
    pub fn part(&mut self, witness: C, index: u32) -> Result<Option<C>> {
        if let Some(found) = self.parts.get(&(witness, index)) {
            return Ok(*found);
        }
        if self.depth >= MAX_DEPTH {
            return Ok(None);
        }
        let Concrete::Witness(id, args) = self.concrete[witness as usize].clone() else {
            return Ok(None);
        };
        self.depth += 1;
        let found = self.part_in(id, &args, index);
        self.depth -= 1;
        let found = found?;
        self.parts.insert((witness, index), found);
        Ok(found)
    }

    fn part_in(&mut self, id: Id, args: &[C], index: u32) -> Result<Option<C>> {
        let declaration = self.find_impl(id)?;
        let Declaration::Impl(it) = &*declaration else { unreachable!() };
        let Some(environment) = self.instantiate(&it.generics, args)? else { return Ok(None) };
        let Some(part) = it.parts.get(index as usize) else { return Ok(None) };
        Ok(environment[*part as usize])
    }

    /// A witness's method, with the generic arguments that the impl gives it.
    pub fn method(&mut self, witness: C, trait_id: Id, index: u32) -> Result<Option<(Id, Vec<C>)>> {
        let Concrete::Witness(id, args) = self.concrete[witness as usize].clone() else {
            return Err("a method is called on a type".into());
        };
        let declaration = self.find_impl(id)?;
        let Declaration::Impl(it) = &*declaration else { unreachable!() };
        if it.trait_id != trait_id {
            return Err(format!("the impl {id:#x} has another trait"));
        }
        let Some(environment) = self.instantiate(&it.generics, &args)? else { return Ok(None) };
        let method = it.methods.get(index as usize).ok_or("an impl lacks a method")?;
        Ok(Self::arguments(&environment, &method.arguments)
            .map(|args| (method.function, args.to_vec())))
    }

    pub fn trait_of(&mut self, witness: C) -> Result<Id> {
        let Concrete::Witness(id, _) = self.concrete[witness as usize] else {
            return Err("a type has no trait".into());
        };
        let declaration = self.find_impl(id)?;
        let Declaration::Impl(it) = &*declaration else { unreachable!() };
        Ok(it.trait_id)
    }

    /// The type of each array element or vector lane, and their number.
    pub fn elements(&self, ty: C) -> Option<(C, u64)> {
        match self.concrete[ty as usize] {
            Concrete::Array(element, count) => Some((element, count)),
            Concrete::Simd(lane, count) => Some((lane, count as u64)),
            _ => None,
        }
    }

    pub fn layout(&mut self, ty: C) -> Result<Option<Shared>> {
        if let Some(found) = self.layouts.get(&ty) {
            return Ok(found.clone());
        }
        if self.depth >= MAX_DEPTH {
            return Ok(None);
        }
        self.depth += 1;
        let made = self.make_layout(ty);
        self.depth -= 1;
        let made = made?.filter(|it| it.size <= i64::MAX as u64).map(Rc::new);
        self.layouts.insert(ty, made.clone());
        Ok(made)
    }

    fn make_layout(&mut self, ty: C) -> Result<Option<Layout>> {
        let pointer = |count| scalar(8, Niche { start: 0, size: 8, first: 0, count });
        Ok(Some(match self.concrete[ty as usize].clone() {
            Concrete::Unit => scalar(0, Niche::default()),
            Concrete::Bool => scalar(1, Niche { start: 0, size: 1, first: 2, count: 254 }),
            Concrete::RawPointer => pointer(0),
            Concrete::NonNull => pointer(1),
            Concrete::Int(it) => scalar(width(it) as u64 / 8, Niche::default()),
            Concrete::Float(it) | Concrete::MaybeNan(it) => {
                scalar(if it == Format::Binary32 { 4 } else { 8 }, Niche::default())
            }
            Concrete::Array(element, count) => {
                let Some(inner) = self.layout(element)? else { return Ok(None) };
                let Some(size) = inner.size.checked_mul(count) else { return Ok(None) };
                Layout {
                    size,
                    align: inner.align,
                    inhabited: count == 0 || inner.inhabited,
                    niche: if count == 0 { Niche::default() } else { inner.niche },
                    untagged: Some(0),
                    ..Layout::default()
                }
            }
            Concrete::Simd(lane, count) => {
                let Some(inner) = self.layout(lane)? else { return Ok(None) };
                let size = inner.size * count as u64;
                if !count.is_power_of_two() || inner.size == 0 {
                    return Ok(None);
                }
                let niche = inner.niche;
                Layout {
                    size, align: size, inhabited: true, niche, untagged: Some(0), ..Layout::default()
                }
            }
            Concrete::MaybeUninit(ty) => {
                let Some(inner) = self.layout(ty)? else { return Ok(None) };
                Layout {
                    size: inner.size,
                    align: inner.align,
                    inhabited: true,
                    untagged: Some(0),
                    ..Layout::default()
                }
            }
            Concrete::Const(_) | Concrete::Witness(..) => return Ok(None),
            Concrete::Named(id, args) => {
                let declaration = self.declaration(id)?;
                let Declaration::Type(it) = &*declaration else {
                    return Err(format!("the item {id:#x} is not a type"));
                };
                let Some(environment) = self.instantiate(&it.generics, &args)? else {
                    return Ok(None);
                };
                let mut variants = Vec::new();
                for fields in &it.variants {
                    let mut types = Vec::new();
                    for field in fields {
                        let Some(ty) = self.concrete_type(&environment, *field) else {
                            return Ok(None);
                        };
                        let Some(layout) = self.layout(ty)? else { return Ok(None) };
                        types.push((layout, ty));
                    }
                    variants.push(types);
                }
                let Some(mut layout) = arrange(&it.repr, &variants) else { return Ok(None) };
                if let Some((first, last)) = it.repr.valid {
                    let count = power(layout.size);
                    let past = (last as u128 + 1).min(count);
                    layout.niche = Niche {
                        start: 0,
                        size: layout.size,
                        first: past % count,
                        count: count - (past - first as u128),
                    };
                }
                if it.hides_niche {
                    layout.niche = Niche::default();
                }
                layout
            }
        }))
    }

    /// For messages.
    pub fn describe(&self, ty: C) -> String {
        let list = |args: &[C]| -> String {
            if args.is_empty() {
                return String::new();
            }
            let args: Vec<String> = args.iter().map(|it| self.describe(*it)).collect();
            format!("<{}>", args.join(", "))
        };
        match &self.concrete[ty as usize] {
            Concrete::Array(element, count) => format!("[{}; {count}]", self.describe(*element)),
            Concrete::Simd(lane, count) => format!("simd[{}; {count}]", self.describe(*lane)),
            Concrete::MaybeUninit(inner) => format!("maybe_uninit<{}>", self.describe(*inner)),
            Concrete::Const(n) => n.to_string(),
            Concrete::Named(id, args) | Concrete::Witness(id, args) => {
                let name = self.declared.get(id).map_or("?", |it| it.name);
                format!("{name}{}", list(args))
            }
            other => format!("{other:?}").to_lowercase(),
        }
    }
}
