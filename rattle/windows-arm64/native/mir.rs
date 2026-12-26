//! Reads the packed MIR that `compiler/mir` writes, and the units around it.
//!
//! A struct is its fields in order, and an enum has its variant's number first. The numbers here
//! have to follow the order of declaration in `compiler/mir/src`.
use std::rc::Rc;

pub type Id = u64;
pub type Result<T> = std::result::Result<T, String>;

pub struct Reader<'a> {
    pub bytes: &'a [u8],
}

impl<'a> Reader<'a> {
    pub fn take(&mut self, count: usize) -> Result<&'a [u8]> {
        if self.bytes.len() < count {
            return Err("the MIR ends early".into());
        }
        let (first, rest) = self.bytes.split_at(count);
        self.bytes = rest;
        Ok(first)
    }
    pub fn byte(&mut self) -> Result<u8> {
        Ok(self.take(1)?[0])
    }
    pub fn u32(&mut self) -> Result<u32> {
        Ok(u32::from_le_bytes(self.take(4)?.try_into().unwrap()))
    }
    pub fn u64(&mut self) -> Result<u64> {
        Ok(u64::from_le_bytes(self.take(8)?.try_into().unwrap()))
    }
    /// A small number is one byte, both in packed MIR and in the lengths of the files around it.
    pub fn short(&mut self) -> Result<u32> {
        match self.byte()? {
            255 => self.u32(),
            small => Ok(small as u32),
        }
    }
    fn counted(&mut self) -> Result<&'a [u8]> {
        let count = self.u32()? as usize;
        self.take(count)
    }
    /// A count and the bytes of the elements. A count of zero can still have bytes.
    fn raw(&mut self) -> Result<(u32, Reader<'a>)> {
        match self.short()? {
            0 => Ok((0, Reader { bytes: &[] })),
            next => Ok((next - 1, Reader { bytes: self.counted()? })),
        }
    }
    pub fn list<T: Read>(&mut self) -> Result<Vec<T>> {
        let (count, mut inner) = self.raw()?;
        let mut items = Vec::with_capacity(count as usize);
        for _ in 0..count {
            items.push(T::read(&mut inner)?);
        }
        if !inner.bytes.is_empty() {
            return Err("a list has bytes after its last element".into());
        }
        Ok(items)
    }
}

pub trait Read: Sized {
    fn read(input: &mut Reader<'_>) -> Result<Self>;
}

impl Read for bool {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        Ok(input.byte()? != 0)
    }
}
impl Read for u32 {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        input.short()
    }
}
impl Read for u64 {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        input.u64()
    }
}
impl Read for u128 {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        Ok(match input.byte()? {
            0 => input.short()? as u128,
            1 => input.u64()? as u128,
            2 => {
                let low = input.u64()? as u128;
                low | (input.u64()? as u128) << 64
            }
            other => return Err(format!("a wide number has the tag {other}")),
        })
    }
}
impl Read for i64 {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        let is_negative = bool::read(input)?;
        let distance = input.u64()? as i64;
        Ok(if is_negative { -1 - distance } else { distance })
    }
}
impl<T: Read> Read for Option<T> {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        Ok(match input.byte()? {
            0 => None,
            _ => Some(T::read(input)?),
        })
    }
}
impl<A: Read, B: Read> Read for (A, B) {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        Ok((A::read(input)?, B::read(input)?))
    }
}
impl<T: Read> Read for Vec<T> {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        input.list()
    }
}

macro_rules! packed {
    ($($(#[$meta:meta])* enum $name:ident { $($variant:ident $(($($ty:ty),+))?,)+ })+) => {$(
        $(#[$meta])*
        // The format has some fields that this program has no use for.
        #[allow(dead_code)]
        pub enum $name { $($variant $(($($ty),+))?),+ }
        impl Read for $name {
            #[allow(unused_assignments, unused_mut)]
            fn read(input: &mut Reader<'_>) -> Result<Self> {
                let tag = input.byte()?;
                let mut number = 0u8;
                $(
                    if tag == number {
                        return Ok($name::$variant $(($(<$ty as Read>::read(input)?),+))?);
                    }
                    number += 1;
                )+
                Err(format!("{} has no variant {tag}", stringify!($name)))
            }
        }
    )+};
}

macro_rules! packed_struct {
    ($($(#[$meta:meta])* struct $name:ident { $($field:ident: $ty:ty,)+ })+) => {$(
        $(#[$meta])*
        pub struct $name { $(pub $field: $ty),+ }
        impl Read for $name {
            fn read(input: &mut Reader<'_>) -> Result<Self> {
                Ok($name { $($field: <$ty as Read>::read(input)?),+ })
            }
        }
    )+};
}

pub type Local = u32;
pub type TermIndex = u32;
pub type Body = Vec<Statement>;

packed! {
    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum IntTy { U8, U16, U32, U64, U128, I8, I16, I32, I64, I128, }

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum Format { Binary32, Binary64, }

    #[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
    enum Ty {
        Unit, Bool, Usize, Isize, RawPointer, NonNull,
        Int(IntTy), Float(Format), MaybeNan(Format), Term(TermIndex),
    }

    #[derive(Clone, Debug)]
    enum Term {
        Type(Ty), FixedArray(Ty, u64), FixedSimd(Ty, u32), MaybeUninit(Ty),
        Named(Id, Vec<TermIndex>), Const(u64), Array(TermIndex, TermIndex),
        Simd(TermIndex, TermIndex), Impl(Id, Vec<TermIndex>), Part(TermIndex, u32),
        Apply(TermIndex, Vec<TermIndex>),
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Mode { Strict, Wrapping, Saturating, AnyNan, }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Rounding { TowardZero, TowardNegative, TowardPositive, TiesAway, TiesEven, }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum UnaryOp {
        Neg, Not, Abs(Mode), LeadingZeros, TrailingZeros, CountOnes, SwapBytes, ReverseBits,
        IsNan, Canonical, Sqrt(Mode), ToWhole(Mode, Rounding),
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum BinaryOp {
        Add(Mode), Sub(Mode), Mul(Mode), Div(Mode), Rem(Mode), Min(Mode), Max(Mode),
        Minimum(Mode), Maximum(Mode), CopySign, BitAnd, BitOr, BitXor, BitNand, Shl(Mode),
        Shr(Mode), RotateLeft, RotateRight, BitDeposit, BitExtract, CarrylessMul,
        Eq, Ne, Lt, Le, Gt, Ge, ThreeWay,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum WideOp {
        OverflowingAdd, OverflowingSub, OverflowingMul, WideningMul, WideningCarrylessMul,
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum BulkOp { CopyBytes, CopyNonoverlapping, FillBytes, CompareBytes, }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum Ordering { AcquireRelease, SeqCst, }

    #[derive(Clone, Debug)]
    enum Intrinsic {
        Wide(WideOp, Ty), FunnelShl, FunnelShr, Select(Ty), Repeat(Ty), BlackBox(Ty),
        Transmute(Ty, Ty), Prefetch, SpinLoop, Offset, Distance, Addr, WithAddr,
        ExposeProvenance, WithExposedProvenance, MapPages, UnmapPages,
        AtomicLoad(Ordering, Ty), AtomicStore(Ordering, Ty), Swap(Ordering, Ty),
        CompareExchange(Ordering, Ty), Fetch(BinaryOp, Ordering, Ty), Fence, Spawn, Wait, Wake,
        SystemCall(CallName), RemapPages,
    }

    #[derive(Clone, Copy, Debug)]
    enum Operand { Copy(Local), Constant(Ty, u64), WideConstant(Ty, u128), }

    #[derive(Clone, Copy, Debug)]
    enum Projection { Field(u32, u32), Element(Operand), Further(Operand), Unaligned, }

    #[derive(Clone, Copy, Debug)]
    enum GenericArg { Known(TermIndex), FromTable(Operand), TablePart(Operand, u32), }

    #[derive(Clone, Debug)]
    enum FunctionRef {
        Function(Id, Vec<GenericArg>), Method(GenericArg, Id, u32, Vec<GenericArg>),
        Indirect(Operand), IndirectC(Operand),
    }

    #[derive(Clone, Debug)]
    enum Rvalue {
        Operand(Operand), Unary(UnaryOp, Ty, Operand), Binary(BinaryOp, Ty, Operand, Operand),
        MulAdd(Mode, Ty, Operand, Operand, Operand), Cast(Ty, Ty, Operand),
        TruncatingCast(Ty, Ty, Operand), SaturatingCast(Ty, Ty, Operand),
        BitCast(Ty, Ty, Operand), RoundingCast(Mode, Ty, Ty, Operand),
        ChooseBits(Format, Operand), Construct(Ty, u32, Vec<Operand>),
        Extract(Operand, u32, u32), VariantOf(Operand), Load(Place), AddressOf(Place),
        VariantAt(Place), SizeOf(Ty), AlignOf(Ty), SizeFrom(GenericArg), AlignFrom(GenericArg),
        ConstValue(TermIndex), IsSame(GenericArg, GenericArg), FunctionPointer(FunctionRef),
        CFunctionPointer(Id), TablePointer(TermIndex), StaticPointer(Id),
        ThreadLocalPointer(Id), Intrinsic(Intrinsic, Vec<Operand>),
    }

    #[derive(Clone, Copy, Debug)]
    enum Mask { TrueLanes(Operand), TopBits(Operand), SetBits(Operand), FirstLanes(Operand), }

    #[derive(Clone, Debug)]
    enum VectorOp {
        EachLane(Rvalue), AllOnesIf(Rvalue), LaneIndices, Select(Mask, Operand, Operand),
        Fold(BinaryOp, Operand, Operand), GetLane(Operand, Operand),
        SetLane(Operand, Operand, Operand), Shuffle(Operand, Operand, Vec<u32>),
        ShuffleBy(Operand, Operand, Operand), Swizzle(Option<u32>, Operand, Operand),
        ToBools(Mask), ToBitmask(Operand), FromArray(Operand), ToArray(Operand),
        Reinterpret(Operand), MaskedLoad(Mask, Operand, Operand), Gather(Mask, Operand, Operand),
        MaskedStore(Mask, Operand, Operand), Scatter(Mask, Operand, Operand),
        Sha256Rounds(Operand, Operand), Sha256Schedule(Operand),
    }

    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    enum AbortKind { UserAbort, StackOverflow, HeapOverflow, TypeOverflow, TableOverflow, }

    #[derive(Clone, Debug)]
    enum Statement {
        Assign(Local, Rvalue), Store(Place, Operand), Vector(Local, VectorOp),
        Bulk(Local, BulkOp, Vec<Operand>), Call(Local, FunctionRef, Vec<Operand>),
        ReadConstant(Local, GenericArg, Id, u32), WithStorage(Local, Ty, Body),
        WithWitness(Operand, Id, Vec<Term>, Vec<Ty>, Body), Cond(Operand, Body, Body),
        Switch(Operand, Vec<Arm>, Body), Block(Body), Loop(Body), Exit(u32), Return(Operand),
        Label(u32), Abort(AbortKind), Unreachable,
    }

    #[derive(Clone, Debug)]
    enum Entry { Start, Resume(Place, Local, u32), }

    #[derive(Clone, Debug)]
    enum ImplConstant { InStatic(Id), Forwarded(TermIndex, Id, u32), ConstParameter(TermIndex), }

    #[derive(Clone, Debug)]
    enum Constant {
        Scalar(Ty, u128), Aggregate(Ty, u32, Constants), Function(Id, Vec<TermIndex>),
        Table(TermIndex), Static(Id, u64), Repeat(Ty, u64, Repeated),
    }

    #[derive(Clone, Debug)]
    enum Declaration { Type(TypeDefinition), Impl(Impl), ThreadLocal(ThreadLocal), Static(Static), }
}

packed_struct! {
    #[derive(Clone, Debug)]
    struct Place { pointer: Operand, ty: Ty, projections: Vec<Projection>, }
    #[derive(Clone, Debug)]
    struct Arm { keys: Vec<u128>, body: Body, }
    #[derive(Clone, Debug)]
    struct Generics { parameter_count: u32, terms: Vec<Term>, }
    #[derive(Clone, Debug)]
    struct Function {
        generics: Generics, parameters: Vec<Ty>, result: Ty, variables: Vec<Ty>, entry: Entry,
        body: Body,
    }
    #[derive(Clone, Debug)]
    struct Repr {
        orders: Vec<Vec<u32>>, discriminants: Vec<i64>, tag: Option<IntTy>, align: u64,
        valid: Option<(u64, u64)>,
    }
    #[derive(Clone, Debug)]
    struct TypeDefinition {
        generics: Generics, variants: Vec<Vec<Ty>>, repr: Repr, hides_niche: bool,
    }
    #[derive(Clone, Debug)]
    struct Method { function: Id, arguments: Vec<TermIndex>, }
    #[derive(Clone, Debug)]
    struct Impl {
        trait_id: Id, generics: Generics, parts: Vec<TermIndex>, constants: Vec<ImplConstant>,
        methods: Vec<Method>,
    }
    #[derive(Clone, Debug)]
    struct ThreadLocal { terms: Vec<Term>, ty: Ty, }
    #[derive(Clone, Debug)]
    struct Static { _id: Id, terms: Vec<Term>, ty: Ty, initial: Constant, writable: bool, }
}

/// As `ItemId::root` and `ItemId::child` in `compiler/base`, which hash the path with FNV-1a.
pub fn path_id(names: &[&str]) -> Id {
    let mut hash = 0xcbf2_9ce4_8422_2325u64;
    for name in names {
        for byte in name.bytes().chain([0xff]) {
            hash = (hash ^ byte as u64).wrapping_mul(0x100_0000_01b3);
        }
    }
    hash
}

/// A system call's name, which is a library, a `!` and a function for one of Windows.
#[derive(Clone, Debug)]
pub struct CallName(pub String);
impl Read for CallName {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        let name = std::str::from_utf8(input.counted()?).map_err(|error| error.to_string())?;
        let (library, function) = name.split_once('!').unwrap_or(("system", name));
        if library.is_empty()
            || !library.bytes().all(|it| it.is_ascii_alphanumeric() || b"-_.".contains(&it))
            || function.is_empty()
            || !function.bytes().all(|it| it.is_ascii_alphanumeric() || b"_:".contains(&it))
        {
            return Err(format!("`{name}` is not a system call"));
        }
        Ok(CallName(name.into()))
    }
}

#[derive(Clone, Debug)]
pub enum Constants {
    /// Each byte is a `u8`.
    Bytes(Vec<u8>),
    Fields(Vec<Constant>),
}
impl Read for Constants {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        let (count, mut inner) = input.raw()?;
        if count == 0 {
            return Ok(Constants::Bytes(inner.bytes.to_vec()));
        }
        let mut fields = Vec::with_capacity(count as usize);
        for _ in 0..count {
            fields.push(Constant::read(&mut inner)?);
        }
        if !inner.bytes.is_empty() {
            return Err("a constant has bytes after its last field".into());
        }
        Ok(Constants::Fields(fields))
    }
}

/// The one element that a `Repeat` repeats.
#[derive(Clone, Debug)]
pub struct Repeated(pub Box<Constant>);
impl Read for Repeated {
    fn read(input: &mut Reader<'_>) -> Result<Self> {
        match <Vec<Constant>>::read(input)?.pop() {
            Some(element) => Ok(Repeated(Box::new(element))),
            None => Err("a repeated constant has no element".into()),
        }
    }
}

/// An item as it lies in a file. A function is parsed only when the program needs it.
pub struct Packed<'a> {
    pub id: Id,
    pub name: &'a str,
    pub bytes: &'a [u8],
}

impl<'a> Packed<'a> {
    pub fn parse<T: Read>(&self) -> Result<Rc<T>> {
        let mut input = Reader { bytes: self.bytes };
        let item = T::read(&mut input).map_err(|error| format!("`{}`: {error}", self.name))?;
        if !input.bytes.is_empty() {
            return Err(format!("`{}` has {} bytes too many", self.name, input.bytes.len()));
        }
        Ok(Rc::new(item))
    }
}

#[derive(Default)]
pub struct Units<'a> {
    pub functions: Vec<Packed<'a>>,
    pub declarations: Vec<Packed<'a>>,
}

impl<'a> Units<'a> {
    /// Adds a program of `rattle-compile`, which has only closed functions and no names.
    fn add_program(&mut self, mut input: Reader<'a>) -> Result<()> {
        let end = input.bytes.len().checked_sub(8).ok_or("a program has no checksum")?;
        input.bytes = &input.bytes[..end];
        input.u64()?;
        for _ in 0..input.short()? {
            self.functions.push(Packed { id: input.u64()?, name: "function", bytes: input.counted()? });
        }
        if input.bytes.is_empty() { Ok(()) } else { Err("a program has bytes after its last function".into()) }
    }

    /// Adds a file of units. Before each is its length, and at its end is a checksum.
    pub fn add_file(&mut self, bytes: &'a [u8]) -> Result<()> {
        let mut input = Reader { bytes };
        if bytes.starts_with(b"\x01IMR\0\0\0\0") {
            input.take(8)?;
            return self.add_program(input);
        }
        while !input.bytes.is_empty() {
            let count = input.u64()? as usize;
            let unit = input.take(count)?;
            let payload = unit.len().checked_sub(8).ok_or("a unit has no checksum")?;
            let mut unit = Reader { bytes: &unit[..payload] };
            read_items(&mut unit, &mut self.functions)?;
            read_items(&mut unit, &mut self.declarations)?;
            if !unit.bytes.is_empty() {
                return Err("a unit has bytes after its last item".into());
            }
        }
        Ok(())
    }
}

fn read_items<'a>(input: &mut Reader<'a>, out: &mut Vec<Packed<'a>>) -> Result<()> {
    for _ in 0..input.short()? {
        let id = input.u64()?;
        let length = input.short()? as usize;
        let name = std::str::from_utf8(input.take(length)?).map_err(|error| error.to_string())?;
        out.push(Packed { id, name, bytes: input.counted()? });
    }
    Ok(())
}
