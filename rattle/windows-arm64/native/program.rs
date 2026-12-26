//! Collects what `main` needs, with one copy of each function for each list of generic arguments.
use crate::body::Emitter;
use crate::mir::*;
use crate::types::{C, Concrete, World};
use std::collections::{BTreeMap, BTreeSet, HashMap};
use std::fmt::Write;
use std::rc::Rc;

/// `os::windows::runtime` fills this one with where the arguments and the environment are.
pub const INPUT_BOUNDS: Id = 2001;

/// How a value travels between functions.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Class {
    Nothing,
    Scalar(&'static str),
    /// Up to 16 bytes of any type, in one or two registers.
    Small(&'static str),
    Memory,
}

impl Class {
    pub fn parameter(self) -> Option<&'static str> {
        match self {
            Class::Nothing => None,
            Class::Scalar("i1") => Some("i1 zeroext"),
            Class::Scalar(ty) | Class::Small(ty) => Some(ty),
            Class::Memory => Some("ptr"),
        }
    }
    pub fn result(self) -> &'static str {
        match self {
            Class::Nothing | Class::Memory => "void",
            Class::Scalar("i1") => "zeroext i1",
            Class::Scalar(ty) | Class::Small(ty) => ty,
        }
    }
}

/// Something outside a function that its text names.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord)]
pub enum Symbol {
    Function(usize),
    Table(C),
    Shape(C),
    Static(Id),
    ThreadLocal(Id),
}

pub struct Instance {
    pub args: Vec<C>,
    pub function: Rc<Function>,
    pub symbol: String,
    /// The result and the parameters, as they follow `declare`.
    pub head: String,
    pub text: String,
    pub globals: String,
    pub uses: BTreeSet<Symbol>,
    /// The traits whose tables this looks through, and how many it saw.
    pub traits: BTreeMap<Id, usize>,
}

pub struct Program<'a> {
    pub world: World<'a>,
    pub instances: Vec<Instance>,
    numbers: HashMap<(Id, Vec<C>), usize>,
    parsed: HashMap<Id, Rc<Function>>,
    data: BTreeMap<Symbol, String>,
    pending: Vec<Symbol>,
    /// The witnesses that have a table, by trait.
    pub tables: HashMap<Id, Vec<C>>,
    pub problems: BTreeMap<String, usize>,
    /// The calls that Windows doesn't have, and who makes them.
    pub refused: BTreeSet<String>,
    /// The program's own `main`, which the runtime calls.
    pub main: usize,
}

fn quoted(name: &str) -> String {
    let mut out = String::new();
    for byte in name.bytes().take(200) {
        match byte {
            b'"' | b'\\' | 0..32 | 127.. => write!(out, "\\{byte:02X}").unwrap(),
            _ => out.push(byte as char),
        }
    }
    out
}

impl<'a> Program<'a> {
    pub fn new(units: Units<'a>) -> Program<'a> {
        Program {
            world: World::new(units),
            instances: Vec::new(),
            numbers: HashMap::new(),
            parsed: HashMap::new(),
            data: BTreeMap::new(),
            pending: Vec::new(),
            tables: HashMap::new(),
            problems: BTreeMap::new(),
            refused: BTreeSet::new(),
            main: 0,
        }
    }

    pub fn refuse_call(&mut self, caller: usize, name: &str) {
        // The symbol is `@"rNUMBER.NAME"`.
        let symbol = &self.instances[caller].symbol;
        let caller = symbol.split_once('.').map_or("", |(_, name)| name.trim_end_matches('"'));
        self.refused.insert(format!("{caller} calls {name}, which Windows doesn't have"));
    }

    pub fn note(&mut self, problem: String) {
        *self.problems.entry(problem).or_default() += 1;
    }

    pub fn has_function(&self, id: Id) -> bool {
        self.world.functions.contains_key(&id)
    }

    pub fn function(&mut self, id: Id) -> Result<Rc<Function>> {
        if let Some(found) = self.parsed.get(&id) {
            return Ok(found.clone());
        }
        let packed =
            self.world.functions.get(&id).ok_or_else(|| format!("no function has the id {id:#x}"))?;
        let function = packed.parse::<Function>()?;
        self.parsed.insert(id, function.clone());
        Ok(function)
    }

    pub fn class(&mut self, ty: C) -> Result<Class> {
        let scalar = match &self.world.concrete[ty as usize] {
            Concrete::Bool => Some("i1"),
            Concrete::RawPointer | Concrete::NonNull => Some("ptr"),
            Concrete::Int(it) => Some(match it {
                IntTy::U8 | IntTy::I8 => "i8",
                IntTy::U16 | IntTy::I16 => "i16",
                IntTy::U32 | IntTy::I32 => "i32",
                IntTy::U64 | IntTy::I64 => "i64",
                IntTy::U128 | IntTy::I128 => "i128",
            }),
            Concrete::Float(it) | Concrete::MaybeNan(it) => {
                Some(if *it == Format::Binary32 { "float" } else { "double" })
            }
            _ => None,
        };
        if let Some(ty) = scalar {
            return Ok(Class::Scalar(ty));
        }
        let layout = self
            .world
            .layout(ty)?
            .ok_or_else(|| format!("`{}` has no layout", self.world.describe(ty)))?;
        Ok(match layout.size {
            0 => Class::Nothing,
            1..=8 => Class::Small("i64"),
            9..=16 => Class::Small("[2 x i64]"),
            _ => Class::Memory,
        })
    }

    /// The type of a function with these parameters and this result.
    pub fn signature(&mut self, parameters: &[C], result: C) -> Result<(&'static str, String)> {
        let class = self.class(result)?;
        let mut types = Vec::new();
        if class == Class::Memory {
            types.push("ptr");
        }
        for ty in parameters {
            types.extend(self.class(*ty)?.parameter());
        }
        Ok((class.result(), types.join(", ")))
    }

    pub fn instance(&mut self, id: Id, args: Vec<C>) -> Result<usize> {
        if let Some(number) = self.numbers.get(&(id, args.clone())) {
            return Ok(*number);
        }
        let function = self.function(id)?;
        let number = self.instances.len();
        let symbol = format!("@\"r{number}.{}\"", quoted(self.world.functions[&id].name));
        let head = self.head(&function, &args, &symbol);
        self.numbers.insert((id, args.clone()), number);
        self.instances.push(Instance {
            args,
            function,
            symbol,
            head,
            text: String::new(),
            globals: String::new(),
            uses: BTreeSet::new(),
            traits: BTreeMap::new(),
        });
        self.pending.push(Symbol::Function(number));
        Ok(number)
    }

    fn head(&mut self, function: &Function, args: &[C], symbol: &str) -> String {
        let found = self.typed(function, args).and_then(|it| match it {
            Some((parameters, result)) => self.signature(&parameters, result),
            None => Err("a function's types have no value".into()),
        });
        match found {
            Ok((result, types)) => format!("dso_local {result} {symbol}({types})"),
            // Its body aborts, so nothing depends on how it is called.
            Err(_) => format!("dso_local void {symbol}()"),
        }
    }

    fn typed(&mut self, function: &Function, args: &[C]) -> Result<Option<(Vec<C>, C)>> {
        let Some(environment) = self.world.instantiate(&function.generics, args)? else {
            return Ok(None);
        };
        let mut types = Vec::new();
        for ty in &function.parameters {
            match self.world.concrete_type(&environment, *ty) {
                Some(ty) => types.push(ty),
                None => return Ok(None),
            }
        }
        Ok(self.world.concrete_type(&environment, function.result).map(|it| (types, it)))
    }

    /// Makes sure that the symbol gets a definition, and gives the pointer to it.
    pub fn refer(&mut self, symbol: Symbol) -> Result<String> {
        if let Symbol::Function(number) = symbol {
            return Ok(self.instances[number].symbol.clone());
        }
        if !self.data.contains_key(&symbol) {
            self.data.insert(symbol, String::new());
            self.pending.push(symbol);
            if let Symbol::Table(witness) = symbol {
                let trait_id = self.world.trait_of(witness)?;
                self.tables.entry(trait_id).or_default().push(witness);
            }
        }
        Ok(match symbol {
            Symbol::Function(_) => unreachable!(),
            // The methods lie after this address. Before it, the parts and the constants alternate.
            Symbol::Table(witness) => {
                format!("getelementptr (i8, ptr @t{witness}, i64 {})", 8 * self.slots_before(witness)?)
            }
            Symbol::Shape(ty) => format!("@y{ty}"),
            Symbol::Static(INPUT_BOUNDS) => "@rattle_input_bounds".into(),
            Symbol::Static(id) => format!("@s{id}"),
            Symbol::ThreadLocal(id) => format!("@l{id}"),
        })
    }

    fn slots_before(&mut self, witness: C) -> Result<usize> {
        let Concrete::Witness(id, _) = self.world.concrete[witness as usize] else {
            return Err("only a witness has a table".into());
        };
        let declaration = self.world.find_impl(id)?;
        let Declaration::Impl(it) = &*declaration else { unreachable!() };
        Ok(2 * it.parts.len().max(it.constants.len()))
    }

    /// Emits everything that the runtime's `start` and the program's `main` reach.
    pub fn run(&mut self, start: Id, main: Id) -> Result<usize> {
        self.main = self.instance(main, Vec::new())?;
        let start = self.instance(start, Vec::new())?;
        loop {
            while let Some(symbol) = self.pending.pop() {
                match symbol {
                    Symbol::Function(number) => self.emit_function(number)?,
                    _ => {
                        let mut uses = BTreeSet::new();
                        let text = self.define(symbol, &mut uses)?;
                        self.data.insert(symbol, text);
                    }
                }
            }
            // A `dyn` can hold a type whose table was found after the code that opens it.
            for number in 0..self.instances.len() {
                let it = &self.instances[number];
                let is_stale = it
                    .traits
                    .iter()
                    .any(|(id, seen)| self.tables.get(id).map_or(0, |it| it.len()) != *seen);
                if is_stale {
                    self.pending.push(Symbol::Function(number));
                }
            }
            if self.pending.is_empty() {
                return Ok(start);
            }
        }
    }

    fn emit_function(&mut self, number: usize) -> Result<()> {
        let emitted = Emitter::run(self, number)?;
        let it = &mut self.instances[number];
        it.text = emitted.text;
        it.globals = emitted.globals;
        it.uses = emitted.uses;
        it.traits = emitted.traits;
        Ok(())
    }

    fn define(&mut self, symbol: Symbol, uses: &mut BTreeSet<Symbol>) -> Result<String> {
        match symbol {
            Symbol::Function(_) => unreachable!(),
            Symbol::Table(witness) => self.define_table(witness, uses),
            Symbol::Shape(ty) => {
                let layout = self.world.layout(ty)?;
                let (size, align) = layout.map_or((0, 1), |it| (it.size, it.align));
                Ok(format!("@y{ty} = dso_local constant [2 x i64] [i64 {size}, i64 {align}]\n"))
            }
            Symbol::Static(INPUT_BOUNDS) => {
                Ok("@rattle_input_bounds = dso_local global [6 x i64] zeroinitializer\n".into())
            }
            Symbol::Static(id) => {
                let declaration = self.world.declaration(id)?;
                let Declaration::Static(it) = &*declaration else {
                    return Err(format!("the item {id:#x} is not a static"));
                };
                let mut environment = Vec::new();
                self.world.add_terms(&mut environment, &it.terms)?;
                let ty = self.world.concrete_type(&environment, it.ty).ok_or("a static has no type")?;
                let layout = self.world.layout(ty)?.ok_or("a static has no layout")?;
                let mut image = Image { bytes: vec![0; layout.size as usize], links: BTreeMap::new() };
                self.fill(&environment, &it.initial, ty, 0, &mut image)?;
                let kind = if it.writable { "global" } else { "constant" };
                let (ty, value) = image.text();
                Ok(format!("@s{id} = dso_local {kind} {ty} {value}, align {}\n", layout.align.max(1)))
            }
            Symbol::ThreadLocal(id) => {
                let declaration = self.world.declaration(id)?;
                let Declaration::ThreadLocal(it) = &*declaration else {
                    return Err(format!("the item {id:#x} is not a thread-local"));
                };
                let mut environment = Vec::new();
                self.world.add_terms(&mut environment, &it.terms)?;
                let ty = self.world.concrete_type(&environment, it.ty).ok_or("a static has no type")?;
                let layout = self.world.layout(ty)?.ok_or("a static has no layout")?;
                Ok(format!(
                    "@l{id} = dso_local thread_local global [{} x i8] zeroinitializer, align {}\n",
                    layout.size, layout.align
                ))
            }
        }
    }

    fn define_table(&mut self, witness: C, uses: &mut BTreeSet<Symbol>) -> Result<String> {
        let Concrete::Witness(id, args) = self.world.concrete[witness as usize].clone() else {
            return Err("only a witness has a table".into());
        };
        let declaration = self.world.find_impl(id)?;
        let Declaration::Impl(it) = &*declaration else { unreachable!() };
        let before = self.slots_before(witness)?;
        let mut slots = vec![String::from("null"); before + it.methods.len()];

        for index in 0..it.parts.len() {
            let Some(part) = self.world.part(witness, index as u32)? else { continue };
            let symbol = match self.world.concrete[part as usize] {
                Concrete::Const(_) => continue,
                Concrete::Witness(id, ref args) => {
                    // One that lacks arguments is a generic part, which a table can't hold.
                    let given = args.len();
                    let declaration = self.world.find_impl(id)?;
                    let Declaration::Impl(it) = &*declaration else { unreachable!() };
                    if it.generics.parameter_count as usize != given {
                        continue;
                    }
                    Symbol::Table(part)
                }
                _ => Symbol::Shape(part),
            };
            uses.insert(symbol);
            slots[before - 1 - 2 * index] = self.refer(symbol)?;
        }
        let mut text = String::new();
        for index in 0..it.constants.len() {
            slots[before - 2 - 2 * index] = match self.constant_of(witness, it.trait_id, index as u32)? {
                Held::Static(id) => {
                    uses.insert(Symbol::Static(id));
                    self.refer(Symbol::Static(id))?
                }
                Held::Number(n) => {
                    writeln!(text, "@t{witness}.{index} = private constant i64 {n}").unwrap();
                    format!("@t{witness}.{index}")
                }
            };
        }
        let environment = self.world.instantiate(&it.generics, &args)?;
        for index in 0..it.methods.len() {
            if environment.is_none() {
                break;
            }
            let Some((id, args)) = self.world.method(witness, it.trait_id, index as u32)? else {
                continue;
            };
            if !self.has_function(id) {
                self.note(format!("a table lacks the function {id:#x}"));
                continue;
            }
            if self.function(id)?.generics.parameter_count as usize == args.len() {
                let number = self.instance(id, args)?;
                uses.insert(Symbol::Function(number));
                slots[before + index] = self.instances[number].symbol.clone();
            }
        }
        let slots: Vec<String> = slots.into_iter().map(|it| format!("ptr {it}")).collect();
        let count = slots.len();
        writeln!(
            text,
            "@t{witness} = dso_local constant [{count} x ptr] [{}] ; {}",
            slots.join(", "),
            self.world.describe(witness).replace('\n', " ")
        )
        .unwrap();
        Ok(text)
    }

    pub fn constant_of(&mut self, witness: C, trait_id: Id, index: u32) -> Result<Held> {
        let Concrete::Witness(id, args) = self.world.concrete[witness as usize].clone() else {
            return Err("only a witness has constants".into());
        };
        let declaration = self.world.find_impl(id)?;
        let Declaration::Impl(it) = &*declaration else { unreachable!() };
        if it.trait_id != trait_id {
            return Err(format!("the impl {id:#x} has another trait"));
        }
        match it.constants.get(index as usize).ok_or("an impl lacks a constant")? {
            ImplConstant::InStatic(id) => Ok(Held::Static(*id)),
            ImplConstant::Forwarded(parameter, own, which) => {
                let inner = *args.get(*parameter as usize).ok_or("an impl lacks an argument")?;
                self.constant_of(inner, *own, *which)
            }
            ImplConstant::ConstParameter(parameter) => {
                match args.get(*parameter as usize).map(|it| &self.world.concrete[*it as usize]) {
                    Some(Concrete::Const(n)) => Ok(Held::Number(*n)),
                    _ => Err("a const argument is not a number".into()),
                }
            }
        }
    }

    fn fill(
        &mut self,
        environment: &[Option<C>],
        constant: &Constant,
        expected: C,
        at: usize,
        image: &mut Image,
    ) -> Result<()> {
        match constant {
            Constant::Scalar(ty, bits) => {
                let ty = self.world.concrete_type(environment, *ty).unwrap_or(expected);
                let size = self.world.layout(ty)?.ok_or("a constant has no layout")?.size as usize;
                if size <= 16 {
                    image.bytes[at..at + size].copy_from_slice(&bits.to_le_bytes()[..size]);
                } else if *bits != 0 {
                    return Err("a constant is wider than its number".into());
                }
            }
            Constant::Aggregate(ty, variant, fields) => {
                let ty = self
                    .world
                    .concrete_type(environment, *ty)
                    .ok_or("a constant has no type")?;
                let layout = self.world.layout(ty)?.ok_or("a constant has no layout")?;
                if let Some((element, _)) = self.world.elements(ty) {
                    match fields {
                        Constants::Bytes(bytes) => {
                            image.bytes[at..at + bytes.len()].copy_from_slice(bytes);
                        }
                        Constants::Fields(fields) => {
                            let size = self.world.layout(element)?.unwrap().size as usize;
                            for (index, field) in fields.iter().enumerate() {
                                self.fill(environment, field, element, at + index * size, image)?;
                            }
                        }
                    }
                    return Ok(());
                }
                let places = layout
                    .variants
                    .get(*variant as usize)
                    .ok_or("a constant has no such variant")?;
                match fields {
                    Constants::Bytes(bytes) => {
                        for (byte, (offset, _)) in bytes.iter().zip(places) {
                            image.bytes[at + *offset as usize] = *byte;
                        }
                    }
                    Constants::Fields(fields) => {
                        for (field, (offset, ty)) in fields.iter().zip(places) {
                            self.fill(environment, field, *ty, at + *offset as usize, image)?;
                        }
                    }
                }
                if let Some(Some(tag)) = layout.tags.get(*variant as usize) {
                    let (start, size) = (at + layout.tag_start as usize, layout.tag_size as usize);
                    image.bytes[start..start + size].copy_from_slice(&tag.to_le_bytes()[..size]);
                }
            }
            Constant::Repeat(ty, count, element) => {
                let ty = self.world.concrete_type(environment, *ty).ok_or("a constant has no type")?;
                let size = self.world.layout(ty)?.ok_or("a constant has no layout")?.size as usize;
                let (inner, stride) = match self.world.elements(ty) {
                    // Whether the type is the array's or the element's shows in its length.
                    Some((inner, n)) if n == *count => {
                        (inner, self.world.layout(inner)?.unwrap().size as usize)
                    }
                    _ => (ty, size),
                };
                if *count == 0 || stride == 0 {
                    return Ok(());
                }
                self.fill(environment, &element.0, inner, at, image)?;
                let first = image.bytes[at..at + stride].to_vec();
                let links: Vec<(usize, String)> =
                    image.links.range(at..at + stride).map(|(at, it)| (*at, it.clone())).collect();
                if first.iter().any(|it| *it != 0) || !links.is_empty() {
                    for index in 1..*count as usize {
                        let start = at + index * stride;
                        image.bytes[start..start + stride].copy_from_slice(&first);
                        for (offset, link) in &links {
                            image.links.insert(offset + index * stride, link.clone());
                        }
                    }
                }
            }
            Constant::Function(id, indices) => {
                let args: Option<Vec<C>> = indices.iter().map(|it| environment[*it as usize]).collect();
                let number = self.instance(*id, args.ok_or("a function lacks an argument")?)?;
                image.links.insert(at, self.instances[number].symbol.clone());
            }
            Constant::Table(index) => {
                let witness = environment[*index as usize].ok_or("a table has no witness")?;
                let pointer = self.refer(Symbol::Table(witness))?;
                image.links.insert(at, pointer);
            }
            Constant::Static(id, offset) => {
                let pointer = self.refer(Symbol::Static(*id))?;
                image.links.insert(
                    at,
                    match offset {
                        0 => pointer,
                        _ => format!("getelementptr (i8, ptr {pointer}, i64 {offset})"),
                    },
                );
            }
        }
        Ok(())
    }

    /// The text of the module that holds every table and static.
    pub fn data_module(&self) -> String {
        let mut text: String = self.data.values().map(|it| it.as_str()).collect();
        for it in &self.instances {
            // The unused ones cost a line each.
            writeln!(text, "declare {}", it.head).unwrap();
        }
        text
    }

    pub fn declaration_of(&self, symbol: Symbol) -> String {
        match symbol {
            Symbol::Function(number) => format!("declare {}\n", self.instances[number].head),
            Symbol::Table(it) => format!("@t{it} = external dso_local constant [0 x ptr]\n"),
            Symbol::Shape(it) => format!("@y{it} = external dso_local constant [2 x i64]\n"),
            Symbol::Static(INPUT_BOUNDS) => {
                "@rattle_input_bounds = external dso_local global [6 x i64]\n".into()
            }
            Symbol::Static(id) => {
                let text = &self.data[&symbol];
                let kind = if text.contains(" = dso_local constant ") { "constant" } else { "global" };
                format!("@s{id} = external dso_local {kind} i8\n")
            }
            Symbol::ThreadLocal(id) => {
                format!("@l{id} = external dso_local thread_local global i8\n")
            }
        }
    }
}

pub enum Held {
    Static(Id),
    Number(u64),
}

/// A static's bytes, and the pointers among them.
struct Image {
    bytes: Vec<u8>,
    links: BTreeMap<usize, String>,
}

impl Image {
    fn text(&self) -> (String, String) {
        if self.links.is_empty() && self.bytes.iter().all(|it| *it == 0) {
            return (format!("[{} x i8]", self.bytes.len()), "zeroinitializer".into());
        }
        let (mut types, mut values, mut at) = (Vec::new(), Vec::new(), 0);
        let add_bytes = |from: usize, to: usize, types: &mut Vec<String>, values: &mut Vec<String>| {
            if from == to {
                return;
            }
            let ty = format!("[{} x i8]", to - from);
            let mut value = format!("{ty} c\"");
            for byte in &self.bytes[from..to] {
                match byte {
                    b'"' | b'\\' | 0..32 | 127.. => write!(value, "\\{byte:02X}").unwrap(),
                    _ => value.push(*byte as char),
                }
            }
            value.push('"');
            types.push(ty);
            values.push(value);
        };
        for (offset, link) in &self.links {
            add_bytes(at, *offset, &mut types, &mut values);
            types.push("ptr".into());
            values.push(format!("ptr {link}"));
            at = offset + 8;
        }
        add_bytes(at, self.bytes.len(), &mut types, &mut values);
        (format!("<{{{}}}>", types.join(", ")), format!("<{{{}}}>", values.join(", ")))
    }
}
