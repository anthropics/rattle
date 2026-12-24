//! Resolve MIR type and const term arguments before emitting functions.
//! Each distinct application gets its own ID. Intern an application before
//! following its calls so ordinary and mutual recursion share the same body.
use super::*;

type Key = (usize, Vec<Term>);
type Slot = (usize, usize, usize);

#[derive(Default)]
pub(super) struct Instances {
    ids: BTreeMap<Key, usize>,
    applications: BTreeMap<usize, usize>,
    pending: Vec<Key>,
    methods: BTreeMap<Slot, Key>,
    parts: BTreeMap<usize, Vec<Term>>,
    tuples: BTreeMap<Vec<Ty>, usize>,
    next: usize,
}

impl Instances {
    // Diagnostic path only. Avoid storing a second index for every build.
    pub(super) fn source(&self, id: usize) -> usize {
        self.ids
            .iter()
            .find_map(|((source, _), &value)| (value == id).then_some(*source))
            .unwrap_or(id)
    }

    pub(super) fn method(&self, slot: Slot, args: Vec<Term>) -> Result<Key> {
        let (callee, mut inherited) = self
            .methods
            .get(&slot)
            .cloned()
            .ok_or_else(|| format!("unknown method slot {slot:?}"))?;
        inherited.extend(args);
        Ok((callee, inherited))
    }
    fn fresh_id(&mut self) -> Result<usize> {
        let id = self.next;
        self.next = self.next.checked_add(1).ok_or("instance ID overflow")?;
        Ok(id)
    }
    fn tuple(&mut self, fields: Vec<Ty>) -> Result<Ty> {
        if let Some(&id) = self.tuples.get(&fields) {
            return Ok(Named(id));
        }
        let id = self.fresh_id()?;
        self.tuples.insert(fields, id);
        Ok(Named(id))
    }
    fn request(&mut self, key: Key) -> Result<usize> {
        if key.1.is_empty() {
            return Ok(key.0);
        }
        if let Some(id) = self.ids.get(&key) {
            return Ok(*id);
        }
        // A compiler library can instantiate thousands of unrelated
        // definitions. Keep the recursion guard local to each definition
        // and a separate ceiling on the whole worklist.
        let count = self.applications.entry(key.0).or_default();
        require!(
            *count < 4096,
            "too many specializations of one MIR definition"
        );
        require!(self.ids.len() < 65536, "too many MIR specializations");
        *count += 1;
        let id = self.fresh_id()?;
        self.ids.insert(key.clone(), id);
        self.pending.push(key);
        Ok(id)
    }
    pub(super) fn resolve(&self, id: usize, args: Vec<Term>) -> Result<usize> {
        if args.is_empty() {
            return Ok(id);
        }
        self.ids
            .get(&(id, args))
            .copied()
            .ok_or_else(|| format!("unknown instance of {id}"))
    }
}

fn arguments(terms: &[Term], ops: &[Op], n: usize) -> Result<Vec<Term>> {
    let args = ops.get(..n).ok_or("truncated generic arguments")?;
    args.iter()
        .map(|op| match op {
            Op("index", i, _) => terms
                .get(*i)
                .cloned()
                .ok_or_else(|| format!("missing term {i}")),
            _ => Err("invalid generic argument".into()),
        })
        .collect()
}

// Discovery and emission must consume the same slot and call-site arguments.
pub(super) fn method_call(
    terms: &[Term],
    witness: usize,
    ops: &mut &[Op],
) -> Result<(Slot, Vec<Term>)> {
    let Some(&Term::Witness(id)) = terms.get(witness) else {
        return Err("missing concrete implementation".into());
    };
    let [Op("slot", tr, slot), Op("params", arity, _), rest @ ..] = *ops else {
        return Err("missing method parameters".into());
    };
    let args = arguments(terms, rest, *arity)?;
    *ops = &rest[*arity..];
    Ok(((id, *tr, *slot), args))
}

impl Reader<'_> {
    pub(super) fn arguments(&mut self, n: usize) -> Result<Vec<Term>> {
        let args = arguments(&self.terms, self.ops, n)?;
        self.ops = &self.ops[n..];
        Ok(args)
    }
    // A projection may depend on a witness later in the worklist. Return
    // its ID to suspend this definition until the witness is instantiated.
    fn generics(&mut self, instances: &mut Instances) -> Result<Option<usize>> {
        let Op("terms", count, params) = self.next()? else {
            return Err("missing terms".into());
        };
        require!(
            params == self.terms.len(),
            "wrong number of generic arguments"
        );
        for _ in 0..count {
            let item = match self.ops.first().copied() {
                Some(Op("number", n, _)) => {
                    self.next()?;
                    Term::Number(n)
                }
                Some(Op("witness", id, n)) => {
                    self.next()?;
                    let args = self.arguments(n)?;
                    Term::Witness(instances.request((id, args))?)
                }
                Some(Op("part", witness, slot)) => {
                    self.next()?;
                    let Some(&Term::Witness(id)) = self.terms.get(witness) else {
                        return Err(format!("invalid projection witness {witness}"));
                    };
                    let Some(parts) = instances.parts.get(&id) else {
                        return Ok(Some(id));
                    };
                    parts
                        .get(slot)
                        .cloned()
                        .ok_or_else(|| format!("missing part {slot} of witness {id}"))?
                }
                Some(Op("tuple", n, _)) => {
                    self.next()?;
                    let mut fields = Vec::new();
                    for _ in 0..n {
                        let index = self.expect("index")?;
                        fields.push(self.term(index)?);
                    }
                    Term::Type(instances.tuple(fields)?)
                }
                Some(Op("apply", id, n)) => {
                    self.next()?;
                    let args = self.arguments(n)?;
                    Term::Type(Named(instances.request((id, args))?))
                }
                _ => Term::Type(self.ty()?),
            };
            self.terms.push(item);
        }
        Ok(None)
    }
}

pub(super) fn collect<'a>(
    mut rest: &'a [Op<'a>],
    module: &mut Module,
    id_count: usize,
) -> Result<Vec<(usize, Reader<'a>)>> {
    let mut defs = BTreeMap::new();
    let mut roots = vec![];
    while let Some((&Op(kind, id, n), tail)) = rest.split_first() {
        require!(
            matches!(kind, "fn" | "struct" | "static" | "impl"),
            "unexpected definition {kind}"
        );
        let end = tail
            .iter()
            .position(|op| matches!(op.0, "fn" | "struct" | "static" | "impl"))
            .unwrap_or(tail.len());
        let (ops, more) = tail.split_at(end);
        rest = more;
        require!(
            !module.imports.contains_key(&id) && defs.insert(id, (kind, n, ops)).is_none(),
            "duplicate definition {id}"
        );
        let Some(Op("terms", _, params)) = ops.first() else {
            return Err("missing term table".into());
        };
        if *params == 0 {
            roots.push((id, vec![]));
        }
    }
    let instances = &mut module.instances;
    // Reserve all interned IDs, including unresolved references, so they
    // can never alias a specialization or a tuple.
    instances.next = id_count;
    let mut bodies = vec![];
    let mut statics = vec![];
    let mut calls = Vec::new();
    let mut waiting: BTreeMap<usize, Vec<Key>> = BTreeMap::new();
    loop {
        let Some((source, args)) = roots.pop().or_else(|| instances.pending.pop()) else {
            // All witnesses discovered so far now have their method tables.
            // Specializing a method can in turn discover new witnesses.
            let Some((slot, extra)) = calls.pop() else {
                break;
            };
            let target = instances.method(slot, extra)?;
            instances.request(target)?;
            continue;
        };
        let id = instances.resolve(source, args.clone())?;
        let &(kind, n, ops) = defs
            .get(&source)
            .ok_or_else(|| format!("unknown definition {source}"))?;
        let mut r = Reader { ops, terms: args };
        let params = r.terms.len();
        if let Some(witness) = r.generics(instances)? {
            // Restart with the original parameters. Applications created
            // while reading the prefix are already interned.
            r.terms.truncate(params);
            waiting.entry(witness).or_default().push((source, r.terms));
            continue;
        }
        if kind == "impl" {
            // The witness carries the implementation's type arguments.
            // Each slot selects its own list of terms for the target function.
            let parts = r.expect("parts")?;
            instances.parts.insert(id, r.arguments(parts)?);
            if let Some(dependents) = waiting.remove(&id) {
                roots.extend(dependents);
            }
            let count = r.expect("methods")?;
            for slot in 0..count {
                let Op("target", callee, arity) = r.next()? else {
                    return Err("missing method target".into());
                };
                let args = r.arguments(arity)?;
                instances.methods.insert((id, n, slot), (callee, args));
            }
            require!(r.ops.is_empty(), "extra method targets");
        } else if kind == "static" {
            require!(n <= 1, "invalid static flags");
            module.statics.insert(id, r.ty()?);
            statics.push((id, n == 1, r));
        } else if kind == "struct" {
            require!(n > 0, "empty enum {source}");
            let mut variants = vec![];
            for _ in 0..n {
                let fields = r.expect("variant")?;
                variants.push(r.types(fields)?);
            }
            require!(r.ops.is_empty(), "extra aggregate fields");
            module.structs.insert(id, variants);
        } else {
            let result = r.ty()?;
            let count = r.expect("locals")?;
            require!(count >= n, "missing parameter locals");
            module.signatures.insert(
                id,
                Signature {
                    params: n,
                    locals: r.types(count)?,
                    result,
                },
            );
            // Discover direct calls and address-taken functions before emission.
            for (i, &Op(tag, _, callee)) in r.ops.iter().enumerate() {
                if tag == "method" {
                    calls.push(method_call(&r.terms, callee, &mut &r.ops[i + 1..])?);
                    continue;
                }
                if !matches!(tag, "call" | "fn_addr") {
                    continue;
                }
                let Some(&Op("params", arity, _)) = r.ops.get(i + 1) else {
                    return Err("missing call parameters".into());
                };
                if arity > 0 {
                    let args = arguments(&r.terms, &r.ops[i + 2..], arity)?;
                    instances.request((callee, args))?;
                }
            }
            bodies.push((id, r));
        }
    }
    if let Some(id) = waiting.keys().next() {
        return Err(format!("cyclic or missing projection witness {id}"));
    }
    for (fields, id) in std::mem::take(&mut instances.tuples) {
        module.structs.insert(id, vec![fields]);
    }
    // Resolve constant fields and pointer targets after all type and static
    // declarations are known, including references to later definitions.
    for (id, writable, mut r) in statics {
        let value = r.initializer(module, &module.statics[&id])?;
        require!(r.ops.is_empty(), "extra static data for {id}");
        let storage = if writable { "global" } else { "constant" };
        module.globals += &format!("@g{id} = internal {storage} {value}\n");
    }
    Ok(bodies)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn missing_callee_reports_original_mir_ids_after_specialization() {
        let selection = concat!(
            r#"("entry", 81, 0) ∷ ("fn", 81, 0) ∷ ("terms", 1, 0) ∷ ("uint", 8, 0) ∷ "#,
            r#"("uint", 8, 0) ∷ ("locals", 1, 0) ∷ ("uint", 8, 0) ∷ "#,
            r#"("call", 0, 12345678901234567890123) ∷ ("params", 1, 0) ∷ ("index", 0, 0) ∷ "#,
            r#"("args", 0, 0) ∷ ("end", 0, 0) ∷ ("fn", 12345678901234567890123, 0) ∷ "#,
            r#"("terms", 0, 1) ∷ ("uint", 8, 0) ∷ ("locals", 1, 0) ∷ ("uint", 8, 0) ∷ "#,
            r#"("call", 0, 99) ∷ ("params", 0, 0) ∷ ("args", 0, 0) ∷ ("end", 0, 0) ∷ []"#
        );
        let error = lower(selection).unwrap_err();
        assert!(
            error.contains("from MIR 12345678901234567890123:"),
            "{error}"
        );
        assert!(error.ends_with("from MIR 99"), "{error}");
    }

    #[test]
    fn specialization_limits_count_distinct_applications() {
        let mut instances = Instances::default();
        for n in 0..4096 {
            instances.request((1, vec![Term::Number(n)])).unwrap();
        }
        let first = instances.request((1, vec![Term::Number(0)])).unwrap();
        assert_eq!(first, 0);
        assert!(instances.request((1, vec![Term::Number(4096)])).is_err());
        assert!(instances.request((2, vec![Term::Number(4096)])).is_ok());
        assert_eq!(instances.pending.len(), 4097);
    }

    #[test]
    fn worklist_limit_still_bounds_many_definitions() {
        let mut instances = Instances::default();
        for id in 0..65536 {
            instances.request((id, vec![Term::Number(1)])).unwrap();
        }
        assert!(instances.request((65536, vec![Term::Number(1)])).is_err());
        assert!(instances.request((1, vec![Term::Number(1)])).is_ok());
    }
}
