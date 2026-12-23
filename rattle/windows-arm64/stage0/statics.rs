//! LLVM global initializers are data, never source text or executable code.
use super::*;

pub(super) fn scalar(t: Ty, lo: usize, hi: usize) -> Result<Value> {
    let bits = (hi as u128) << 64 | lo as u128;
    let value = match t {
        Unit | Ptr if bits == 0 => "zeroinitializer".into(),
        Int(..) | Bool if t.width()? == 128 || bits < (1u128 << t.width()?) => bits.to_string(),
        _ => return Err(format!("invalid constant {t} {bits}")),
    };
    Ok(Value(t, value))
}

impl Module {
    pub(super) fn static_pointer(&self, id: usize, offset: usize) -> Result<Value> {
        require!(self.statics.contains_key(&id), "unknown static {id}");
        let ptr = if offset == 0 {
            format!("@g{id}")
        } else {
            format!("getelementptr (i8, ptr @g{id}, i64 {offset})")
        };
        Ok(Value(Ptr, ptr))
    }
}

impl Reader<'_> {
    pub(super) fn initializer(&mut self, module: &Module, expected: &Ty) -> Result<Value> {
        let Op(kind, n, m) = self.next()?;
        if kind == "static_pointer" {
            expected.check(&Ptr)?;
            return module.static_pointer(n, m);
        }
        let ty = self.ty()?;
        ty.check(expected)?;
        let data = match (kind, &ty) {
            ("constant", _) => return scalar(ty, n, m),
            ("repeated", Array(count, elem)) if *count == n => {
                let value = self.initializer(module, elem)?;
                if value.1 == "0" || value.1 == "zeroinitializer" {
                    "zeroinitializer".to_owned()
                } else {
                    // A tiny source-level repeat can expand into a huge text
                    // initializer. Refuse it before allocating that string.
                    let item = value.to_string();
                    require!(
                        n <= (64 << 20) / (item.len() + 2),
                        "static initializer exceeds 64 MiB"
                    );
                    format!("[{}]", vec![item; n].join(", "))
                }
            }
            ("aggregate", Array(count, elem)) if n == 0 => {
                let mut fields = vec![];
                for _ in 0..*count {
                    fields.push(self.initializer(module, elem)?.to_string());
                }
                self.expect("end_fields")?;
                format!("[{}]", fields.join(", "))
            }
            ("aggregate", Named(id)) => {
                let variants = module
                    .structs
                    .get(id)
                    .ok_or("unknown static aggregate type")?;
                require!(n < variants.len(), "invalid static variant {n}");
                let mut fields = vec![];
                if variants.len() > 1 {
                    fields.push(format!("i32 {n}"));
                }
                for (v, types) in variants.iter().enumerate() {
                    for field in types {
                        fields.push(if v == n {
                            self.initializer(module, field)?.to_string()
                        } else {
                            format!("{field} zeroinitializer")
                        });
                    }
                }
                self.expect("end_fields")?;
                format!("{{ {} }}", fields.join(", "))
            }
            _ => return Err(format!("invalid {kind} initializer for {ty}")),
        };
        Ok(Value(ty, data))
    }
}
