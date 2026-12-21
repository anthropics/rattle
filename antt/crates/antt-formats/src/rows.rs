// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0

//! The interface object: what a module tells its importers of its names. A row names another row of the object by its place in `globals`, and
//! anything else by its stable name.

use crate::span::Relative;
use serde_json::{Map, Value, json};

const BESIDE_A_CHILD: &str = "beside-a-child";
const TAKES: &str = "takes";
const TAKEN_AT: &str = "taken-at";
const BLOCKS: &str = "blocks";

/// Of a row's spelling, or of the module that a row denotes: what stands before the blank and what behind. A row of a named block is spelled `X f`, and the block `X` of `lib.M` is `lib.M X`.
pub fn at_the_blank(it: &str) -> Option<(&str, &str)> {
    it.split_once(' ')
}

fn list<'v>(v: &'v Value, key: &str) -> Result<&'v [Value], String> {
    (v.get(key).and_then(Value::as_array))
        .map(Vec::as_slice)
        .ok_or_else(|| format!("missing {key}"))
}

fn any(v: &Value) -> impl Iterator<Item = &Value> {
    v.as_array().into_iter().flatten()
}

fn string(v: &Value) -> Result<String, String> {
    (v.as_str().map(str::to_string)).ok_or_else(|| format!("not a string: {v}"))
}

fn place(v: &Value) -> Result<usize, String> {
    Ok(v.as_u64().ok_or("not an index")? as usize)
}

fn mark(row: &Value, key: &str) -> Result<bool, String> {
    (row[key].as_bool()).ok_or_else(|| format!("a row without `{key}`"))
}

/// What a name passes to the module that it is taken from, as text.
fn passes(v: Option<&Value>) -> Result<Option<String>, String> {
    let text = |v: &Value| string(v).map_err(|_| format!("passes {v}"));
    v.map(text).transpose()
}

/// A place as a file has it: two numbers for bytes, one for a ticket.
pub trait AsJson: Sized {
    fn json(self) -> Value;
    fn of_json(v: &Value) -> Option<Self>;
}

impl AsJson for Relative {
    fn json(self) -> Value {
        match self {
            Relative::Bytes(from, to) => json!([from, to]),
            Relative::Ticket(k) => json!([k]),
        }
    }

    fn of_json(v: &Value) -> Option<Relative> {
        let number = |v: &Value| u32::try_from(v.as_u64()?).ok();
        match v.as_array()?.as_slice() {
            [from, to] => Some(Relative::Bytes(number(from)?, number(to)?)),
            [k] => Some(Relative::Ticket(number(k)?)),
            _ => None,
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Assoc {
    Non,
    Left,
    Right,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Fixity {
    pub assoc: Assoc,
    pub level: u32,
}

impl Fixity {
    pub fn json(self) -> Value {
        let assoc = match self.assoc {
            Assoc::Non => "non",
            Assoc::Left => "left",
            Assoc::Right => "right",
        };
        json!([assoc, self.level])
    }

    /// `null` is no fixity.
    pub fn of_json(v: &Value) -> Result<Option<Fixity>, String> {
        let Some([assoc, level]) = v.as_array().map(Vec::as_slice) else {
            return Ok(None);
        };
        let assoc = match assoc.as_str() {
            Some("left") => Assoc::Left,
            Some("right") => Assoc::Right,
            _ => Assoc::Non,
        };
        let level = level.as_u64().ok_or("fixity level")? as u32;
        Ok(Some(Fixity { assoc, level }))
    }
}

/// An implicit place of a signature: `{x}`, or `⦃x⦄`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Binder {
    pub name: String,
    pub instance: bool,
}

impl Binder {
    pub fn json(self) -> Value {
        match self.instance {
            true => json!({"instance": self.name}),
            false => self.name.into(),
        }
    }

    pub fn of_json(v: &Value) -> Option<Binder> {
        let instance = v.get("instance");
        Some(Binder {
            name: instance.unwrap_or(v).as_str()?.to_string(),
            instance: instance.is_some(),
        })
    }
}

/// How an implicit place is determined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Determined {
    /// with a bit for each later place that determines it exactly
    ByArguments(u64),
    ByResult,
}

impl Determined {
    // (The bits stand in the same string: a parsed interface stays in memory, and a key and an array for each row raised the peak.)
    fn json(self) -> Value {
        match self {
            Determined::ByArguments(0) => json!("args"),
            Determined::ByArguments(bits) => json!(format!("args:{bits}")),
            Determined::ByResult => json!("result"),
        }
    }

    fn of_json(v: &Value) -> Result<Option<Determined>, String> {
        Ok(match (v, v.as_str()) {
            (Value::Null, _) => None,
            (_, Some("args")) => Some(Determined::ByArguments(0)),
            (_, Some("result")) => Some(Determined::ByResult),
            (_, told) => {
                let bits = told.and_then(|told| told.strip_prefix("args:")?.parse().ok());
                Some(Determined::ByArguments(bits.ok_or("determined")?))
            }
        })
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Kind {
    Def,
    Sort,
    Con {
        sort: usize,
    },
    Record,
    Field {
        record: usize,
        index: u32,
        fixity: Option<Fixity>,
        public: bool,
        /// the record's body opens it; whether with `pub`
        opened: Option<bool>,
    },
    Lifted,
    Set,
    Bundle,
}

impl Kind {
    fn json(self) -> Value {
        match self {
            Kind::Def => json!("def"),
            Kind::Sort => json!("sort"),
            Kind::Con { sort } => json!({"con": sort}),
            Kind::Record => json!("record"),
            Kind::Field {
                record,
                index,
                fixity,
                public,
                opened,
            } => {
                let mut row = json!({"field": record, "index": index, "fixity": fixity.map(Fixity::json), "pub": public});
                if let Some(public) = opened {
                    row["opened"] = json!(public);
                }
                row
            }
            Kind::Lifted => json!("lifted"),
            Kind::Set => json!("set"),
            Kind::Bundle => json!("bundle"),
        }
    }

    fn of_json(v: &Value) -> Result<Kind, String> {
        Ok(match v {
            Value::String(k) if k == "def" => Kind::Def,
            Value::String(k) if k == "sort" => Kind::Sort,
            Value::String(k) if k == "record" => Kind::Record,
            Value::String(k) if k == "lifted" => Kind::Lifted,
            Value::String(k) if k == "set" => Kind::Set,
            Value::String(k) if k == "bundle" => Kind::Bundle,
            Value::Object(o) if o.contains_key("con") => Kind::Con {
                sort: place(&o["con"])?,
            },
            Value::Object(o) if o.contains_key("field") => Kind::Field {
                record: place(&o["field"])?,
                index: (v["index"].as_u64()).ok_or("a field without its index")? as u32,
                fixity: Fixity::of_json(&v["fixity"])?,
                public: v["pub"].as_bool().ok_or("a field without its mark")?,
                opened: v["opened"].as_bool(),
            },
            other => return Err(format!("kind {other}")),
        })
    }
}

/// The kernel's item for which a row stands, by its name. A data declaration goes by its first sort's.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum StandsFor {
    Def(String),
    Sealed(String),
    Field(String),
    Sort {
        data: String,
        sort: u32,
    },
    Con {
        data: String,
        con: u32,
    },
    Record(String),
    /// nothing: the members are the row's own
    Set,
    /// nothing: the declaration was not admitted
    Unadmitted,
}

impl StandsFor {
    fn json(self) -> Value {
        match self {
            StandsFor::Def(name) => json!({"def": name}),
            StandsFor::Sealed(name) => json!({"sealed": name}),
            StandsFor::Field(name) => json!({"fieldfn": name}),
            StandsFor::Sort { data, sort } => json!({"sort": sort, "data": data}),
            StandsFor::Con { data, con } => json!({"con": con, "data": data}),
            StandsFor::Record(name) => json!({"record": name}),
            StandsFor::Set => json!({"set": true}),
            StandsFor::Unadmitted => json!({"unadmitted": true}),
        }
    }

    fn of_json(v: &Value) -> Result<StandsFor, String> {
        let number = |key: &'static str| Ok::<_, String>(v[key].as_u64().ok_or(key)? as u32);
        Ok(if let Some(name) = v.get("def") {
            StandsFor::Def(string(name)?)
        } else if let Some(name) = v.get("sealed") {
            StandsFor::Sealed(string(name)?)
        } else if let Some(name) = v.get("fieldfn") {
            StandsFor::Field(string(name)?)
        } else if v.get("sort").is_some() {
            let (data, sort) = (string(&v["data"])?, number("sort")?);
            StandsFor::Sort { data, sort }
        } else if v.get("con").is_some() {
            let (data, con) = (string(&v["data"])?, number("con")?);
            StandsFor::Con { data, con }
        } else if let Some(name) = v.get("record") {
            StandsFor::Record(string(name)?)
        } else if v.get("set").is_some() {
            StandsFor::Set
        } else if v.get("unadmitted").is_some() {
            StandsFor::Unadmitted
        } else {
            return Err(format!("kernel {v}"));
        })
    }
}

/// What the reader of names knows of a row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Declared {
    /// a field's is its bare name
    pub name: String,
    pub kind: Kind,
    /// [`site`]
    pub site: Option<Relative>,
}

impl Declared {
    pub fn of_json(row: &Value) -> Result<Declared, String> {
        let name = (row.get("scope_name").unwrap_or(&row["name"]).as_str())
            .ok_or_else(|| format!("a row without a name: {row}"))?
            .to_string();
        let (kind, site) = (Kind::of_json(&row["kind"])?, site(row)?);
        Ok(Declared { name, kind, site })
    }
}

/// Where a row's name is declared. `None`: it does not say.
pub fn site(row: &Value) -> Result<Option<Relative>, String> {
    if !matches!(row["span"].as_array().map(Vec::len), Some(1 | 2)) {
        return Ok(None);
    }
    (Relative::of_json(&row["span"]).map(Some))
        .ok_or_else(|| format!("a span out of range: {}", row["span"]))
}

/// A member of a `ruleset`.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Member {
    pub name: String,
    /// [`Use::home`]
    pub home: usize,
    /// it is used from right to left
    pub back: bool,
    pub passes: Option<String>,
}

/// The least value of a level parameter: a number, and earlier parameters with what is added to each.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct AtLeast {
    pub parameter: u32,
    pub number: u64,
    pub summands: Vec<(u32, u64)>,
}

/// A name in the list of a record's `open` line.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Lent {
    pub name: String,
    /// the labels that lead to what it names
    pub way: Vec<String>,
    pub fixity: Option<Fixity>,
}

/// The rest of a row.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Global {
    pub name: String,
    pub stands_for: StandsFor,
    pub levels: Vec<String>,
    pub at_least: Vec<AtLeast>,
    pub telescope: Vec<Option<Binder>>,
    pub determined: Vec<Option<Determined>>,
    /// the `module _` blocks around it: each one's number, and how many levels and parameters it binds
    pub blocks: Vec<[u32; 3]>,
    pub set: Vec<Member>,
    pub lends: Vec<Lent>,
    pub unfoldable: bool,
    pub private: bool,
    pub axiom: bool,
    pub pattern: bool,
    pub instance: bool,
}

impl Global {
    fn json(self, declared: Declared) -> Value {
        let passes = (self.set.iter().any(|it| it.passes.is_some())).then(|| {
            Value::from_iter(
                self.set
                    .iter()
                    .map(|it| it.passes.clone().unwrap_or_default()),
            )
        });
        let mut row = json!({
            "name": self.name,
            "scope_name": declared.name,
            "kind": declared.kind.json(),
            "span": declared.site.map(Relative::json),
            "kernel": self.stands_for.json(),
            "levels": self.levels,
            "telescope": Value::from_iter(self.telescope.into_iter().map(|it| it.map(Binder::json))),
            "determined": Value::from_iter(self.determined.into_iter().map(|it| it.map(Determined::json))),
            "module": self.blocks,
            "set": Value::from_iter(self.set.iter().map(|it| json!([it.name, it.back]))),
            "unfoldable": self.unfoldable,
            "private": self.private,
            "axiom": self.axiom,
            "pattern": self.pattern,
        });
        if self.instance {
            row["instance"] = true.into();
        }
        if let Some(passes) = passes {
            row["set-at"] = passes;
        }
        if !self.set.is_empty() {
            row["set-homes"] = self.set.iter().map(|it| it.home).collect();
        }
        if !self.at_least.is_empty() {
            let each = |it: AtLeast| json!([it.parameter, it.number, it.summands]);
            row["at-least"] = self.at_least.into_iter().map(each).collect();
        }
        if !self.lends.is_empty() {
            let each = |it: Lent| json!([it.name, it.way, it.fixity.map(Fixity::json)]);
            row["lends"] = self.lends.into_iter().map(each).collect();
        }
        row
    }

    pub fn of_json(row: &Value) -> Result<Global, String> {
