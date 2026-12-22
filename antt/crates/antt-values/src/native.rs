















































                            .overflowing_add(u128::from(limb(a, i)) * u128::from(limb(b, k - i)));
                        (sum, over) = (more, over + u128::from(past));
                        let (more, past) = sum
                        m + n + square(odd + moved)
                        m + n + square(odd) + moved / 64
                        rests.push((v, text.len()));
                    (len.min(8 * same)..len.min(8 * same + 8)).map(move |at| byte(words, at))
                    .cmp(rest(others, other))
                    .count();
                    .iter()
                    .map(|at| between(at, (at + 1..=len).find(|&at| boundary(at)).unwrap_or(len)));
                    .take_while(|(a, b)| a == b)
                    .then(len.cmp(&other));
                    .zip(others.iter())
                    _ => count(s.find(&t).unwrap_or(s.len() + 1)),
                    _ => None,
                    _ => u64::MAX,
                    ADD => Some(a + b),
                    AND => Some(a & b),
                    APPEND => self.text((s + &t).as_bytes()),
                    carry = sum >> 64 | over << 64;
                    COMPARE => return row.answer(a.cmp(&b)),
                    DIV => Some(a.checked_div(b).unwrap_or(0)),
                    for i in (k + 1).saturating_sub(b.len())..a.len().min(k + 1) {
                    if links == 0 || links >= 16 && links.is_power_of_two() {
                    let (_, c) = self.literal(Extension::Char, fields.get(0))?.as_imm()?;
                    let (mut sum, mut over) = (carry, 0u128);
                    let n = self.literal(Extension::Nat, fields.get(0))?.as_nat()?;
                    limb(a, k) & if k == last { mask } else { !0 }
                    links += 1;
                    MOD => Some(a.checked_rem(b).unwrap_or(a)),
                    MUL => a.checked_mul(b),
                    return Val::nat(n);
                    self.force(fields.get(0))
                    self.force(fields.get(1))
                    SHR,
                    Some((odd, moved)) if odd + moved + u64::from(odd == 0) <= MAX_BITS => {
                    Some((odd, moved)) if odd + moved <= SHIFTED => {
                    Some(u32::try_from(&b).map_or(zero.clone(), |k| &a >> k)),
                    SUB => Some(a.saturating_sub(b)),
                    sucs += 1;
                    sum as u64
                    text.push(char::from_u32(c)?);
                    Val::imm(Imm::Char, char::from_u32(u32::try_from(n).ok()?)?.into())
                    x
                    x
                    y
                    y
                    }
                    }
                    }
                    }
                (
                (ADD, Some(&a + &b)),
                (AND, Some(&a & &b)),
                (DIV, Some(if b > zero { &a / &b } else { zero.clone() })),
                (Extension::Char, _) => {
                (Extension::Nat, 0) => Val::nat(0),
                (Extension::Nat, _) => {
                (Extension::String, 0) => self.text(&[]),
                (Extension::String, _) => {
                (LOG2, Some(a.bits().saturating_sub(1).into())),
                (MAX, Some((&a).max(&b).clone())),
                (MIN, Some((&a).min(&b).clone())),
                (MOD, Some(if b > zero { &a % &b } else { a.clone() })),
                (MUL, Some(&a * &b)),
                (None, _) => head(m, before.get(k)),
                (OR, Some(&a | &b)),
                (POW, by.filter(|_| a.bits() < 130).map(|k| a.pow(k))),
                (SHL, by.map(|k| &a << k)),
                (Some(k), Args::Terms(env, ts)) => m.strictly(env, ts[k]),
                (Some(k), Args::Values(vs)) => head(m, vs.get(k)),
                (SUB, Some(if a > b { &a - &b } else { zero.clone() })),
                (sum, carry) = limb(less, k).overflowing_add(carry.into());
                (XOR, Some(&a ^ &b)),
                ),
                .as_nat()
                .collect(),
                .expect("no data type is bound to these literals");
                .filter(|&n| n < Val::MAX_NAT)
                .first_con(Extension::Char)
                .flat_map(|w| [w.0 as u32, (w.0 >> 32) as u32])
                .get(0)
                .iter()
                .map(|n| Val::nat(n + 1)),
                .map_or(self.kind_of(v) == Some(Kind::Big), |n| n > 1)
                .unwrap_or_else(|| limit(Limit::Steps))
                _ => unreachable!("a data type"),
                _ => unreachable!(),
                all => all.map_or(u64::MAX, square),
                assert!(m.same_literal(answer, right), "{op} {a} {b}");
                assert_eq!(one_more, wide.tag() == Tag::Lit && above == &a + 1u8, "{a}");
                break;
                call.flags() & (SYM | META),
                d.0,
                high << bits | std::mem::replace(&mut low, high) >> 1 >> (63 - bits)
                if let Some(n) = small.filter(|&n| n <= Val::MAX_NAT) {
                if self.order(x, y).is_ge() {
                if self.order(x, y).is_le() {
                Kind::Rigid,
                left(self, one, k.checked_mul(y.as_nat()?)?.min(2 * MAX_BITS))
                let (answer, right) = (m.arithmetic(op, x, y), m.of_wide(&right));
                let (last, mask) = (b.len().checked_sub(1)?, (1 << (log(b)? % 64)) - 1);
                let (odd, e) = (a >> twos, within(small));
                let (others, other) = (self.words_of(args[1]), self.aux(args[1]) as usize);
                let (s, t) = (self.as_text(args[0]), self.as_text(args[1]));
                let c = args[0].as_imm().and_then(|c| char::from_u32(c.1));
                let c = one.and_then(|one| str::from_utf8(&one).ok()?.chars().next());
                let from = (place(1)..=len).find(|&at| boundary(at)).unwrap_or(len);
                let from = Some(place(1)).filter(|&at| at < len && boundary(at));
                let high = limb(r, k.wrapping_sub(words));
                let mut carry = 0u128;
                let o = self.order(args[0], args[1]);
                let odd = times(Some(bits(a) - twos).filter(|&odd| odd > 1).unwrap_or(0));
                let one = from
                let one = self.raw([Val(1)]);
                let one_more = wide.tag() == Tag::Lit && m.is_one_more(wide, x);
                let order = rest(words, len)
                let rest = |words, len: usize| {
                let same = words
                let small = match row.op {
                let Some(right) = right else { continue };
                let sum;
                let times = |bits: u64| within(bits.checked_mul(y.as_nat()?));
                let to = (0..=place(2)).rfind(|&at| boundary(at)).unwrap_or(0);
                let twos = 64 * zeros as u64 + u64::from(limb(a, zeros).trailing_zeros());
                let twos = a.trailing_zeros().expect("not zero");
                let wide = m.of_wide(&above);
                let y = if op == LOG2 { Val::nat(0) } else { y };
                let zeros = a.iter().take_while(|w| w.0 == 0).count();
                limb(rest, k) >> bits | limb(rest, k + 1) << 1 << (63 - bits)
                limit(Limit::Steps)
                m.begin(u64::MAX, u64::MAX, 0);
                marks.push((v, sucs));
                match odd.zip(times(twos)) {
                match op {
                Node::Big(digits) => self.of_wide(&BigUint::from_slice(digits)),
                Node::Data(e, ..) => return self.data(e).first_con,
                Node::Str(s) => self.text(&self.terms.bytes(s)),
                Node::Sub(a, ..) | Node::Pi(_, a) => a,
                odd.pow(e as u32) << (twos * e)
                parts.iter(),
                return count(c.expect("a character").len_utf8());
                return self.answer(row.op, d, &[x, y]);
                return self.ordering(d, o);
                self.answered(d);
                self.literals.put([link.0], v.0);
                self.meter.tick((a.len() * b.len()) as u64 / 4);
                self.meter.tick(same as u64);
                self.meter.tick(self.header(v).len() as u64 / 8);
                self.ordering(d, order)
                self.text(&between(from, to))
                self.wide(a.len() + b.len(), |k| {
                self.wide(b.len().min(a.len()), |k| {
                self.words_of(v)
                Some(all) if all <= SHIFTED => n + all / 64,
                sum == limb(limbs, k)
                Tag::Ne,
                v = self.text(&text.as_bytes()[from..]);
                v = Val(known);
                Val::imm(Imm::Char, c.unwrap_or('\0').into())
                within((odd.bits() + twos).checked_mul(e));
                }
                }
                }
                }
                }
                }
                }
                }
                } else {
                } else {
                })
                })
                };
                };
            && (0..limbs.len()).all(|k| {
            && let Some(digits) = self.digits(env, (d, lv), quotient, by)
            && let Some(it) = self.literal(takes(op)[known], parts.get(1 + known))
            && let Some(n) = narrow(op, a, b)
            && row.op == MOD
            (0..limbs).fold(BigUint::ZERO, |n, _| (n << 64) + limb(next(seed)))
            (limb(rest, k) >> bits | limb(rest, k + 1) << 1 << (63 - bits)) & mask
            (self.first_con(Extension::String)).expect("no data type is bound to these literals");
            (word, carry) = f(limb(a, k), limb(b, k), carry);
            ));
            ..LOG2 => return self.arithmetic(op, args[0], args[1]),
            .cmp(&b.len())
            .def(f)
            .filter(|it| self.def_row(it.0).op == DIV)?;
            .terms
            .then_with(|| high_first(a).cmp(high_first(b)))
            .unwrap_or(ConId(u32::MAX - 1))
            // (priced as `wide` prices the limbs that it writes)
            0 => Some(Val::nat(0)),
            0 | 1 => of(&|noise| noise),
            1 => fields
            2 => of(&|noise| [0, u64::MAX, 1, 1 << 63][noise as usize % 4]),
            3 => return BigUint::from(next(seed) % 200),
            64 * r.len() as u64 - u64::from(limb(r, r.len().wrapping_sub(1)).leading_zeros() % 64)
            ];
            _ => (BigUint::from(1u8) << (next(seed) % (64 * limbs + 1))) + next(seed) % 3 - 1u8,
            _ => m + n,
            _ => None,
            _ => return None,
            _ => self.wide(2, |k| (n >> (64 * k)) as u64),
            _ => unreachable!(),
            _ => {
            _ => {}
            ADD => self.wide(long + 1, |k| step(u64::carrying_add, k)),
            AND => self.wide(a.len().min(b.len()), |k| limb(a, k) & limb(b, k)),
            Args::Values(parts.from(1)),
            assert!(m.same_literal(answer, right), "{a} {from} {many}");
            assert_eq!(m.order(x, y), a.cmp(&b), "{a} {b}");
            bits.filter(|&n| n <= MAX_BITS)
            body,
            char::from_u32(field(self, 0)?.as_imm()?.1)?,
            CHAR_AT => {
            COMPARE => {
            ConId(nil.0 + 1),
            COUNT => count(self.as_text(args[0]).chars().count()),
            DIV => a / b,
            DIV => right(self, log(b)?),
            DIV if b == zero => zero,
            DIV | MOD if log(b).is_some() => (m * n).min(m + n),
            Env { top: self.sp, lv },
            false => (b, self.of_wide(&(x - y)), Val::nat(0)),
            false => self.later(env, by),
            field(self, 1)?,
            for (link, from) in rests.into_iter().rev() {
            for (op, right) in all {
            for above in [&a + 1u8, &a + 2u8, (&a + 1u8) << 64, b.clone()] {
            if by + 64 * r.len() as u64 > MAX_BITS + 64 {
            if let (Some(a), Some(b)) = (x.as_nat(), y.as_nat()) {
            if let known @ 1.. = self.literals.get([v.0]) {
            if pair % 1000 == 0 {
            if self.short(x) && self.short(y) && !matches!(row.op, POW | SHL) {
            if sucs % 16 == 8 {
            it
            known += 1;
            LEN => return count(self.aux(args[0]) as usize),
            LEN_UTF8 => {
            let (_, fields) = self.as_con(v)?;
            let (a, b) = (number(&mut seed), number(&mut seed));
            let (by, len) = (8 * c.len_utf8() as u32, len - c.len_utf8() as u32);
            let (rest, bits) = (a.from(a.len().min(at_most(by / 64))), by % 64);
            let (under, args) = (self.lenv_of(env.lv, f, ls), self.raw([x, y]));
            let (words, bits, mut low) = (at_most(by / 64), by % 64, 0);
            let (x, y, zero) = (m.of_wide(&a), m.of_wide(&b), BigUint::ZERO);
            let [from, many] = [0; 2].map(|_| (next(&mut seed) % 2700) >> (next(&mut seed) % 6));
            let all = [
            let answer = m.bits_from(limbs, from, many);
            let args = self.raw([quotient, z]);
            let by = u32::try_from(&b).ok().filter(|&k| k < 200);
            let con = self
            let it = match (k.checked_sub(before.len()), args) {
            let less = self.as_wide(v) - 1u32;
            let less = self.of_wide(&less);
            let limbs = m.limbs(x);
            let mask = if k == last { (1 << (b % 64)) - 1 } else { !0 };
            let moved = |k| Val(word(k) >> by | word(k + 1) << (64 - by));
            let n = field(self, 0)?;
            let n = self.arithmetic(ADD, v, Val::nat(sucs - above));
            let n = u32::try_from(field(self, 0)?.as_nat()?).ok()?;
            let none = Labels(self.terms.build(&mut self.pen).list(&[]).0);
            let proof = self.mk(Kind::Rec, none.0, []);
            let quotient = self.call(div, under, args);
            let rest = self.mk(Kind::Str, len, (0..len.div_ceil(8) as usize).map(moved));
            let right = m.of_wide(&((&a >> from) % (BigUint::from(1u8) << many)));
            let third = i32::from(m.meter.mark().1 > 0);
            let v = match self.terms.node(t) {
            let word;
            let y = forced(self, 1);
            limbs
            literals[known] = it;
            LOG2 => (a.bits() - 1).into(),
            LOG2 => 1,
            LOG2 => return self.arithmetic(op, args[0], Val::nat(0)),
            m.meter.thirds(-third);
            m.meter.thirds(third);
            m.wide(rest.len(), |k| {
            m.wide(words + r.len() + 1, |k| {
            MAX => {
            MIN => {
            MOD => a % b,
            MOD => {
            MOD if b == zero => a,
            mode,
            MUL => a * b,
            MUL if 64 * (m + n) <= SHIFTED && log(a).or(log(b)).is_some() => (m * n).min(m + n),
            MUL if a.len().min(b.len()) <= SHORT => {
            MUL if let Some(k) = log(a) => left(self, b, k),
            MUL if let Some(k) = log(b) => left(self, a, k),
            MUL | DIV | MOD => m * n,
            None => return false,
            None => self.peel_slow(v),
            None => {
            None if self.kind_of(than) == Some(Kind::Big) => self.words_of(than),
            Ok(n) if n <= Val::MAX_NAT => Val::nat(n),
            OR => self.wide(long, |k| limb(a, k) | limb(b, k)),
            POW => {
            POW if a.bits() <= 1 => a,
            POW if bits(a) > 1 => {
            POW if let Some(k) = log(a) => {
            return (con, self.raw([Val::nat(c.into()), proof]));
            return (ConId(self.zero.0 + 1), self.raw([less]));
            return (nil, Run::EMPTY);
            return digits;
            return done(self.answer(op, d, &literals));
            return done(self.make(
            return n.into();
            return n;
            return None;
            return self.of_narrow(n);
            return Some(n.into());
            return Some(self.arithmetic(ADD, n, Val::nat(1)));
            return Some(self.call(d, lv, args));
            return Some(self.text(&[]));
            return Some(Val::imm(Imm::Char, char::from_u32(n)?.into()));
            self.literals.put([link.0], n.0);
            self.literals.put([v.0], rest.0);
            self.meter.tick(u64::from(len) / 32);
            self.push(y);
            self.push_args(args.split(usize::from(before.is_empty())).1);
            self.push_args(Args::Values(before.from(before.len().min(1))));
            self.raw([Val::imm(Imm::Char, c.into()), rest]),
            self.set_cell(thunk, v);
            self.tick();
            SHL => left(self, a, y.as_nat().unwrap_or(u64::MAX).min(2 * MAX_BITS)),
            SHL if !a.is_empty() => match within(y.as_nat().map(|by| by + bits(a))) {
            SHL if a.is_empty() => x,
            SHR => right(self, y.as_nat().unwrap_or(u64::MAX)),
            SLICE => {
            Some(0) => (self.zero, Run::EMPTY),
            Some(0) => Run::EMPTY,
            Some(n) => (ConId(self.zero.0 + 1), self.raw([Val::nat(n - 1)])),
            Some(n) => return limbs.len() == 1 && limb(limbs, 0) == n + 1,
            Some(n) => self.raw([Val(n)]),
            STR_COMPARE => {
            SUB => self.wide(long, |k| step(u64::borrowing_sub, k)),
            SUB if self.order(x, y).is_le() => Val::nat(0),
            text += &self.as_text(v);
            true => (a, Val::nat(0), self.of_wide(&(y - x))),
            true => self.head(env, by, Mode::Direct),
            ty = match self.terms.node(ty) {
            v = match (x, fields.len()) {
            v = self.arithmetic(ADD, v, Val::nat(sucs));
            v.as_nat()
            word
            XOR => self.wide(long, |k| limb(a, k) ^ limb(b, k)),
            |m: &mut Self, k| Some(m.force(fields.get(k))).filter(|&it| Self::is_literal(it));
            || wide && self.header(a) == self.header(b) && self.words_of(a).same(self.words_of(b))
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            }
            })
            })
            })
            },
            };
            };
            };
        &args: &Args<'h>,
        &mut self,
        (
        (is(self, Extension::String, 1) && !self.computes_at_length).then_some(())?;
        (limbs.len() <= 2).then(|| u128::from(high) << 64 | u128::from(limbs.get(0).0))
        (numeral(a) && numeral(b)).then_some(())?;
        )
        )
        )
        );
        *seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        // (a long run of constructors is not gone through again)
        // (each link would copy the text)
        // (the limbs that are read and written make up the rest)
        _ => &[Nat, Nat],
        _ => return None,
        a == b
        a.len()
        ADD => x.checked_add(y)?,
        AND => x & y,
        APPEND | STR_COMPARE | FIND => &[String, String],
        before: Run<'h>,
        BigUint::new(
        CHAR_AT => &[String, Nat],
        d: DefId,
        DIV => x.checked_div(y).unwrap_or(0),
        Extension::Char => LEN_UTF8..=LEN_UTF8,
        Extension::Nat => ADD..=LOG2,
        Extension::String => APPEND..=FIND,
        for (link, above) in marks {
        for pair in 0..50_000 {
        if !text.is_empty() {
        if c.0 == self.zero.0 + 1 {
        if is(self, Extension::Char, 0) {
        if is(self, Extension::String, 0) {
        if known == arity(op) {
        if let (Some(a), Some(b)) = (self.as_narrow(x), self.as_narrow(y))
        if let Args::Terms(env, &[quotient, by]) = args
        if let Some((Imm::Char, c)) = v.as_imm() {
        if let Some(n) = self.in_one_pass(op, x, y) {
        if let Some(n) = v.as_nat() {
        if let Some(n) = v.as_nat() {
        if row.op < LOG2 && matches!(x.tag(), Tag::Nat | Tag::Lit) {
        if self.cell(thunk) == Val::NONE {
        if self.kind(v) == Kind::Big {
        if self.literals.get([v.0]) == 0 {
        if sucs > 0 {
        LEN | COUNT => &[String],
        LEN_UTF8 => &[Char],
        let (a, b) = (self.as_wide(x), self.as_wide(y));
        let (a, b) = (self.limbs(x), self.limbs(y));
        let (a, b) = (self.limbs(x), self.limbs(y));
        let (a, b) = (self.limbs(x), self.limbs(y));
        let (bits, last) = (a % 64, at_most(b / 64));
        let (d, parts) = (DefId(self.aux(call)), self.parts(call));
        let (div, ls) = self
        let (f, &[x, divisor]) = self.terms.app(quotient)? else {
        let (first, rest) = (
        let (g, memory) = (Globals::new(1 << 20), Memory::new(0).expect("room"));
        let (limbs, mut carry) = (self.words_of(wide), true);
        let (long, mut carry) = (a.len().max(b.len()), false);
        let (mut literals, mut known) = ([Val::NONE; 3], 0);
        let (mut m, mut seed) = (Machine::new(&g, &memory), 1);
        let (mut marks, mut rests, mut links) = (Vec::new(), Vec::new(), 0u64);
        let (mut v, mut sucs, mut text) = (self.force(v), 0u64, String::new());
        let (shape, most) = (next(seed) % 6, [3, 18, 41][next(seed) as usize % 3]);
        let (small, zero) = (y.as_nat(), BigUint::ZERO);
        let (Some(a), Some(b)) = (a, b) else {
        let (words, len) = (self.words_of(args[0]), self.aux(args[0]) as usize);
        let (words, len) = (self.words_of(v), self.aux(v));
        let (x, from) = (forced(self, 0), self.sp);
        let (x, y) = (self.as_wide(a), self.as_wide(b));
        let [a, b] = [y, z].map(|v| Self::is_literal(v).then(|| log(self.limbs(v)))?);
        let [m, n] = [a, b].map(|r| bits(r).div_ceil(8) / 8 + 1);
        let between = |from: usize, to: usize| Vec::from_iter((from..to).map(|at| byte(words, at)));
        let bits = |r: Run| {
        let boundary = |at: usize| at == len || byte(words, at) & 0xC0 != 0x80;
        let byte = |words: Run, at: usize| (limb(words, at / 8) >> (at % 8 * 8)) as u8;
        let bytes = self.words_of(v).iter().flat_map(|w| w.0.to_le_bytes());
        let cost = self.cost_of(op, x, y);
        let count = |n: usize| Val::nat(n as u64);
        let field =
        let first = first[..len.min(4) as usize].utf8_chunks().next();
        let first = word(0).to_le_bytes();
        let forced = |m: &mut Self, k: usize| {
        let head = |m: &mut Self, v| Some(m.force(v)).filter(|it| !it.stuck()).unwrap_or(v);
        let high = if limbs.len() == 2 { limbs.get(1).0 } else { 0 };
        let high_first = |r: Run<'h>| r.iter().rev().map(|w| w.0);
        let is = |m: &Self, x, k| m.first_con(x).is_some_and(|first| c.0 == first.0 + k);
        let left = |m: &mut Self, r: Run, by: u64| {
        let len = self.aux(v) as usize;
        let len = u32::try_from(bytes.len()).unwrap_or_else(|_| self.meter.too_wide());
        let less = match than.as_nat() {
        let limbs = n.to_u64_digits();
        let limbs = next(seed) % most;
        let limbs = self.words_of(v);
        let limbs = self.words_of(v);
        let lv = Lenv::of(parts.get(0));
        let mut of = |limb: &dyn Fn(u64) -> u64| {
        let mut step = |f: fn(u64, u64, bool) -> (u64, bool), k| {
        let mut ty = self.type_text(d);
        let n = match op {
        let n = match shape {
        let nil =
        let nil = self.first_con(Extension::String);
        let numeral = |v: Val| {
        let op = row.op;
        let place = |k: usize| args[k].as_nat().map_or(len, |i| len.min(at_most(i)));
        let rest = limbs.from(limbs.len().min(at_most(a / 64)));
        let rest = Val(self.literals.get([v.0]));
        let right = |m: &mut Self, by: u64| {
        let row = self.def_row(d);
        let Some(body) = self.enter_body(row, lv.held()) else {
        let Some(c) = first.and_then(|it| it.valid().chars().next()) else {
        let square = |bits: u64| (bits / 64 + 1) * (bits / 64 + 1) / 3;
        let text = format!("{first}{}", self.as_text(rest));
        let thunk = self.mk(Kind::Thunk, t.0, [Lenv::NONE.word()]);
        let wide = a.tag() == Tag::Lit && b.tag() == Tag::Lit;
        let within = |bits: Option<u64>| bits.filter(|&all| all <= MAX_BITS);
        let within = |bits: Option<u64>| {
        let word = |c: &[u8]| Val(c.iter().rev().fold(0, |w, &b| w << 8 | u64::from(b)));
        let word = |k: usize| words.0.get(k).map_or(0, |it| it.get());
        let x = self.fetch(env, self.terms.var(x)?);
        let x = Some(self.force(x)).filter(|&x| x.tag() == Tag::Lit && !self.short(x))?;
        let y = self.head(env, divisor, Mode::Direct);
        let z = (*seed ^ (*seed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        let z = match Self::is_literal(y) {
        limbs.len().wrapping_sub(less.len()) <= 1
        LOG2 => &[Nat],
        LOG2 => x.checked_ilog2().unwrap_or(0).into(),
        loop {
        lv: Lenv,
        match c.0.wrapping_sub(self.zero.0) {
        match op {
        match op {
        match op {
        match u64::try_from(n) {
        match v.as_nat() {
        match v.as_nat() {
        matches!(v.tag(), Tag::Nat | Tag::Lit) || matches!(v.as_imm(), Some((Imm::Char, _)))
        MAX => x.max(y),
        MIN => x.min(y),
        MOD => x.checked_rem(y).unwrap_or(x),
        MUL => x.checked_mul(y)?,
        n >> (next(seed) % 2 * (next(seed) % 64))
        Nat | Char => &[Nat],
        OR => x | y,
        POW => x.checked_pow(u32::try_from(y).ok()?)?,
        row: &DefRow,
        self.answered(d);
        self.answered(d);
        self.answered(div);
        self.beta(
        self.call(d, lv, self.pushed(from))
        self.cell(thunk)
        self.def_row(d).answer(o)
        self.first_con(Extension::Nat)
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(bytes.len() as u64 / 8);
        self.meter.tick(len as u64 / 8);
        self.meter.tick(limbs.len() as u64);
        self.meter.tick_steps(cost - cost / 8);
        self.mk(Kind::Str, len, bytes.chunks(8).map(word))
        self.of_wide(&n)
        self.push(x);
        self.tick();
        self.wide(limbs.len(), |k| limbs[k])
        self.wide(rest.len().min(last + 1), |k| {
        Self::is_literal(v) || nil.is_some_and(|c| v == Val::con0(c.0))
        SHL if y <= x.leading_zeros().min(127).into() => x << y,
        SHR => 0,
        SHR if y < 128 => x >> y,
        SLICE => &[String, Nat, Nat],
        Some(match op {
        Some(match x <= y {
        Some(self.bits_from(self.words_of(x), a, b))
        Some(self.text(text.as_bytes()))
        Some(v)
        String => &[Char, String],
        String::from_utf8(bytes.take(len).collect()).expect("a text")
        SUB => x.saturating_sub(y),
        v.tag() == Tag::Nat || v.tag() == Tag::Lit && self.header(v).len() <= SHORT
        while !Self::is_literal(v) {
        while known < arity(op)
        XOR => x ^ y,
        z ^ (z >> 31)
        {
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
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        }
        } else {
        })
        })
        })
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
        };
    #[allow(clippy::upper_case_acronyms, non_camel_case_types)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(never)]
    #[inline(never)]
    #[inline(never)]
    #[test]
    $(const $name: u8 = Op::$name as u8 + 1;)*
    ) -> Val {
    /// (x / 2ᵃ) % 2ᵇ of the numeral with these limbs.
    /// (x / y) % z of a long x; without the quotient, if y and z are powers of two.
    /// A call of an operation: its answer at literals, else its body where that is open, else stuck.
    /// A literal with its outermost constructor written out.
    /// A whole call in a direct run: the arguments are forced from the left as long as they are numerals.
    /// A wide numeral or a text that is written: made once.
    /// For tactics: a constructor of a bound sort over what computes to literals is a literal.
    /// Of two numerals from 2 up: the lesser, and each less that.
    /// Of up to 40 limbs: noise, limbs of all ones or none, a power of two and its neighbors, a small number.
    /// SplitMix64.
    /// The answers that take one pass over the limbs.
    /// The first constructor of the type in which the operation `d` answers.
    /// The literal that a value of a bound sort equals, if any.
    /// The numeral that `zero`, or `suc` of a small numeral, is.
    /// The operation's answer at literals.
    /// The same, or the empty text as its constructor.
    /// The steps that the extension charges for the operation (docs/native-extensions.md).
    /// Whether a wide numeral is one more than a value as it stands. No numeral is made.
    /// Whether two literals of one sort are equal.
    ADD = "Nat.◌+◌",
    AND = "Nat.bit_and",
    APPEND = "String.◌++◌",
    CHAR_AT = "String.char_at",
    COMPARE = "Nat.compare",
    COUNT = "String.count",
    DIV = "Nat.◌/◌",
    enum Op { $($name),* }
    FIND = "String.find"
    fn answer(&mut self, op: u8, d: DefId, args: &[Val]) -> Val {
    fn arithmetic(&mut self, op: u8, x: Val, y: Val) -> Val {
    fn as_narrow(&self, v: Val) -> Option<u128> {
    fn bits_from(&mut self, limbs: Run, a: u64, b: u64) -> Val {
    fn cost_of(&mut self, op: u8, x: Val, y: Val) -> u64 {
    fn digits(&mut self, env: Env, (d, lv): (DefId, Lenv), quotient: Tm, by: Tm) -> Option<Val> {
    fn in_one_pass(&mut self, op: u8, x: Val, y: Val) -> Option<Val> {
    fn limbs(&mut self, v: Val) -> Run<'h> {
    fn next(seed: &mut u64) -> u64 {
    fn number(seed: &mut u64) -> BigUint {
    fn of_narrow(&mut self, n: u128) -> Val {
    fn order(&mut self, x: Val, y: Val) -> Ordering {
    fn ordering(&mut self, d: DefId, o: Ordering) -> Val {
    fn peel_slow(&mut self, v: Val) -> (ConId, Run<'h>) {
    fn short(&self, v: Val) -> bool {
    fn the_limbs_agree_with_the_library() {
    LEN = "String.len",
    LEN_UTF8 = "Char.len_utf8",
    let (top, below) = r.0.split_last().filter(|it| it.0.get().is_power_of_two())?;
    let mut ops = match x {
    let zero = below.iter().fold(0, |all, w| all | w.get()) == 0;
    LOG2 = "Nat.log2",
    match op {
    match x {
    MAX = "Nat.max",
    MIN = "Nat.min",
    MOD = "Nat.◌%◌",
    MUL = "Nat.◌*◌",
    ops.nth(usize::try_from(k).ok()?)
    OR = "Nat.bit_or",
    POW = "Nat.◌^◌",
    pub fn as_text(&mut self, v: Val) -> String {
    pub fn as_wide(&mut self, v: Val) -> BigUint {
    pub fn is_literal(v: Val) -> bool {
    pub fn is_native(&self, v: Val) -> bool {
    pub fn is_one_more(&self, wide: Val, than: Val) -> bool {
    pub fn literal(&mut self, x: Extension, v: Val) -> Option<Val> {
    pub fn literal_text(&mut self, t: Tm) -> Val {
    pub fn of_wide(&mut self, n: &BigUint) -> Val {
    pub fn peel(&mut self, v: Val) -> (ConId, Run<'h>) {
    pub fn same_literal(&self, a: Val, b: Val) -> bool {
    pub fn shared_layers(&mut self, a: Val, b: Val) -> Option<(Val, Val, Val)> {
    pub fn text(&mut self, bytes: &[u8]) -> Val {
    pub(crate) fn bound_zero(&self) -> ConId {
    pub(crate) fn direct_op(
    pub(crate) fn first_answer(&mut self, d: DefId) -> ConId {
    pub(crate) fn fold(&self, c: ConId, fields: Run) -> Option<Val> {
    pub(crate) fn fold_computed(&mut self, c: ConId, fields: Run) -> Option<Val> {
    pub(crate) fn operate(&mut self, call: Val, mode: Mode) -> Next {
    r.0.get(k).map_or(0, Cell::get)
    SHL = "Nat.shift_left",
    SHR = "Nat.shift_right",
    SLICE = "String.slice",
    Some(match op {
    STR_COMPARE = "String.compare",
    SUB = "Nat.◌-◌",
    takes(op).len()
    use crate::globals::Globals;
    use crate::machine::Memory;
    use Extension::*;
    use Extension::*;
    use super::*;
    usize::try_from(n).unwrap_or(usize::MAX)
    XOR = "Nat.bit_xor",
    zero.then(|| 64 * below.len() as u64 + u64::from(top.get().ilog2()))
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    }
    })
    };
#[cfg(test)]
#[inline(always)]
#[inline(always)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The extensions `nat`, `char` and `string`: literals, and the operations that answer at literals.
/// `n`, or `usize::MAX` if it does not fit.
/// An operation on numerals below 2¹²⁸, if the answer is one too.
/// k, if the limbs are those of 2ᵏ.
/// The extension's operation number k.
/// The extensions of an operation's arguments.
/// The fields of a constructor that make its literal: a character's proof is not read.
/// The most bits that a power or a shift may give.
/// Up to so many bits the factors of two are charged as a shift.
/// Up to so many limbs an operation is done again rather than remembered, and a product is made limb by limb.
const MAX_BITS: u64 = 1 << 30;
const SHIFTED: u64 = 1 << 23;
const SHORT: usize = 16;
fn at_most(n: u64) -> usize {
fn limb(r: Run, k: usize) -> u64 {
fn log(r: Run) -> Option<u64> {
fn narrow(op: u8, x: u128, y: u128) -> Option<u128> {
impl<'h> Machine<'h> {
macro_rules! ops { ($($name:ident = $text:literal),*) => {
mod tests {
ops!(
pub fn arity(op: u8) -> usize {
pub fn made_of(x: Extension) -> &'static [Extension] {
pub fn operation(x: Extension, k: u64) -> Option<u8> {
pub fn takes(op: u8) -> &'static [Extension] {
use crate::eval::{Args, Mode, Next, done};
use crate::globals::{ConId, DefId, Extension};
use crate::limit::{Limit, limit};
use crate::machine::Machine;
use crate::shape::DefRow;
use crate::term::{Labels, Node, Tm};
use crate::value::*;
use num_bigint::BigUint;
use std::cell::Cell;
use std::cmp::Ordering;
}
}
}
}
}
}
}
}
}
}
} }
