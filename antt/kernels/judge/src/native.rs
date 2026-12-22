
































































                            .overflowing_add(u128::from(limb(a, i)) * u128::from(limb(b, k - i)));
                        (sum, over) = (more, over + u128::from(past));
                        let (more, past) = sum
                        m + n + square(odd + moved)
                        m + n + square(odd) + moved / 64
                        makers.push(fields.get(0));
                        rests.push((v, text.len()));
                    .find(|&at| all.begins(at))
                    .unwrap_or(all.len);
                    [8, 1].map(|part| next(&mut seed) as usize % (text.len() / part + 1));
                    _ => count(s.find(&t).unwrap_or(s.len() + 1)),
                    _ => u64::MAX,
                    APPEND => self.text((s + &t).as_bytes()),
                    assert_eq!(m.as_text(both), format!("{text}{other}"));
                    assert_eq!(m.bytes(v).begins(at), text.is_char_boundary(at));
                    assert_eq!(m.bytes(v).char_at(at), wanted, "{text} {at}");
                    assert_eq!(m.on_a_text(FIND, &[v, w]), nat(found));
                    assert_eq!(m.order_of_texts(v, w), text.cmp(other), "{text} {other}");
                    assert_eq!(m.same_literal(v, w), text == other);
                    carry = sum >> 64 | over << 64;
                    for i in (k + 1).saturating_sub(b.len())..a.len().min(k + 1) {
                    if fields.get(0).waits() && makers.len() as u64 <= sucs / 16 {
                    if links == 0 || links >= 16 && links.is_power_of_two() {
                    last[c as usize % 256].replace(c) == Some(c) || self.is_scalar(c.into())
                    let (_, c) = self.literal(Extension::Char, fields.get(0))?.as_imm()?;
                    let (mut sum, mut over) = (carry, 0u128);
                    let both = m.on_a_text(APPEND, &[v, w]);
                    let c = char::from_u32(n.try_into().ok()?).filter(|_| self.is_scalar(n))?;
                    let found = text.find(other).unwrap_or(text.len() + 1);
                    let n = self.literal(Extension::Nat, fields.get(0))?.as_nat()?;
                    let rest = self.slice(v, c.len_utf8(), all.len);
                    let wanted = text.get(at..).and_then(|rest| rest.chars().next());
                    limb(a, k) & if k == last { mask } else { !0 }
                    links += 1;
                    self.force(fields.get(0))
                    self.force(fields.get(1))
                    self.mk(Kind::Con, nil.0 + 1, [Val::imm(Imm::Char, c.into()), rest])
                    self.scalars.put([u64::MAX - u64::from(s.0)], 2);
                    SHR,
                    Some((odd, moved)) if odd + moved + u64::from(odd == 0) <= MAX_BITS => {
                    Some((odd, moved)) if odd + moved <= SHIFTED => {
                    Some(u32::try_from(&b).map_or(zero.clone(), |k| &a >> k)),
                    sucs += 1;
                    sum as u64
                    text.push(char::from_u32(c)?);
                    Val::imm(Imm::Char, c.into())
                    x
                    x
                    y
                    y
                    }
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
                (OR, Some(&a | &b)),
                (POW, by.filter(|_| a.bits() < 130).map(|k| a.pow(k))),
                (SHL, by.map(|k| &a << k)),
                (SUB, Some(if a > b { &a - &b } else { zero.clone() })),
                (to - from) as u32,
                (word, borrow) = limb(limbs, k).overflowing_sub(borrow.into());
                (XOR, Some(&a ^ &b)),
                ),
                .as_nat()
                .as_nat()
                .collect(),
                .filter(|&n| n < Val::MAX_NAT)
                .flat_map(|w| [w.0 as u32, (w.0 >> 32) as u32])
                .get(0)
                .iter()
                .map(|n| Val::nat(n + 1)),
                .map_or(all.len, |i| all.len.min(at_most(i)))
                .unwrap_or_else(|| self.meter.too_wide())
                0
                [whole, Val((all.from + from) as u64)],
                _ => unreachable!("a data type"),
                _ => unreachable!(),
                all => all.map_or(u64::MAX, square),
                all.push((m.slice(v, from, to), &text[from..to]));
                assert!(m.same_literal(answer, right), "{name} {a} {b}");
                assert!(m.same_literal(v, copy) && m.same_literal(copy, v));
                assert_eq!(m.as_text(made), text.get(part).unwrap_or(""));
                assert_eq!(m.as_text(v), text);
                assert_eq!(m.on_a_text(CHAR_AT, &[v, nat(from)]), one);
                assert_eq!(m.on_a_text(COUNT, &[v]), nat(text.chars().count()));
                assert_eq!(m.on_a_text(LEN, &[v]), nat(text.len()));
                break;
                for &(w, other) in &all {
                for at in 0..=text.len() {
                high << bits | std::mem::replace(&mut low, high) >> 1 >> (63 - bits)
                holds
                if holds {
                if self.order(x, y).is_ge() {
                if self.order(x, y).is_le() {
                it.word(same).swap_bytes()
                Kind::Slice,
                left(self, one, k.checked_mul(y.as_nat()?)?.min(2 * MAX_BITS))
                let (answer, right) = (m.arithmetic(op, x, y), m.of_wide(&right));
                let (from, to) = (text.floor_char_boundary(from), text.len() - to / 8);
                let (last, mask) = (b.len().checked_sub(1)?, (1 << (log(b)? % 64)) - 1);
                let (nat, places) = (|n: usize| Val::nat(n as u64), text.len() + 3);
                let (odd, e) = (a >> twos, within(small));
                let (s, t) = (self.as_text(args[0]), self.as_text(args[1]));
                let (text, mut last) = (self.terms.bytes(s), [None; 256]);
                let (v, text) = all[k / 2];
                let [from, to] =
                let [from, to] = [4, 1].map(|part| next(&mut seed) as usize % places / part);
                let c = args[0].as_imm().and_then(|c| char::from_u32(c.1));
                let copy = m.text(text.as_bytes());
                let from = (place(1)..=all.len)
                let high = limb(r, k.wrapping_sub(words));
                let holds = all.all(|c| {
                let made = m.on_a_text(SLICE, &[v, nat(from), nat(to)]);
                let mut all = str::from_utf8(&text).expect("a text").chars();
                let mut carry = 0u128;
                let n = narrow(op, self.as_narrow(x)?, self.as_narrow(y)?)?;
                let name = NAMES[usize::from(op) - 1];
                let o = self.order(args[0], args[1]);
                let odd = times(Some(bits(a) - twos).filter(|&odd| odd > 1).unwrap_or(0));
                let one = self.raw([Val(1)]);
                let one = text.get(from..).and_then(|rest| rest.chars().next());
                let one = Val::imm(Imm::Char, one.unwrap_or('\0').into());
                let order = self.order_of_texts(args[0], args[1]);
                let part = text.ceil_char_boundary(from)..text.floor_char_boundary(to);
                let Some(right) = right else { continue };
                let times = |bits: u64| within(bits.checked_mul(y.as_nat()?));
                let to = (0..=place(2)).rfind(|&at| all.begins(at)).unwrap_or(0);
                let to = text.floor_char_boundary(to).max(from);
                let twos = 64 * zeros as u64 + u64::from(limb(a, zeros).trailing_zeros());
                let twos = a.trailing_zeros().expect("not zero");
                let word;
                let y = if op == LOG2 { Val::nat(0) } else { y };
                let zeros = a.iter().take_while(|w| w.0 == 0).count();
                limb(rest, k) >> bits | limb(rest, k + 1) << 1 << (63 - bits)
                m.begin(u64::MAX, u64::MAX, 0);
                m.meter.too_wide()
                marks.push((v, sucs));
                match odd.zip(times(twos)) {
                match op {
                Node::Big(digits) => self.of_wide(&BigUint::from_slice(digits)),
                Node::Data(e, ..) => return self.data_decl(e).first_con,
                Node::Str(s) => self.text(&self.terms.bytes(s)),
                Node::Sub(a, ..) | Node::Pi(_, a) => a,
                None => Val::con0(nil.0),
                odd.pow(e as u32) << (twos * e)
                self.answered(d);
                self.as_kind(v, &[Kind::Big])
                self.literals.put([link.0], v.0);
                self.meter.tick((a.len() * b.len()) as u64 / 4);
                self.meter.tick(self.header(v).len() as u64 / 8);
                self.meter.tick(text.len() as u64 / 64);
                self.ordering(d, o)
                self.ordering(d, order)
                self.slice(args[0], from, to)
                self.wide(a.len() + b.len(), |k| {
                self.wide(b.len().min(a.len()), |k| {
                Some(all) if all <= SHIFTED => n + all / 64,
                Some(c) => {
                Some(self.of_narrow(n))
                v = self.text(&text.as_bytes()[from..]);
                v = Val(known);
                Val::nat(c.expect("a character").len_utf8() as u64)
                within((odd.bits() + twos).checked_mul(e));
                word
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
                } else {
                })
                })
                });
            && let [Some(a), Some(b)] = [self.part(x, 2), z].map(|v| log(self.limbs(v)))
            && let Some(it) = self.literal(takes(op)[known], parts.get(1 + known))
            && let Some(n) = narrow(op, a, b)
            && self.cell(x) == Val::NONE
            (0..limbs).fold(BigUint::ZERO, |n, _| (n << 64) + limb(next(seed)))
            (limb(rest, k) >> bits | limb(rest, k + 1) << 1 << (63 - bits)) & mask
            (word, carry) = f(limb(a, k), limb(b, k), carry);
            ),
            ..LOG2 => self.arithmetic(op, args[0], args[1]),
            .cmp(&b.len())
            .then_with(|| high_first(a).cmp(high_first(b)))
            .unwrap_or(ConId(u32::MAX - 1))
            0 => Some(Val::nat(0)),
            0 | 1 => of(&|noise| noise),
            1 => fields
            2 => of(&|noise| [0, u64::MAX, 1, 1 << 63][noise as usize % 4]),
            3 => return BigUint::from(next(seed) % 200),
            64 * r.len() as u64 - u64::from(limb(r, r.len().wrapping_sub(1)).leading_zeros() % 64)
            ];
            _ => (BigUint::from(1u8) << (next(seed) % (64 * limbs + 1))) + next(seed) % 3 - 1u8,
            _ => (self.as_kind(v, &[Kind::Str]), 0),
            _ => m + n,
            _ => None,
            _ => return None,
            _ => self.aux(a) == self.aux(b) && self.order_of_texts(a, b).is_eq(),
            _ => self.on_a_text(op, args),
            _ => self.wide(2, |k| (n >> (64 * k)) as u64),
            _ => Some(self.answer(op, d, &[x, y])),
            _ => true,
            _ => unreachable!(),
            _ => {
            _ if cfg!(antt_plain_way) => None,
            ADD => self.wide(long + 1, |k| step(u64::carrying_add, k)),
            AND => self.wide(a.len().min(b.len()), |k| limb(a, k) & limb(b, k)),
            Args::Values(parts.from(1)),
            args[k]
            assert!(m.same_literal(answer, right), "{a} {from} {many}");
            assert!(self.kind(x) == Kind::Op && self.def_row(DefId(self.aux(x))).op == DIV);
            assert_eq!(m.order(x, y), a.cmp(&b), "{a} {b}");
            bits.filter(|&n| n <= MAX_BITS)
            body,
            CHAR_AT => Val::imm(Imm::Char, all.char_at(place(1)).unwrap_or('\0').into()),
            COMPARE => {
            COUNT => count(self.as_text(args[0]).chars().count()),
            DIV => a / b,
            DIV => right(self, log(b)?),
            DIV if b == zero => zero,
            DIV | MOD if log(b).is_some() => (m * n).min(m + n),
            Env { top: self.sp, lv },
            false => self.mk(
            for &(v, text) in &all {
            for (link, from) in rests.into_iter().rev() {
            for (op, right) in all {
            for k in 0..12 {
            from,
            if by + 64 * r.len() as u64 > MAX_BITS + 64 {
            if let known @ 1.. = self.literals.get([v.0]) {
            if pair % 1000 == 0 {
            if same < words {
            if sucs % 16 == 8 {
            Kind::Big => self.header(a) == self.header(b) && self.same_limbs(a, b),
            Kind::Slice => (self.parts(parts.get(0)), parts.get(1).0 as usize),
            known += 1;
            LEN => count(all.len),
            len: header.aux() as usize,
            LEN_UTF8 => {
            let (_, fields) = self.as_con(v)?;
            let (a, b) = (number(&mut seed), number(&mut seed));
            let (limbs, mut borrow) = (self.limbs(v), true);
            let (rest, bits) = (a.from(a.len().min(at_most(by / 64))), by % 64);
            let (sort, mark) = (self.g.sort_of(Extension::Char).expect("bound"), self.sp);
            let (words, bits, mut low) = (at_most(by / 64), by % 64, 0);
            let (x, y, zero) = (m.of_wide(&a), m.of_wide(&b), BigUint::ZERO);
            let [from, many] = [0; 2].map(|_| (next(&mut seed) % 2700) >> (next(&mut seed) % 6));
            let all = [
            let all = self.bytes(v);
            let answer = m.bits_from(limbs, from, many);
            let below = limbs.len() - 1;
            let by = u32::try_from(&b).ok().filter(|&k| k < 200);
            let chars = (0..next(&mut seed) % 200).map(|_| some[next(&mut seed) as usize % kinds]);
            let con = self.first_con(Extension::Char).expect("bound");
            let env = self.frame(Lenv::NONE, [Val::nat(n)]);
            let holds = self.open_record(ty).is_ok_and(|it| it.2.is_empty());
            let kinds = 1 + next(&mut seed) as usize % some.len();
            let less = self.wide(limbs.len(), |k| {
            let limbs = m.limbs(x);
            let limbs = self.as_kind(x, &[Kind::Big]);
            let mask = if k == last { (1 << (b % 64)) - 1 } else { !0 };
            let mut all = vec![(m.text(whole.as_bytes()), &whole[..])];
            let n = self.arithmetic(ADD, v, Val::nat(sucs - above));
            let nil = self.first_con(Extension::String).expect("bound");
            let none = Labels(self.terms.build(&mut self.pen).list(&[]).0);
            let proof = self.mk(Kind::Rec, none.0, []);
            let right = m.of_wide(&((&a >> from) % (BigUint::from(1u8) << many)));
            let some = ['a', 'b', '\0', 'é', '→', '𝕀'];
            let ty = self.data_decl(sort).info().cons[0].fields[1];
            let ty = self.eval(env, ty);
            let v = match self.terms.node(t) {
            let whole = String::from_iter(chars);
            let word;
            limbs
            literals[known] = it;
            LOG2 => self.arithmetic(op, args[0], Val::nat(0)),
            m.begin(u64::MAX, u64::MAX, 0);
            m.wide(rest.len(), |k| {
            m.wide(words + r.len() + 1, |k| {
            makers.into_iter().for_each(|it| self.keep_row(it));
            match all.char_at(0) {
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
            Node::Char(c) => self.is_scalar(c.into()),
            Node::Str(s) if self.scalars.get([u64::MAX - u64::from(s.0)]) == 0 => {
            None => self.peel_slow(v),
            None => {
            Ok(n) if n <= Val::MAX_NAT => Val::nat(n),
            OR => self.wide(long, |k| limb(a, k) | limb(b, k)),
            POW => {
            POW if a.bits() <= 1 => a,
            POW if bits(a) > 1 => {
            POW if let Some(k) = log(a) => {
            POW | SHL => {
            return a == b;
            return done(self.answer(op, d, &literals));
            return done(self.make(Kind::Rigid, Tag::Ne, d.0, call.flags() & SYM, parts.iter()));
            return known == 2;
            return known.cmp(&2);
            return n.into();
            return n;
            return None;
            return self.answer(op, d, &[x, y]);
            return self.at_literals(op, d, lv, x, y);
            return self.bits_from(self.as_kind(self.part(x, 1), &[Kind::Big]), a, b);
            return self.of_narrow(n);
            return self.text(&all.between(from, to));
            return Some(n.into());
            return Val(known);
            return Val::nat(64 * below as u64 + u64::from(limb(limbs, below).ilog2()));
            self.literals.put([link.0], n.0);
            self.meter.tick_steps(1);
            self.mk(Kind::Con, con.0, [Val::nat(c.into()), proof])
            self.mk(Kind::Con, self.zero.0 + 1, [less])
            self.ordered.put(key, (order as i8 + 2) as u64);
            self.ordered.put(key, 1 + u64::from(same == x.len()));
            self.part(v, 0)
            self.scalars.put([n + 1], 1 + u64::from(holds));
            self.set_cell(thunk, v);
            self.sp = mark;
            self.tick();
            SHL => left(self, a, y.as_nat().unwrap_or(u64::MAX).min(2 * MAX_BITS)),
            SHL if !a.is_empty() => match within(y.as_nat().map(|by| by + bits(a))) {
            SHL if a.is_empty() => x,
            SHR => right(self, y.as_nat().unwrap_or(u64::MAX)),
            SLICE => {
            Some(0) => (self.zero, Run::EMPTY),
            Some(0) => Run::EMPTY,
            Some(n) => (ConId(self.zero.0 + 1), self.raw([Val::nat(n - 1)])),
            Some(n) => self.raw([Val(n)]),
            STR_COMPARE => {
            SUB => self.wide(long, |k| step(u64::borrowing_sub, k)),
            SUB if self.order(x, y).is_le() => Val::nat(0),
            text += &self.as_text(v);
            true => whole,
            ty = match self.terms.node(ty) {
            v
            v = match (x, fields.len()) {
            v = self.arithmetic(ADD, v, Val::nat(sucs));
            word
            words,
            XOR => self.wide(long, |k| limb(a, k) ^ limb(b, k)),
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
            });
            },
            };
            };
        (0..len.div_ceil(8)).for_each(|k| all.extend_from_slice(&part.word(k).to_le_bytes()));
        (limb(self.words, (self.from + at) / 8) >> ((self.from + at) % 8 * 8)) as u8
        (limbs.len() <= 2).then(|| u128::from(high) << 64 | u128::from(limbs.get(0).0))
        )
        )
        *seed = seed.wrapping_add(0x9e37_79b9_7f4a_7c15);
        .flat_map(ops);
        .into_iter()
        // (a long run of constructors is not gone through again, nor made again from a later link on)
        // (the limbs that are read and written make up the rest)
        _ => &[Nat, Nat],
        _ => return None,
        _ => return None,
        _ => Some(Extension::Nat),
        a.len()
        ADD => x.checked_add(y)?,
        ADD => x.wrapping_add(y),
        all
        all.truncate(len);
        AND => x & y,
        AND => x & y,
        APPEND | SLICE => Some(Extension::String),
        APPEND | STR_COMPARE | FIND => &[String, String],
        assert!((self.kind(a) == Kind::Big) == (self.kind(b) == Kind::Big));
        at == self.len || self.byte(at) & 0xC0 != 0x80
        BigUint::new(
        Bytes {
        CHAR_AT => &[String, Nat],
        CHAR_AT => Some(Extension::Char),
        COMPARE | STR_COMPARE => None,
        DIV => x.checked_div(y).unwrap_or(0),
        DIV => x.checked_div(y).unwrap_or(0),
        Extension::Char => LEN_UTF8..=LEN_UTF8,
        Extension::Nat => ADD..=LOG2,
        Extension::String => APPEND..=FIND,
        for (link, above) in marks {
        for _ in 0..500 {
        for pair in 0..200_000 {
        if !self.unfolds(row, lv.held()) {
        if !text.is_empty() {
        if a == b || a.tag() != Tag::Lit || b.tag() != Tag::Lit {
        if known == arity(op) {
        if let (Some(a), Some(b)) = (self.as_narrow(x), self.as_narrow(y))
        if let known @ 1.. = self.literals.get([v.0]) {
        if let known @ 1.. = self.ordered.get(key) {
        if let known @ 1.. = self.ordered.get(key) {
        if let Some(n) = self.in_one_pass(op, x, y) {
        if let Some(n) = v.as_nat() {
        if let Some(n) = v.as_nat() {
        if op == LOG2 {
        if op >= LOG2 || cfg!(antt_plain_way) {
        if same >= LONG {
        if same >= LONG {
        if self.cell(thunk) == Val::NONE {
        if self.scalars.get([n + 1]) == 0 {
        if self.short(x) && self.short(y) && !matches!(op, POW | SHL) {
        if self.short(x) {
        if sucs > 0 {
        if sucs >= LONG_RUN && !cfg!(antt_plain_way) {
        if to < from + LONG || cfg!(antt_plain_way) {
        if x.waits()
        it
        LEN | COUNT => &[String],
        LEN_UTF8 => &[Char],
        let (a, b) = (self.as_wide(x), self.as_wide(y));
        let (a, b) = (self.bytes(a), self.bytes(b));
        let (a, b) = (self.limbs(x), self.limbs(y));
        let (a, b) = (self.limbs(x), self.limbs(y));
        let (a, b) = (self.limbs(x), self.limbs(y));
        let (all, count) = (self.bytes(args[0]), |n: usize| Val::nat(n as u64));
        let (at, bits) = (self.from / 8 + k, self.from % 8 * 8);
        let (bits, last) = (a % 64, at_most(b / 64));
        let (d, parts) = (DefId(self.aux(call)), self.parts(call));
        let (from, len) = (self.from + from, to.saturating_sub(from));
        let (g, memory) = (Globals::new(1 << 20), Memory::new(1 << 22).expect("room"));
        let (g, memory) = (Globals::new(1 << 20), Memory::new(1 << 22).expect("room"));
        let (header, parts) = (self.header(v), self.parts(v));
        let (key, x, y) = ([a.0, b.0], self.parts(a), self.parts(b));
        let (long, mut carry) = (a.len().max(b.len()), false);
        let (mut literals, mut known) = ([Val::NONE; 3], 0);
        let (mut m, mut seed) = (Machine::new(&g, &memory), 1);
        let (mut m, mut seed) = (Machine::new(&g, &memory), 2);
        let (mut marks, mut rests, mut links) = (Vec::new(), Vec::new(), 0u64);
        let (mut v, mut sucs, mut text) = (self.force(v), 0u64, String::new());
        let (shape, most) = (next(seed) % 6, [3, 18, 41][next(seed) as usize % 3]);
        let (small, zero) = (y.as_nat(), BigUint::ZERO);
        let (words, from) = match header.kind() {
        let (x, y) = (known(args.get(0))?, known(args.get(1))?);
        let [m, n] = [a, b].map(|r| bits(r).div_ceil(8) / 8 + 1);
        let [x, y] = [a, b].map(|it| {
        let all = self.bytes(v);
        let all = self.bytes(v);
        let args = self.raw([x, y]);
        let bits = |r: Run| {
        let body = self.open_body(row, lv.held());
        let call = self.call(d, lv, self.pushed(from));
        let cost = self.cost_of(op, x, y);
        let end = (at + 1..=self.len).find(|&end| self.begins(end))?;
        let from = self.sp;
        let high = if limbs.len() == 2 { limbs.get(1).0 } else { 0 };
        let high_first = |r: Run<'h>| r.iter().rev().map(|w| w.0);
        let it = if let Some((Imm::Char, c)) = v.as_imm() {
        let it = self.peeled(v);
        let key = [a.0, b.0];
        let left = |m: &mut Self, r: Run, by: u64| {
        let len = u32::try_from(bytes.len()).unwrap_or_else(|_| self.meter.too_wide());
        let limbs = n.to_u64_digits();
        let limbs = next(seed) % most;
        let limbs = self.as_kind(v, &[Kind::Big]);
        let limbs = self.as_kind(v, &[Kind::Big]);
        let lv = Lenv::of(parts.get(0));
        let mut all = Vec::with_capacity(len + 8);
        let mut known = |v| self.at_hand(v).filter(|&v| self.short(v));
        let mut makers = Vec::new();
        let mut of = |limb: &dyn Fn(u64) -> u64| {
        let mut step = |f: fn(u64, u64, bool) -> (u64, bool), k| {
        let mut ty = self.g.def(d).ty;
        let mut within = |bits: Option<u64>| {
        let n = match op {
        let n = match shape {
        let op = row.op;
        let order = x.cmp(&y).then(a.len.cmp(&b.len));
        let own = u64::from(self.terms.flags(t) & crate::term::SYM != 0) * SYM;
        let part = Bytes { from, len, ..self };
        let place = |k: usize| {
        let rest = limbs.from(limbs.len().min(at_most(a / 64)));
        let right = |m: &mut Self, by: u64| {
        let row = self.def_row(d);
        let same = (0..words).take_while(|&k| a.word(k) == b.word(k)).count();
        let same = x.iter().zip(y.iter()).take_while(|(p, q)| p == q).count();
        let square = |bits: u64| (bits / 64 + 1) * (bits / 64 + 1) / 3;
        let thunk = self.make(Kind::Thunk, Tag::Cell, t.0, own, [Lenv::NONE.word()]);
        let whole = if self.kind(v) == Kind::Slice {
        let within = |bits: Option<u64>| bits.filter(|&all| all <= MAX_BITS);
        let word = limb(self.words, at) >> bits | limb(self.words, at + 1) << 1 << (63 - bits);
        let word = |c: &[u8]| Val(c.iter().rev().fold(0, |w, &b| w << 8 | u64::from(b)));
        let words = a.len.min(b.len) / 8 + 1;
        let x = self.force(x);
        let z = (*seed ^ (*seed >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        let z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        LOG2 => &[Nat],
        LOG2 => x.checked_ilog2().unwrap_or(0).into(),
        loop {
        match c.0.wrapping_sub(self.zero.0) {
        match op {
        match op {
        match op {
        match op {
        match self.kind(a) {
        match self.terms.node(t) {
        match to - from == self.aux(whole) as usize {
        match u64::try_from(n) {
        match v.as_nat() {
        match v.as_nat() {
        matches!(v.tag(), Tag::Nat | Tag::Lit) || matches!(v.as_imm(), Some((Imm::Char, _)))
        MAX => x.max(y),
        MAX => x.max(y),
        MIN => x.min(y),
        MIN => x.min(y),
        MOD => x.checked_rem(y).unwrap_or(x),
        MOD => x.checked_rem(y).unwrap_or(x),
        MUL => x.checked_mul(y)?,
        MUL => x.checked_mul(y)?,
        n >> (next(seed) % 2 * (next(seed) % 64))
        OR => x | y,
        OR => x | y,
        order
        POW => x.checked_pow(u32::try_from(y).ok()?)?,
        POW if x == 2 && y < 63 => 1 << y,
        same == x.len()
        self.answered(d);
        self.as_con(it).expect("a constructor")
        self.at_literals(op, d, lv, x, z)
        self.beta(
        self.call(d, lv, args)
        self.cell(thunk)
        self.def_row(d).answer(o)
        self.first_con(Extension::Nat)
        self.force(call)
        self.frame(lv, [x, y]);
        self.literals.put([v.0], it.0);
        self.meter.probe();
        self.meter.probe();
        self.meter.probe();
        self.meter.tick(all.len as u64 / 64);
        self.meter.tick(bytes.len() as u64 / 64);
        self.meter.tick(limbs.len() as u64 / 4);
        self.meter.tick(same as u64 / 16);
        self.meter.tick(same as u64 / 2);
        self.meter.tick_steps(cost - cost / 8);
        self.mk(Kind::Str, len, bytes.chunks(8).map(word))
        self.of_wide(&n)
        self.scalars.get([n + 1]) == 2
        self.tick();
        self.wide(limbs.len(), |k| limbs[k])
        self.wide(rest.len().min(last + 1), |k| {
        SHL if y < x.leading_zeros().into() => x << y,
        SHL if y <= x.leading_zeros().min(127).into() => x << y,
        SHR => 0,
        SHR => x >> y.min(63),
        SHR if y < 128 => x >> y,
        SLICE => &[String, Nat, Nat],
        Some(match op {
        Some(self.g.data(self.g.sort_of(x)?).first_con)
        Some(v)
        str::from_utf8(&self.between(at, end)).ok()?.chars().next()
        String::from_utf8(all.between(0, all.len)).expect("a text")
        SUB => x.saturating_sub(y),
        SUB => x.saturating_sub(y),
        v.tag() == Tag::Nat || v.tag() == Tag::Lit && self.header(v).len() <= SHORT
        while !Self::is_literal(v) {
        while known < arity(op)
        word & !u64::MAX.unbounded_shl(8 * self.len.saturating_sub(8 * k).min(8) as u32)
        XOR => x ^ y,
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
        } else if self.kind(v) == Kind::Big {
        } else {
        } else {
        })
        })
        });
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
    #[cold]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[inline(always)]
    #[test]
    #[test]
    $(pub const $name: u8 = Op::$name as u8 + 1;)*
    (n <= Val::MAX_NAT).then_some(n)
    /// (x / 2ᵃ) % 2ᵇ of the numeral with these limbs.
    /// A call of an operation: its answer at literals, else its body where that is open, else stuck.
    /// A character begins here, or the text ends.
    /// A literal with its outermost constructor written out.
    /// A wide numeral or a text that is written: made once.
    /// Does the type of the proof of a character of this number compute to the record type with no fields?
    /// Is it so of each character that is written here? All others are taken out of texts, or folded after that test.
    /// Of up to 40 limbs: noise, limbs of all ones or none, a power of two and its neighbors, a small number.
    /// SplitMix64.
    /// The answer at two numerals; at long ones it is remembered as a call.
    /// The answer, if the arguments are known to be numerals and it costs next to nothing.
    /// The answers that take one pass over the limbs.
    /// The bytes of the text between these places; many are not copied.
    /// The first constructor of the type in which the operation `d` answers.
    /// The k-th eight, with zeros past the end.
    /// The literal that a value of a bound sort equals, if any.
    /// The numeral that `zero`, or `suc` of a small numeral, is.
    /// The operation's answer at literals.
    /// The remainder, of such a quotient too; without it, if both divisors are powers of two.
    /// The same of a character, a text or a wide numeral, as a value, which is made once.
    /// The same, but that the quotient of a long numeral waits.
    /// The steps that the extension charges for the operation (native-extensions.md).
    /// Whether two literals of one sort are equal.
    ADD = "Nat.◌+◌",
    all.map(|op| NAMES[usize::from(op) - 1]).collect()
    AND = "Nat.bit_and",
    APPEND = "String.◌++◌",
    CHAR_AT = "String.char_at",
    COMPARE = "Nat.compare",
    const NAMES: &[&str] = &[$(concat!("Prim.Native.", $text)),*];
    COUNT = "String.count",
    DIV = "Nat.◌/◌",
    enum Op { $($name),* }
    FIND = "String.find"
    fn answer(&mut self, op: u8, d: DefId, args: &[Val]) -> Val {
    fn arithmetic(&mut self, op: u8, x: Val, y: Val) -> Val {
    fn as_narrow(&self, v: Val) -> Option<u128> {
    fn as_text(&mut self, v: Val) -> String {
    fn as_wide(&mut self, v: Val) -> BigUint {
    fn begins(self, at: usize) -> bool {
    fn between(self, from: usize, to: usize) -> Vec<u8> {
    fn bits_from(&mut self, limbs: Run, a: u64, b: u64) -> Val {
    fn byte(self, at: usize) -> u8 {
    fn bytes(&self, v: Val) -> Bytes<'h> {
    fn char_at(self, at: usize) -> Option<char> {
    fn cost_of(&mut self, op: u8, x: Val, y: Val) -> u64 {
    fn first_con(&self, x: Extension) -> Option<ConId> {
    fn in_one_pass(&mut self, op: u8, x: Val, y: Val) -> Option<Val> {
    fn is_scalar(&mut self, n: u64) -> bool {
    fn limbs(&mut self, v: Val) -> Run<'h> {
    fn next(seed: &mut u64) -> u64 {
    fn number(seed: &mut u64) -> BigUint {
    fn of_narrow(&mut self, n: u128) -> Val {
    fn of_wide(&mut self, n: &BigUint) -> Val {
    fn on_a_text(&mut self, op: u8, args: &[Val]) -> Val {
    fn order(&mut self, x: Val, y: Val) -> Ordering {
    fn order_of_texts(&mut self, a: Val, b: Val) -> Ordering {
    fn ordering(&mut self, d: DefId, o: Ordering) -> Val {
    fn parts_of_texts_agree_with_copies() {
    fn peel_slow(&mut self, v: Val) -> (ConId, Run<'h>) {
    fn same_limbs(&mut self, a: Val, b: Val) -> bool {
    fn short(&self, v: Val) -> bool {
    fn slice(&mut self, v: Val, from: usize, to: usize) -> Val {
    fn text(&mut self, bytes: &[u8]) -> Val {
    fn the_limbs_agree_with_the_library() {
    fn word(self, k: usize) -> u64 {
    from: usize,
    LEN = "String.len",
    len: usize,
    LEN_UTF8 = "Char.len_utf8",
    let (top, below) = r.0.split_last().filter(|it| it.0.get().is_power_of_two())?;
    let all = crate::load::extension(extension.as_bytes())
    let mut ops = match x {
    let n = match op {
    let ops = |x| (0..).map_while(move |k| operation(x, k));
    let zero = below.iter().fold(0, |all, w| all | w.get()) == 0;
    LOG2 = "Nat.log2",
    match op {
    match op {
    MAX = "Nat.max",
    MIN = "Nat.min",
    MOD = "Nat.◌%◌",
    MUL = "Nat.◌*◌",
    ops.nth(usize::try_from(k).ok()?)
    OR = "Nat.bit_or",
    POW = "Nat.◌^◌",
    pub fn is_literal(v: Val) -> bool {
    pub fn literal(&mut self, x: Extension, v: Val) -> Option<Val> {
    pub fn peel(&mut self, v: Val) -> (ConId, Run<'h>) {
    pub fn same_literal(&mut self, a: Val, b: Val) -> bool {
    pub(crate) fn answer_at_sight(&mut self, op: u8, d: DefId, args: Run) -> Option<Val> {
    pub(crate) fn at_literals(&mut self, op: u8, d: DefId, lv: Lenv, x: Val, y: Val) -> Val {
    pub(crate) fn bound_zero(&self) -> ConId {
    pub(crate) fn digits(&mut self, op: u8, d: DefId, lv: Lenv, x: Val, z: Val) -> Val {
    pub(crate) fn first_answer(&self, d: DefId) -> ConId {
    pub(crate) fn fold(&self, c: ConId, fields: Run) -> Option<Val> {
    pub(crate) fn literal_text(&mut self, t: Tm) -> Val {
    pub(crate) fn operate(&mut self, call: Val, mode: Mode) -> Next {
    pub(crate) fn peeled(&mut self, v: Val) -> Val {
    pub(crate) fn quotient(&mut self, op: u8, d: DefId, lv: Lenv, x: Val, y: Val) -> Val {
    pub(crate) fn writes_scalars(&mut self, t: Tm) -> bool {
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
    use super::*;
    usize::try_from(n).unwrap_or(usize::MAX)
    words: Run<'h>,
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
    };
#[cfg(test)]
#[derive(Clone, Copy)]
#[inline(always)]
#[inline(always)]
#[inline(always)]
);
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
//! The extensions `nat`, `char` and `string`: literals, and the operations that answer at literals.
/// `n`, or `usize::MAX` if it does not fit.
/// An operation on numerals below 2¹²⁸, if the answer is one too.
/// From so many bytes on, a part of a text is not copied.
/// From so many successors on, the tables may have forgotten what gave the first ones.
/// k, if the limbs are those of 2ᵏ.
/// The extension of an operation's answer; none: one of the first three constructors of an enumeration.
/// The extension's operation number k.
/// The extensions of an operation's arguments.
/// The most bits that a power or a shift may give.
/// The names of the definitions for which an extension's operations are meant, by number.
/// The same on numerals of one word, if the answer is one too.
/// Those of a text: so many, from this byte of the words on.
/// Up to so many bits the factors of two are charged as a shift.
/// Up to so many limbs an operation is done again rather than remembered, and a product is made limb by limb.
const LONG: usize = 64;
const LONG_RUN: u64 = 1 << 10;
const MAX_BITS: u64 = 1 << 30;
const SHIFTED: u64 = 1 << 23;
const SHORT: usize = 16;
fn at_most(n: u64) -> usize {
fn limb(r: Run, k: usize) -> u64 {
fn log(r: Run) -> Option<u64> {
fn narrow(op: u8, x: u128, y: u128) -> Option<u128> {
impl Bytes<'_> {
impl<'h> Machine<'h> {
macro_rules! ops { ($($name:ident = $text:literal),*) => {
mod tests {
ops!(
pub fn arity(op: u8) -> usize {
pub fn gives(op: u8) -> Option<Extension> {
pub fn operation(x: Extension, k: u64) -> Option<u8> {
pub fn operations(extension: &str) -> Vec<&'static str> {
pub fn short_answer(op: u8, x: u64, y: u64) -> Option<u64> {
pub fn takes(op: u8) -> &'static [Extension] {
struct Bytes<'h> {
use crate::eval::{Args, Mode, Next, done};
use crate::globals::{ConId, DefId, Extension};
use crate::machine::Machine;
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
}
}
}
}
} }
