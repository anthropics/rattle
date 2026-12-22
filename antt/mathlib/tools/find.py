














































































































































































                        (line[n], LEVEL.format(left[1], " ".join(inside.split())))
                        b[1] == "⦃" and b[3][1:] == args
                        for b in every
                        found.add((line[n], IDLE_BINDER.format(idle[0])))
                        found.add((line[n], PASSED.format(idle[0])))
                        found.add((line[n], PASSED.format(x)))
                        found.add((line[n], POSTFIX.format(w.replace("⟨", "⟨ n ⟩"))))
                        found.add((line[n], VALUED.format(xs[0])))
                        if b[3][0] in data
                        words[k] == inner[-1]
                    "∥₁",
                    "∨₁",
                    # A name beside an operator other than a relation (t ⊓ u) is used as a value, so it isn't an ignored instance.
                    (w, 0) for x, t in typed.items() for w in ("(", x, ":", *t, ")")
                    )
                    )
                    ):
                    *")}⦄→×↔+*∣",
                    *RELATIONS,
                    and gives[:1] != ["Type"]
                    and k
                    and not sum(map(deeper, body[:k]))
                    and not sum(y[0] in "‖∣⌊⌋⌈⌉" for y in body[:k]) % 2
                    at = (f"{module}.{block}".rstrip("."), last)
                    binders.append((text[start], names.split(), type_))
                    block, _, last = q.rpartition(".")
                    bound |= {head} if known else set()
                    break
                    cast = [{0: "𝟘", 1: "𝟙"}.get(x, f"# {x}") for x in (a, b)]
                    count[t][s] += whole(s) and bool(held & inside(s))
                    depth += deeper(words[k]) or (words[k] == inner[0]) - (
                    elif any(
                    f"{name} (not in the sets you named; from {module} use {there} as {name})"
                    first in ("Set", "Finset")
                    for k, x in enumerate(body)
                    for x in {*xs} - told - {"_"}:
                    found.add(
                    found.add((line[n], MINUS))
                    found.add((line[n], NO_NUMERAL.format(w.replace("⟨", "⟨ R ⟩"))))
                    found.add((line[n], note))
                    found.add((line[n], OTHER_INSTANCE.format(min(t), xs[0])))
                    found.add((line[n], PRODUCT.format(xs[0])))
                    found.add((line[n], PROPOSITIONS))
                    found.add((line[n], REACH))
                    found.add((line[n], TOO_FEW.format(w, want)))
                    found.add((line[n], UNFOLDED.format(seen[0])))
                    given = re.findall(r"(?:⟬|=) \(?([^\s.]+)", " ".join(after))
                    have += ws[k] not in "{⦃"
                    here = here.replace(".", "-")
                    if head == "Valued" and {*args[:1]} - {*names} and not told:
                    if known:
                    if takes(w, ws[k - 1], ws[k:n], kinds, names, every):
                    if x in ("+", "-", "+ᵥ")
                    inside = " ".join(ws[n + 1 : k]).replace(",", " ， ")
                    k
                    k = closing(ws, k) + 1 if ws[k] in "({⦃" else k + 1
                    k = len(ws) if ws[k - 1] == "λ" else k
                    k, depth = k + 1, depth + deeper(ws[k])
                    kinds = dict(zip(left, places(ws)[0], strict=False)) | kinds
                    lambda x, at=line[n]: x[0] != "in" and x[1] == at, code[n + 1 :]
                    module, there = prelude()[here][:2]
                    note = NATURAL.format(a, w, b, a // b * (w == "/"), *cast)
                    or first == "Type"
                    owner.replace(".", "-"), ("", owner, "mathlib." + module, owner)
                    pass  # apartness, in antt's reals
                    rest = rest[1:]
                    return short(q) if at not in here else here[at]
                    signs = parts - RELATIONS - {*"(){}⦃⦄:=→×¬↔λ", "∨₁"}
                    to and left[1] in "(:→×" or {*left} & SAMPLES or left == ["ω", ":"]
                    told = "to_uniform_space" in " ".join(after)
                    told = {*given, *(w.split(".")[0] for w in result)}
                    told |= {a for a, b in pairwise(after) if b in signs}
                    told |= {b for a, b in pairwise(after) if a in signs}
                    top.append(text[start : m.end()])
                    yield line, ARROW[0].format(shown)
                    yield line, ARROW[1]
                    yield line, ARROW[2].format(shown)
                " ".join(re.findall(r"{([^{}:=]*)}", t)).replace(",", " ").split()
                "[0-9]+ [0-9]+", f"{left[1]} {right[0]}"
                (s for s in sets() if 2 * n[s] >= most), key=lambda s: len(inside(s))
                )
                )
                )
                )
                )
                [b[2] for b in around],
                ]
                ]
                a, b = int(left[1]), int(right[0])
                a, b = sorted((places.pop(0), places.pop(0)))
                alone = {left[0], right[1]} <= {*"()=:→×", "", *RELATIONS}
                and after[:1] == ["×"]
                and left[1] != "("
                and not {"∥", "_"} & {*ws[:n], *xs}
                and parts[-1] == ""
                and parts[0] == ""
                and {*"∑∏∂"} & {*"".join(ws[:n][-9:] + ws[: opening(ws, n - 1)][-1:])}
                as_ = there if there == name else f"{there} as {name}"
                bare = {*ws[k + 1 : len(own)][:1]} <= {
                behind = k and atom(ws[k - 1]) and line[k - 1] == line[k]
                below = unfolded(head) if spelled(head) == spelled(word) else head
                beside = RELATIONS & {left[1], *ws[k : k + 1]}
                body = [*takewhile(lambda x: x not in ("λ", "if"), body)]
                body = ws[start : start + closing(["(", *ws[start:stop], ")"], 0) - 1]
                both = "×" in ws and any(map(claims, ws))
                bracket == "("
                break
                break
                break
                by_name.get(
                continue
                continue
                continue
                continue
                continue
                count += ws[n] != "{"
                count[t]["here"] += bool(held & inner)
                counted = {"Set", "Finset", "Fintype", "Finite", "card"}
                decl[1].split(),
                decl[2],
                either = "∨₁" in ws and sign != "×ₗ"
                elif both or either or {*ws} & {*"≡≢≐≭"} and sign != "≃":
                elif depth == 0 and words[k] in (*inner[1:], "，"):
                elif idle := [x for x in xs if x not in named and x != "_"]:
                elif known and (t := takers(head) & {*after}):
                elif known and claim:
                elif not nth[:1].isdigit() or then in BEHIND and w in ("#", "-#"):
                elif w == "-#" and then[:1] == "^":
                else:
                else:
                end = closing(["(", *after], 0)
                end = line + len(lines)
                f"{word} (read as {row[1]}; {alike} differ only in - _ . or capitals)"
                far[".".join([*path, ws[-1].strip("«»")])] = (m[4], ws[0])
                first = (given or [[""]])[0][0]
                for s in sets():
                found += [("", n, module, n) for n in [name, *made * ("data" in marks)]]
                found |= {name(".".join([head, *rest[:-1]])), "." + whole}
                found.add("‖◌" + w)
                found.add("∣◌∣")
                found.add("◌∣◌")
                found.add((n, IFF[0]))
                found.add((n, IFF[1]))
                found.add(row[1].split("⟬")[0])
                found.add(whole)
                found.append((lean, here, module, there))
                found.append((short(given[0][0]), short(head), *where, name))
                found.append(name)
                given = [
                given = given[-1:]
                given, gives = called(left[1])
                holds["late", m].append(name)
                if "¬" in ws[: at[-1]]:
                if (q := ".".join([*named[:n], w])) in own:
                if alone and (a < b if w == "-" else b and a % b):
                if bare and k < len(own) and wants:
                if behind and ws[k - 1] != "[" and not {"↑", "#"} & {*ws[k - 1]}:
                if bracket == "⦃":
                if colon and not re.search(r"[(){}⦃⦄λ→]", names):
                if depth == 0 and words[k] == rest[0]:
                if have < want and beside and not opens & {*ws[k : k + 1]}:
                if not gathers() and "." not in there:
                if not {*left} & {*"({⦃"}:
                if not {*xs} & {w.split(".")[0] for w in after[:end]}:
                if path.stem == "Base" and here in prelude():
                if seen and {*reach} & POINTWISE and "instance" not in marks:
                if space or short(left[1] or ":") in data | counted and claim:
                if tops and not under & {x.split(".")[0] for x in body[tops[-1] :]}:
                if w == "#" and apart:
                if w == "→" and sign not in SHORT_RIGHT:
                inner = levels.pop() if levels[1:] else []
                k += 1
                k = closing(ws, n)
                k = opening(ws, n - 1)
                k = r.index("=")
                k for k in range(len(args)) if closing(args, k) == len(args) - 1
                k, depth = n + 1, w == "#⟨"
                k, have = n + 1, 0
                left != (parts[0] == "")
                left = [*takewhile("=".__ne__, (x for x, _ in rest[n + 1 :]))]
                levels.append([])
                levels[-1].append(":" if ":" in inner or w in "}⦄" else ")")
                lines.setdefault(module, set()).add(as_)
                lines.setdefault(module, set()).update(names - own)
                lines[n:end],
                lost = lost - {word} | {f"{word} (now {new})"}
                lost.add(
                lost.add(f"{word} (antt's own; Lean's is in {by_name[word][2]})")
                lost.add(f"{word} (antt's own; Lean's is {word}')")
                lost.add(f"{word} (imported from antt's std, check that you meant it)")
                lost.add(word)
                lost.add(word)
                lost.add(word)
                m: v for m, v in lines.items() if not m.startswith("mathlib.Instances.")
                made = re.findall(r"^  (\S+) :", "\n".join(lines), re.M)
                n + 1,
                n = closing(ws, n) + 1 if ws[n] in "({" else n + 1
                named,
                names, colon, type_ = text[start + 1 : m.start()].partition(" : ")
                needs |= constants(type_, bound, name)
                nth, then = [*ws[k : k + 2], "", ""][:2]
                opened = [x for x, _ in opened]
                opened = takewhile(
                or not left
                out.append("  " * n + "pub " * bool(n) + f"mod {name} where")
                own -= {word} - {b[3] for b in brought(first)}
                pass
                paths = [[*r, s] for r in paths for s in data if s[0] == r[-1][1]]
                places.append(places.pop(0))
                places[:2], inner = [], places[:2]
                print(f"-- and {len(d[5]) - 60} more lines")
                r := [w for w, _ in rest]
                reach = ws[n + len(opened) + 1 : len(own) if w == "unfold" else None]
                return word if spelled(below) == spelled(word) else below
                rf"^ *(?:(?:{MARKS}) )*(\S+)[^:\n]* :", prim.read_text("utf-8"), re.M
                right if parts[-1] == "" else not right or inner[0] != inner[-1]
                sample |= bool(space)
                seen = [x for x in opened if short(x) in shut and wraps(x)]
                seen |= set(re.split(r"[\s(){}⦃⦄.]+", type_))
                show(name)
                shown = sign.replace("⟨", "⟨ R ⟩")
                sign, line = terms[-1][at[-1]]
                space = (
                start = next((k for k in range(n, len(ws)) if ws[k][-1] == "."), n) + 1
                stop = len(own) if n < len(own) else len(ws)
                t for t in WORD.findall(says) if t in by_name or "◌" + t in by_name
                terms.pop()
                there = there or here[here.rfind(".") + 1 :]
                to = right[0] == "→" and right[1] not in ("Ω", "Type", "Bool", "U", "(")
                to = to or right[0] == "×"
                tops = [
                typed = dict(zip(r[1:k], places([w for w, _ in own])[0], strict=False))
                under = {x.rstrip(".") for x in ws[n:start]}
                w == "λ"
                wants = (
                where = held.get(name, (module, there))
                while depth and k < len(ws):
                while k < len(ws) and (ws[k] in "({⦃λ" or ws[k] != ")" and atom(ws[k])):
                words[a], words[b] = "(", ")"
                words[inner[0]], words[inner[1]] = "(", ")"
                words[places.pop(0)] = "×"
                words[start[0]], words[n] = "(", ")"
                yield m[1], m[2] or m[4], words[0], words[-1]
                yield module, there, name
                yield n, w, names, inner[len(names) + 1 :]
                yield set(), rest[k + 1 :], outer + own + given, []
                }
            "  " * len(block)
            "\n".join(f"{r[0]}\t{r[1]}\t{r[2]}" for r in alike[:8]) or "-- none"
            "Ω (left out; import it yourself if you mean the type of propositions)"
            "， (write a pair as （ a ， b ）, and a bracket takes at most six entries)"
            # `I.re` is a field of a constant.
            # A constructor comes with its type, which stands in a block.
            # A definition into Type states something: its right side is read as a statement.
            # A projection C-to_D counts even if no set has it. The instance binders before C are C's parameters.
            # Among those that lack a word, the ones that have the last words come first.
            # An absolute value may end just before this bar.
            # An instance keeps its dash on a header's line.
            # The last argument: a name, or what its parentheses hold.
            # The shortest path to a class that the sets know.
            ("std", *file.relative_to(roots()["std"]).with_suffix("").parts)
            (k for k in range(n, -1, -1) if ws[k] == "(" and closing(ws, k) == n), 0
            (n for n in range(len(path), 0, -1) if "-".join(path[:n]) in by_name), 0
            (needs, wanted, constants(right, bound, name), path_, size, generic)
            )
            )
            )
            )
            )
            ):
            ):
            ):
            ):
            ):
            ):
            *kinds,
            *WORD.findall(" ".join(re.findall(r"λ ([^.:]*)", " ".join(ws)))),
            + f"{mark}pub from {module} use {', '.join(sorted(names))}"
            1:
            :-3
            ]
            ]
            ]
            above = ROOT / "src/Instances" / file.name
            after = ws[closing(ws, n) + 1 :]
            alike = ", ".join(near)
            and deep[last] == deep[n]
            and lines[end].startswith(" " * (depth + 1))
            and lines[last].split()[0] in (m[3], "unfolding")
            and module in types
            and module.rpartition(".")[2] not in classes
            and not (block and lines[end - 1].endswith("where"))
            and not any("-".join(path[:n]) in by_name for n in range(2, len(path) + 1))
            and not path[1].isdigit()
            and path[0] not in own
            and path[1:]
            around.append((deep[n], words(n, end)))
            around.append((depth, block[1], lines[n:end]))
            around.pop()
            around.pop()
            as_ = "-".join(path[: n - made])
            at = todo.pop()
            b[2].split()[0] for b in binders if b[0] == "⦃" and seen & {*b[2].split()}
            back = 3 if level[-1][-1] == n - 1 and level[-1][2:] else 1
            below[name.split("-to_")[0]].add(head)
            best = min(
            blocks[("Iff",), "", "std.Logic.Iff"].add(PLAIN_IFF[word])
            blocks[tuple(path[: n - 1]), mark, module].add(name)
            bound |= set(
            break
            break
            break
            by_name.get(word.replace(".", "-")),
            by_name[name] = ("", name, module, there)
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            continue
            d = declaration(*origin(*by_name.get(name, "----")[2:]))
            d = declaration(*row[2:])
            d = declaration(module, there)
            deep[last] > deep[n]
            depth += 1
            depth -= 1
            depth = len(place(module_now("mathlib." + module))[1])
            elif (
            elif name not in held:
            elif NUMERAL.fullmatch(w) and w not in names | mine and left[1] != "pub":
            elif places[1:] and places[1] == places[0] + 1:
            elif places[1:]:
            elif w == "{" and right[0][:1].isdigit() and left[1] not in names | mine:
            elif w == "→" and "↔" in level:
            elif w == "↔" and re.search(r"(^|→ )[^→:]+ → [^→]*$", " ".join(level)):
            elif w == ("unfold" if n < len(own) else "unfolding"):
            elif w in ("/", "-") and re.fullmatch(
            elif w in BEHIND and n > 1 and (atom(left[1]) or left[1][0] in "‖∣"):
            elif w.split(".")[0] not in names | mine and (want := arity(w)):
            elif word[0].isupper() and word + "'" in by_name:
            else:
            else:
            end += 1
            end += 1
            end < len(lines)
            ends = [row[1], *ends] if row[1][0] == name[0] else [*ends, row[1]]
            f"{name}: for types, write `use std.Logic.Iff`. For codes (El a), the library has:"
            for module, lean, here, there, *_ in rows(path):
            for n in range(len(named), -1, -1):
            for t in types
            for t in types & {*map(short, WORD.findall(gives)[1:3])}:
            for w in outside(gives)[1:]
            found |= {"." + r for r in rest if not r.isdigit()}
            found |= {short(p) for p in w.split("◌") if p}
            found.add("∣◌" + w)
            found.append((*order, module, there, gives, note))
            found.append((lacks, len(says), ".".join((*module, *named)), name, says))
            found.setdefault(old.replace(".", "-"), new)
            found[head].add(short(name.strip("◌").split("◌")[0]))
            found[here] = (module, there, through)
            found[name] = (f"mathlib.Instances.{home}", WORD.findall(body), far)
            given = [g for g in given if g[0] != "Coded" and {*rest} <= {*g[1].split()}]
            given = re.findall(r"⦃\S+ : (\S+)( [^⦃⦄]*)⦄", says)
            given, found = given + path, found + path
            have.add(head)
            held = held or holds[name] * (name != there)
            held = holds[module, there] + holds["late", name]
            hits = [
            hits.append(("", name, module, last))
            holds[far.get(m)].add(name)
            holds[far.get(m)].append(name)
            holds[m].append(name)
            home = file.stem if passed else f"{file.parent.name}.{file.stem}"
            if "⟬" not in w:
            if (
            if (
            if [g[1] for g in given] == [at] and len({*rest}) == len(rest):
            if [w for w, _ in own][-2:-1] == ["Type"] and "=" in (
            if any(re.search(f"(smul|action)_{kind}$", x) for x in own) and names - own:
            if at := [k for k, x in enumerate(ws) if BUNDLED.fullmatch(x)]:
            if block and lines[end - 1].endswith("where"):
            if block[: n + 1] != last[: n + 1]:
            if bracket != "⦃" and seen & {*names}:
            if claim and n >= len(own) and not NUMERAL.fullmatch(w):
            if closes and terms[1:]:
            if d and not {"record", "data", "instance"} & {*d[2]}:
            if far.get(m, ("",))[0].startswith("mathlib.Underlying."):
            if head in data and ("→" not in args or args[0] == "("):
            if head not in bound and (head in by_name or not VARIABLE.fullmatch(head)):
            if len(d[5]) > 60:
            if len(places) % 2 and words[places[0] - 1] not in stops | set("(（"):
            if line >= end:
            if module.startswith("std") and word[0].isalpha():
            if name == old or name not in moved().values():
            if name not in own:
            if name not in own:
            if names and not {*names} & {*"(){}⦃⦄=λ→", "let"}:
            if not (d and "instance" in d[2]):
            if not any("-".join(path[:n]) in by_name for n in range(2, len(path) + 1)):
            if not any(name in sets()[s][1] for s in inner):
            if not depth:
            if not rest and (
            if part and given and name.startswith(short(given[-1][0]) + "-to_"):
            if re.search(at, part) and not re.search(binds, part):
            if re.search(rf"\(\S+ : (\S+\.)?{cls} ", " ".join(d[5])):
            if rest and whole == rest[-1] and name(head) != head:
            if t[0].isupper() and t not in ascii_uppercase or t == "[X]"
            if w != inner[0]:
            if w == "Ω" and w not in names:
            if w in "{⦃∥" or deeper(w) > 0:
            if w in "}⦄" or w == "∥₁" or deeper(w) < 0:
            if w in mine and (not n or rest[n - 1][1] != at):
            if word[0].isalpha():
            if word[0].isupper() and by_name.get(word, [""])[0]:
            if words := leaf.split():
            if ws := leaf.split():
            if {"λ", "="} & {*level}:
            inner = [m for m in direct if m in sets()]
            inner = [w for w in args[min(opens_at, default=0) :] if w not in "()"]
            known = inner[:1] and inner[0] not in names and inner[0] in table()[2]
            known = known or {*inner[1:2]} & parts
            lacks = sum(not w & own for w in words)
            last += 1
            left = words[n - 1] not in before and not words[n - 1].endswith(".")
            left, right = ["", "", *ws][n : n + 2], [*ws[n + 1 : n + 3], "", ""]
            level = levels[-1]
            level.append(None if w == "J⟨" else [])
            level.append(w)
            level[-1] = []
            level[-1].append(n)
            lines = {
            lines[module] = wanted
            lines[module].add(there if there == as_ else f"{there} as {as_}")
            lines[prelude()[path[0]][2]].add(path[0])
            lost = lost - {word} | {f"{word} (Lean's is {leans[0][1]})"}
            lost = lost - {word} | {f"{word} (write {' or '.join(ends[:3])})"}
            lost.add(
            lost.add("Iff.refl (only for codes; for types write Iff.rfl)")
            lost.add(f"{word} (write {row[1]})")
            made, n = False, n - 1
            maps |= {t for t in WORD.findall(says) if t[0] in "→≃"}
            mark = "unfoldable " * (word in opened and unfolds(module, there))
            module = "mathlib." + line[2:]
            module = module[: module.rfind(".")]
            more = [*more, op]
            n = top.index(sign)
            name = names_here().get((module, there), there).replace(".", "-")
            name = new
            name = there if same else f"{there} as {path[n - 1]}"
            named = [b[1] for b in around if b[1] != "_"]
            named = {w.split(".")[0] for w in after + later}
            named |= {w for w, no in zip(asked, lacks, strict=True) if not no}
            names = inner[: inner.index(":")]
            new = here.get(("mathlib." + after, there), written)
            new = {s[1] for s in among if s[0] == at} - seen
            not gathers() and there != row[1] and "." not in row[3]
            note = "; ".join(filter(None, (remark, holders(held))))
            old = top + ".".join([*module.split("."), name][-depth - 1 :])
            old.unlink()
            opens_at = [
            or ".".join(path[:2]) in own
            or not block
            or path[0] in {"", "mathlib", "std"} | used
            or word in prelude()
            order = sum(lacks), lacks[::-1], not held, len(gives)
            own = own[[w for w, _ in own].index(":") + 1 :]
            own = words(n, end)
            own |= set(WORD.findall(m[2])) - set(prelude())
            part += ws[n:end]
            pass
            passed = above.exists() and name in WORD.findall(above.read_text("utf-8"))
            path = path[:1]
            path[0] in prelude()
            path[0][:1].isupper()
            paths = [[s] for s in data if s[0] in seen and s[1] not in seen]
            print("-- " + " ".join(sorted(set(members(row[1])))))
            print("-- a constructor, or one of antt's primitives")
            print("-- none")
            print("\n".join([line for block in d[4] for line in block] + d[5][:60]))
            print("look again at:", *lost, file=sys.stderr)
            print(f"-- none; {' '.join(asked)} unfolds to {' '.join(below)}")
            print(f"-- short for {defaults()[row[2:]][1]}")
            print(f"-- {place(module)[0]}:{d[3]}")
            print(f"-- {word} is now {now(word)}")
            print(f"line {line} may not mean what it seems to: {note}", file=sys.stderr)
            print(f"{name}: `{label}` of `{owner}`")
            print(f"{name}\t{module}\t{len(set(members(name)))}\t{' '.join(inner)}")
            print(f"{old}: Lean's {new}")
            r"^pub instances (\S+) =\s*\(([^)]*)\)", text, re.M
            re.findall(
            rest = words(end, last)
            rest, depth, k = inner[1:], 0, n
            return ".".join([new, *parts[n:]])
            return binders, " ".join(top[:n]), " ".join(top[n + 1 :])
            return count
            return file, path[n:]
            return here.get(far.get(w)) or short(w)
            return instances(cls, below)
            return k
            return near
            return ops[0] if ops in shapes() else word
            return sign in "!‼"
            return word
            right = words[k + 1] not in after
            same = there.strip("«»") == path[n - 1]
            says = " ".join([*map(" ".join, d[4]), *d[5]])
            says = " ".join([*map(" ".join, d[4]), *d[5]]) if d else ""
            says = re.sub(r"⦃[^⦃⦄]*⦄", "", says)
            seen, todo = seen | new, todo + sorted(new)
            settle(level.pop() or []) if level[1:] else None
            settle(level[-1])
            signs |= set(op.split("◌"))
            start = (n, start)
            start = m.start() if not depth else start
            start = start[1]
            sys.exit(f"find.py: ANTT isn't antt's folder: {found['std']} is missing")
            t
            table()[1].get(other.get(word, word)),
            tail = ".".join([*place("mathlib." + after)[1], there])
            term, block = defaults()[row[2:]][1], row[1].removesuffix(row[3])
            terms.append([])
            terms[-1] += [(w.rstrip(".,;"), n)] * (not closes)
            terms[-1] = []
            terms[-1].append((w, n))
            there == "coded"
            top = new.removesuffix(tail) * new.endswith(tail)
            top.append(w)
            types += [found[n][3]] * len(found[n][2]) * (ws[n] == "(")
            types += [short(found[n][3][0])] * len(found[n][2])
            types = [
            types, part = types + [part] * bool(part), []
            types.append("")
            w = HIDDEN.sub("", w)
            w not in table()[2] and bool(VARIABLE.fullmatch(w))
            while n < len(ws):
            while not (path := next((r for r in paths if r[-1][1] in lost), None)):
            while rest and k + 2 < len(words) and depth >= 0:
            whole = name(w.rstrip("."))
            word in own
            words |= constants(term, set(), lambda w, b=block: name(name(b + w)))
            words |= {name(t) for t in types if not t[0].islower() and len(d[5]) < 9}
            words[level[-1].pop(-back)], words[n] = "(", ")"
            ws = [x for x, _ in terms[-1]]
            ws, n, count = TOKEN.findall(term.split(" λ ")[0]), 1, " λ " in term
            yield (
            yield [module, *line.split("\t"), "", "", ""]
            yield f"{t} (its instances are in {best})"
            yield {"mod"}, words(n, end), outer, words(end, last)
            yield {*m[2].split()}, own, outer, rest
            }
        ""
        "mathlib.Algebra.Group.Pointwise.Finset.Basic",
        "mathlib.Algebra.Group.Pointwise.Set.Basic",
        # A law of arithmetic for any type is looked up at each type that the goal shows.
        # Skip a constructor's bare row, which has a Type.con row too, and Names.*, which only re-exports.
        # The categories that share one of Lean's instances are not spellings of each other.
        # The variables of a definition's clauses have the types of its arguments.
        ("mathlib", *file.relative_to(ROOT / "src").with_suffix("").parts)
        (not d[0] <= words, -len(d[0]) - d[4] / 99, d[3]) for d in every if d[0] <= more
        (ROOT / "src/Instances").glob("*.antt"), key=lambda f: f.stat().st_size
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        )
        ) - set(prelude())
        ):
        ):
        ):
        ):
        ):
        ):
        ):
        *(d[2] for d in every if d[0] <= more and d[0] & named)
        *d[2]
        / "mathlib-antt"
        ]:
        ]:
        above = file.parent.with_suffix(".antt")
        alias = f" as {row[1]}" * (
        alike = [r for r in alike if parts & set(re.split("[._]", r[0].lower()))]
        alike = [r for r in table()[0] if r[0] and not HELPER.search(r[0])]
        alike.sort(key=lambda r: len(parts ^ set(re.split("[._]", r[0].lower()))))
        and any(g.startswith(f"Mere ({word} ") for g in gives)
        args[0] == "-s" or args[0] in ("-p", "-w", "-i", "-H", "-S") and args[1:]
        at = gives[len(head) :]
        at = rf"(?<![^\s(){{⦃]){re.escape(word)}(?![^\s)}}⦄])"
        below = [] if blocks else file.with_suffix("").glob("*.antt")
        binders += [b for t in blocks for b in parts(t)[0]]
        binders, left, right = parts(says)
        binds = rf"[({{⦃λ][^(){{}}⦃⦄:=.]*{at}[^(){{}}⦃⦄=.→]*(:|\.)|let (instance )?{at}"
        block, _, last = name.rpartition(".")
        block, decl = BLOCK.match(line), DECL.match(line)
        block, m = BLOCK.match(line), SIGNATURE.match(line)
        blocks = [" ".join(b) for b in around]
        both = own | {short(w) for b in around for w in WORD.findall(" ".join(b))}
        bound = {n for b in binders for n in b[1]}
        bound = {word, *left.split()} | KEYWORDS
        bound |= set(names.split())
        bound_later = re.findall(r"λ ([^.:]*)", " ".join(later))
        by_lean[row[0]].append(row)
        by_name.setdefault(row[1].replace(".", "-"), row)
        c in ")）｝⟩⟯⁆⟧⦌⟫⟭" for c in word
        c: {short(g[1]) for g in gives if g[0] == c} for c in ("Coded", "Mere", "Wrap")
        claim = not (marks & DEFINES or value and not {*result} & parts - {*"()"})
        closes = w in (")", "}", "⦄", "∥₁") or w[0] in "）｝⟩⟯⁆⟧⦌⟫⟭⌝"
        code = own + rest * ("mod" not in marks)
        def name(w, named=named):
        depth += (ws[k] in "({⦃") - (ws[k] in ")}⦄")
        depth = len(line) - len(line.lstrip())
        elif "◌" in w:
        elif level[-1] is None:
        elif line:
        elif not depth:
        elif not gathers():
        elif w == "∣":
        elif w in ")}⦄":
        elif w in (")", "）") or w == "⟩" and level[-1] is None:
        elif w in stops:
        elif w[0] == "‖" and start and "◌" not in w:
        elif w[0] == "∣" and level[-1] and "◌" not in w:
        elif ws[n] == "→" and ws[n - 1] not in ")}⦄":
        elif ws[n] == "→":
        elif {short(w) for w in rest} & types:
        else:
        else:
        else:
        else:
        else:
        else:
        else:
        end = 0
        end = closing(ws, n) + 1 if ws[n] in "({⦃" else n + 1
        end = line + len(lines)
        end = n + 1
        end = n + 1
        ends = [r[1] for r in table()[0] if r[1].endswith("." + name)]
        ends = w in ("→", ":", "=", "↔", "in", "λ", "，") or w[-1] in ".,;"
        ends.sort(key=lambda n: not any(w.startswith(n[: -len(name)]) for w in words))
        every = [*binders([w for w, _ in around]), *here]
        every = [d for d in every if not d[5]]
        far += [(f.stem, there) for f in below if ("", there) in declared(f)]
        far = [b[1:3] for b in brought(text) if b[0] and b[3] == there]
        far = {here: (module, there) for _, module, there, here in brought(text)}
        fields = depth if re.match(rf" *(?:(?:{MARKS}) )*record ", line) else None
        file = roots()[top].joinpath(*path[:n]).with_suffix(".antt")
        file, blocks = place(module)
        file, inner = place(through)
        for _, _, module, there, name in (s for c in bound for s in lacked(c, chosen)):
        for _, module, there, here in brought("" if inner else file.read_text("utf-8")):
        for _, name, marks, line, _, lines in declarations(file):
        for bracket, names, type_ in reversed(binders):
        for head in WORD.findall(body):
        for kind, (module, names) in SUMSETS.items():
        for leaf in (m[3] or m[5] or "").split(","):
        for leaf in (m[5] or "").split(","):
        for lean in leans
        for line, note in notes:
        for m in direct:
        for m in direct:
        for module, there, name in codes(paths, chosen):
        for n in known - {"◌∣◌", "∣◌∣"}
        for n, (w, at) in enumerate(rest * (not claim and "mod" not in marks)):
        for n, bracket, xs, (head, *args) in (b for b in here if b[3]):
        for n, name in enumerate(block):
        for n, w in enumerate(words[1:-1], 1):
        for n, w in enumerate(ws):
        for name, (module, direct, _) in sets().items():
        for name, body in re.findall(
        for old in sorted(home.glob("simp-*.json"), key=lambda f: f.stat().st_mtime)[
        for old, name in zip(names, turned(names), strict=True):
        for part in re.split(r"\n\n(?=\S)", text):
        for r in by_lean.get(lean, [])[: 1 + (lean in both)]
        for t in [*blocks, says]:
        for w in WORD.findall(text)
        for w, n in own:
        for word in given & set(words) - own:
        found += [("", d[1], module, d[1]) for d in declarations(file)]
        found = [d for ds in pool.imap_unordered(simp_lemmas, files, 50) for d in ds]
        found = [f for f in found if not f[0]]
        found = [r for r in found if p.search(r[0]) or p.search(r[1])]
        found = json.loads(kept.read_text("utf-8"))
        found = sorted(d for ds in pool.imap_unordered(stating, jobs, 50) for d in ds)
        found |= {w + "◌", "◌" + w, f"◌{w}◌"}
        found.add(short(word))
        found.append(
        found.setdefault(bare(row[1]), row)
        found.update(arrows(own))
        found[bare(name)].append(name)
        free = sum(
        generic = needs <= ARITHMETIC and bool(wanted) and " ↔ " not in says
        given = set(
        h[2:] for h in hits
        have |= new
        head = rf"^(?:pub )?mod {re.escape(name)} where\n((?:  .*\n|\n)*)"
        head = term.lstrip("@").split()[0]
        head, *rest = map(short, WORD.findall(gives))
        head, *rest = w.rstrip(".").split(".")
        head, *rest = WORD.findall(gives)
        head, *rest = WORD.findall(gives)
        held |= {m: sets()[name][2][m] for m in sets()[name][1] if m in sets()[name][2]}
        here = list(binders(ws))
        hits = [("", name, *prelude()[name][:2])]
        hits = [loose()[bare(name)]]
        hits = list(dict.fromkeys([row, *hits, *by_lean[row[0]]]))
        hits.append(row)
        home.mkdir(parents=True, exist_ok=True)
        if "-to_" in name and all(VARIABLE.fullmatch(w) for w in rest):
        if ".".join([*named, lemma]) not in members or lemma.endswith("ᵖ"):
        if ".".join(path[:2]) in labels and "-".join(path) not in by_name:
        if "◌" in n and seen >= set(n.split("◌")) - {""}
        if (
        if (
        if (
        if (
        if (below := [w if w in named else unfolded(w) for w in asked]) != asked:
        if (block, last) in declared(file) and module not in [h[2] for h in hits]:
        if (module, name) not in made and not module.startswith("Names."):
        if (name in held or part) and re.fullmatch(r"( \w[₀-₉']*)+", at):
        if (new := now(name)) != name:
        if (typed := ".".join(path[:n])) != row[1] and (near := twins()[bare(typed)])[
        if 5 * n["here"] < most:
        if above.exists() and f"\nmod {file.stem}\n" in "\n" + above.read_text("utf-8"):
        if all(w & both for w in words):
        if antt:
        if block:
        if block:
        if body.lstrip().startswith("("):
        if closes or ends:
        if cls != "_" and head not in classes:
        if d := declaration(module, there):
        if d := row and w not in bound and declaration(*origin(*row[2:])):
        if ends:
        if f"\n  {there} : " in text:
        if fields is not None and depth > fields:
        if file.exists():
        if head in bound or not head:
        if head.isdigit():
        if held := holds.get((module, there)):
        if HELPER.search(name) or {"ruleset", "instances"} & {*marks}:
        if lean
        if lean == name and not hits:
        if leans and (not row or ours and row[1] not in [r[1] for r in leans]):
        if line < end or name in KEYWORDS:
        if line.startswith("# "):
        if lost:
        if m[1] in own and "λ" not in m[2]:
        if made and n > 2:
        if made or n == 1 or word in more:
        if module in lines and wanted <= passed | lines[module]:
        if n in found and ws[n] == "(":
        if n in found:
        if name.endswith("⟬◌⟭") and (d := declaration(*row[2:])):
        if near := near or pattern("(?i)" + tail, most=8):
        if new := moved().get(".".join(parts[:n])):
        if not (block or decl and "pub" in decl[1].split()):
        if not (block or m) or m and m[3] in grammar()[0]:
        if not (name.endswith("ᶜ") and head.endswith((".category", ".instCategory"))):
        if not (row := by_name.get(name, "-"))[0] and row[2:] != (module, there):
        if not depth:
        if not far:
        if not file or declaration(module, there):
        if not line.strip() or line[depth:].startswith("--"):
        if not n:
        if not needs - {"𝟘", "𝟙"}:
        if not pattern(*args[1:]):
        if now(word) != word:
        if old == name:
        if op.strip("◌") not in own or op in own:
        if op.strip("◌") not in own:
        if ops := tuple(w for w in outside(body) if w in parts):
        if path.stem not in OTHER:
        if path[0] in own and n < 2:
        if path[n:] and path[n - 1][0].isupper() and path[n][:1].isalpha():
        if row := len(name) > 3 and loose().get(bare(name)):
        if row and row[2:] == ("mathlib." + module, general):
        if row[1] in sets():
        if row[2:] in defaults() and {row[1], row[3]} & words:
        if row[2:] in defaults():
        if sign in top[:stop]:
        if sum(lacks) <= free * (cls != "_"):
        if w == "‖" and (start is None or words[n - 1] in set("‖(（，+-*/•")):
        if w in "({⦃" and ":" in (inner := ws[n + 1 : closing(ws, n)]):
        if w in "({⦃":
        if w in ("(", "{", "⦃", "∥") or w[-1] in "（｛⟨⟮⁅⟦⦋⟪⟬⌜":
        if w in ("(", "（", "J⟨"):
        if w not in by_name and re.fullmatch("[a-zα-ω]", w)
        if word == "Iff.refl":
        if word in PLAIN_IFF:
        inner = [p for p in parts if p]
        inside = brought(re.sub(r"^ +(?=(unfoldable )?pub )", "", block, flags=re.M))
        instances(*turned(args[1:2]), turned(args[2:]))
        kind = (wants[0] or [kind])[-1]
        kinds = {x: b[3] for b in every for x in b[2]}
        lacks = [not w & {*rest, *name.split("-")[:-1]} for w in words]
        last = block
        last = end
        later = [w for w, _ in rest] * (not claim or "mod" in marks)
        leans, row = (
        left, _, body = " ".join(takewhile(str.strip, lines[:9])).partition(" = ")
        levels = [[]]
        lib = Path(antt).resolve() / "lib"
        lines = place(row[2])[0].read_text("utf-8").split("\n")[d[3] - 1 + len(d[5]) :]
        lost |= set(elsewhere(types, chosen))
        lost.add(
        lost.add(
        made = "." in row[3]
        main(sys.argv[1:])
        module += f".{block}" * bool(block)
        module = ".".join(
        module = ".".join(module_of(file))
        module = "mathlib.Rules." + file.stem
        module, text = f"mathlib.Instances.{file.stem}", file.read_text("utf-8")
        module, there = far[0][0] if whole else f"{module}.{far[0][0]}", far[0][1]
        module, there = item(row)
        module, there = item(row)
        module, there = origin(*(row[2:] if "." not in row[3] else item(row)))
        more = " These have a variable in place of one:" * bool(found)
        more = [*more, "by_default"]
        more = [*more, *({"[]", "◌∷◌"} - own)]
        most = max(n[s] for s in sets())
        mounts = {k: f"{lib}{v.rpartition('lib')[2]}" for k, v in mounts.items()}
        n
        n = closing(ws, n) + 1 if ws[n] in "({⦃" else n + 1
        n = end
        n = next(
        name = here.get((module, there), there).replace(".", "-")
        name = names_here().get((module, there), there).replace(".", "-")
        name = names_here().get((module, there), there).replace(".", "-")
        name = re.sub(r"(\.\d)+$", "", word)
        name = re.sub(r"(\.\d)+$", "", word)
        names = args[args[0] == "-s" :]
        names = re.findall(r"mod (\S+) where", block)
        names = {
        names |= {*kinds, *WORD.findall(" ".join(bound_later))}
        near = pattern(rf"(?i)(^|[.-]){tail}'?$", most=8)
        needs, seen = constants(left, bound, name), set(re.split(r"[\s(){}⦃⦄.]+", left))
        new = below[todo.pop()] - have
        or word.replace(".", "-") + "ᵖ" in table()[2]
        or word[0].isupper()
        os.dup2(os.open(os.devnull, os.O_WRONLY), sys.stdout.fileno())
        ours = row and (row[0] or row[2].startswith("std"))
        out, lost, notes = header(Path(args[1]).read_text("utf-8"), args[2:])
        out.append(
        outer = [w for a in around for w in a[1]]
        own = {*map(short, WORD.findall(says))}
        own |= given
        own |= set(levels.split())
        own |= set(made.split()) - KEYWORDS
        own |= set(WORD.findall(branch)) - set(prelude())
        own |= set(WORD.findall(m[1] or m[2] or m[3]))
        own |= {f"{names[0]}.{n}" for n in names}
        own |= {f"{n}.{b[3].strip('«»')}" for b in inside for n in names}
        own |= {m[1], *WORD.findall(m[2] or "")}
        own.add("first_of")
        own.add("Ω")
        part = "-to_" in name and not remark
        part = kept.with_suffix(f".{os.getpid()}")
        part.replace(kept)
        part.write_text(json.dumps(found, default=sorted), "utf-8")
        parts = set().union(*shapes())
        parts = set(re.split("[._-]", name.lower()))
        pass
        passed = {here for marks, *_, here in brought(text) if marks}
        path = [*path[: len(m[1] or m[3] or "") // 2], *filter(None, [m[2]])]
        path = word.rstrip(".").replace("«", "").replace("»", "").split(".")
        Path(os.environ.get("XDG_CACHE_HOME") or Path.home() / ".cache")
        path_ = ".".join([module, *named, lemma])
        paths = [*lines.items(), *((k[2], v) for k, v in blocks.items())]
        paths = {f"{m}.{w.split()[0].replace('-', '.')}" for m, v in paths for w in v}
        print(
        print("-- no instance has every word." + more)
        print("-- none")
        print("\n".join(out))
        print()
        print(__doc__, end="")
        print(f"    from {module} use {name}")
        print(f"    from {module} use {there}" + f"    -- {note}" * bool(note))
        print(f"-- and {len(found) - 400} more, left out")
        print(f"and {len(found) - 40} more; add a word to narrow")
        print(f"and {len(found) - 60} more; name a type to narrow")
        print(f"and {len(found) - most} more")
        print(f"from {module} use {there}{alias}")
        print(f"{here.get((module, there), there)} : {gives}")
        print(f"{lean or '-'}\t{here}\t{module}")
        print(f"{name}: no such name; nearest:")
        print(f"{row[0] or row[1]}: {row[1]}")
        print(here.get((module, name), name), says[:200] + "…" * (len(says) > 200))
        QUOTED, lambda m: '""' if m[1] else "0" * (m[0][0] == "b"), text, flags=re.M
        r"[({⦃]([^(){}⦃⦄:=λ]+?) : |λ([^.:]*)|let (?:instance )?(\S+)", text
        r"^ *(\S+)", lambda m: ", " * (m[1] in starts) + m[0], text, flags=re.M
        r"^( *)(?:pub )?mod (\S+) where$|^( +)(?:unfoldable )?pub from (\S+) use((?:.|\n {6})*)",
        re.M,
        result = " ".join(ws).rpartition("→ ")[2].split() or [""]
        result = (places(kind) if head in names else called(head))[1]
        return "mathlib", *file.relative_to(ROOT / "src").with_suffix("").parts
        return "Type" in kind[-2:] or head not in names and head[0].isupper()
        return "unfoldable" in d[2]
        return 0
        return [(*map(set, d[:3]), *d[3:]) for d in found]
        return [(w, n + 1) for n in range(a, z) for w in TOKEN.findall(lines[n])]
        return [], []
        return bool(re.search(BEHIND[sign], " ".join(last + result)))
        return False
        return found
        return found
        return head[0].isalpha() and "." in head or head in "πI"
        return item(table()[2][here[: here.rfind(".")].replace(".", "-")])
        return next(
        return next((k for k in range(n - 1, -1, -1) if ws[k] == ws[n][0]), n)
        return prelude()[here][2], here
        return print(
        return row[1] if row else short(w)
        return seen
        return SHORT[row[1]]
        return sign == "⁻¹"
        return w in ")⟧⟯⌋⌉" or not (w in parts or w[-1] in ".,;" or section)
        rf"^ *(?:(?:{MARKS}) )*(\S+)(?: {{([^}}:]*)}})?(?: \(.*\))? :", text, re.M
        row = by_name.get(w.replace(".", "-"))
        row = by_name.get(w.replace(".", "-"))
        row = by_name["-".join(path[:n])]
        s for m in list(lines) if m.startswith("mathlib.Instances.") for s in lines[m]
        says = " ".join(" ".join(lines).split()[len(marks) + 1 :])
        says = HIDDEN.sub("", " ".join(" ".join(lines).split()[len(marks) + 1 :]))
        section = "◌" in w and w not in table()[2] and w not in prelude()
        seen, todo = {start}, [start]
        short(r[1])
        simp_set(" ".join(args[1:]))
        size = len(WORD.findall(left))
        starts.add(m[1])
        stated(turned(args[1:]))
        sys.exit(__doc__.rstrip())
        sys.exit(f"find.py: not a pattern: {e.pattern}: {e}")
        sys.exit(f"find.py: {e}")
        sys.exit(f"find.py: {found['std']} is missing; name antt's folder in ANTT")
        sys.stdout.flush()
        tail = re.escape(name.split(".")[-1])
        text = file.read_text("utf-8")
        text = re.sub("(?m)^  ", "", "".join(re.findall(head, text, re.M)))
        text = within(module)
        text,
        todo += new
        types = {
        types = {short(w.strip("◌").split("◌")[0]) for v in lines.values() for w in v}
        value = result[0] in VALUES or "Type" in kinds.get(result[0], ())
        w
        w = m[0]
        wanted = {
        wants = places(kinds.get(before, [])) if before in names else called(before)
        while (
        while around and around[-1][0] >= depth:
        while around and deep[n] <= around[-1][0]:
        while end < len(lines) and deep[end] > deep[n]:
        while last < len(lines) and (
        while lost := below(cls, data) - (seen := below(cls, given)) & known:
        while places:
        while todo:
        whole = far[0][0].split(".")[0] in (*roots(), "Prim")
        word in "<≤>≥∈∉∣⊆⊂⊇⊃≈∥"
        ws, line = [w for w, _ in code], [n for _, n in code]
        ws, line = [w for w, _ in own], [n for _, n in own]
        yield from members(m) if m in sets() else [m]
        {"Finset-nsmul", "Finset-zsmul"},
        {"Set-has_nsmul", "Set-has_zsmul"},
        }
        }
        }
    """(line, note) for each arrow between types that has a statement as a side, or that stands left of →."""
    """(line, what may be misread there), the classes that are bound at a type of the library, and whether Ω stands for a sample space."""
    """(marks, module, name there, name here) for each name on a header's lines."""
    """(marks, words of the statement, of the blocks around it, and of its clauses), each word with its line."""
    """(named blocks, name, marks, line, lines of the blocks around, lines of the statement)"""
    """(place, bracket, names, words of the type) for each binder among the words."""
    """A set and the sets that it holds, at any depth."""
    """A whole path, with the module at its head as it is called now."""
    """Each set of instances: its module, its members, and where the module has them from."""
    """For the module and name of each definition that fills in Lean's default arguments: Lean's name, and the term."""
    """How many arguments a call must have, for a name whose last ones Lean can leave out; else 0."""
    """How many brackets the word opens, less those that it closes."""
    """Measure MeasurableSpace MeasureSpace ProbabilityMeasure FiniteMeasure Kernel Pmf
    """module mod where use from open as unfold unfolding mutual infix infixl infixr elim let
    """places() of a library name's type, with its blocks' binders; ([], []) if it isn't found."""
    """Prints a ruleset of the lemmas whose left side has only the statement's words, or words that those lemmas bring in."""
    """Rows (Lean's name, name here, module, name there), and the rows by each of their names."""
    """Rows of names/instances.tsv: the name in its module, the type that it gives, a remark."""
    """simp_lemmas of every file, cached in the user's cache folder until a file that they come from changes."""
    """Tells `∣ x ∣`, `a ∣ b` and `∣ p ∣₁` apart, and puts brackets and `×` for them and for `‖ x ‖`."""
    """The binders of a statement as (bracket, names, type), the side that simp looks for, and the other."""
    """The classes of the hierarchy to which no instance leads from the classes and types among the words."""
    """The classes whose instances are data, and the wrapper types."""
    """The coded instances of the given types (paths, not classes) that the chosen sets lack."""
    """The declarations of a file whose statement, with its blocks, has each word."""
    """The file of a module, and the named blocks in it that lead to the module."""
    """The files of the library under a folder, with those of the library coded."""
    """The head of the body of an abbreviation, a name or its one operator; else the word itself."""
    """The header's lines, and the words for which nothing was found."""
    """The last part of a name, with no opening bracket and no mark of a code or a category."""
    """The lemmas that the sets under Rules name by their paths."""
    """The members of a file's sets for simp: words on the left, classes asked, words on the right, path, size of the left side, whether it is a law for any type."""
    """The missing instances without which antt ignores a binder of cls."""
    """The module and the name to import for a row: a field or a constructor comes with its type."""
    """The name here of each (module, name there)."""
    """The names and operators in a text, each in one spelling."""
    """The names here, grouped by their spelling without dashes, dots, underscores and capitals."""
    """The names that also have a form with an instance of the class in brackets."""
    """The new module for each module that has changed."""
    """The new name for each name that has changed, by the old one with dashes for its dots."""
    """The operators that stand for each of Lean's names."""
    """The operators whose parts stand among the words, in order and between fitting neighbors."""
    """The parts of the name under which users import the file."""
    """The place at which the argument begins that ends at n."""
    """The place of the bracket that closes the one at n."""
    """The rows by their names here, without dashes, dots, underscores and capitals."""
    """The rows of a table, each behind the module that the last '# M' line names."""
    """The sets that name an instance, behind the smallest whole sets that hold them."""
    """The text of a module: its file, or what the file's blocks of that name hold."""
    """The types most of whose instances the chosen sets lack, each with a set that has them."""
    """The ways in which a statement can write a word, each by its last part."""
    """The word's new name, or the word."""
    """The words of each operator, in order."""
    """The words of the type of each explicit argument that a type shows, and those of its result."""
    """The words that are no names, and those that open a bracket."""
    """The words that stand outside all round brackets."""
    """Two lists of (class, simpler class, module, name there, name in a set) for the instances from one class
    """What two much-used modules pass on: module, name there, and the module that passes it."""
    """Where a name that a module passes on is declared."""
    """Whether a file can use the set alone."""
    """Whether the library's headers have blocks that gather the names T.x."""
    """Whether the module lets a file unfold the name."""
    """Whether the operator could be meant for the last argument of the call before it; before is the word in front of that."""
    """Whether the type stands for one of its arguments, or for functions or pairs."""
    """Whether the word is a relation, a predicate, or a class of proofs."""
    "A → B ↔ C is A → (B ↔ C), unlike Lean's: write the parentheses",
    "A ↔ B → C is (A ↔ B) → C, unlike Lean's: write the parentheses",
    "aliases",
    "casts",
    "fields",
    "finset": (
    "instances",
    "labels",
    "levels",
    "M →ₗ⟨ R ⟩ N → P is (M →ₗ⟨ R ⟩ N) → P, unlike Lean's, and so for the other arrows: write the parentheses",
    "noinst",
    "notation",
    "set": (
    "{0} takes the statement beside it as one of its sides: put it in parentheses with its two types",
    "¬ A {0} B is (¬ A) {0} B: to deny that there is one, write IsEmpty (A {0} B)",
    "≃ ≃* ≃+ ≃+* ≃+*o ≃ₜ* ≃ₜ+ ≃ᵢ ≃ᵈ ≃ᵤ ≃ₜ ≃ₕ ≃ᵐ ≃o ↪o →+*o →ᵈ ×ₗ ⊕ₗ".split()
    # `Equiv.symm e` tells that `e` is an `α ≃ β`.
    # `first_of` is antt's tactic, and beside `untag` the lemma of `Base.Codes.Inductive`.
    # `real_simps` has the laws for any type at ℝ, and `polynomial_simps` those of 𝟘 and 𝟙 at `R [X]`.
    # A section, `◌∈ᵖ s` or `x +◌`, lacks the places that it fills.
    # A type's name that one declaration binds as a variable may be meant by another.
    # One round more, with what the lemmas on the statement's own names leave.
    # The types that the names take and give count too: eval speaks of `R [X]`, and ℂ of ℝ.
    (parts, opens), (data, shut) = grammar(), classes()
    )
    )
    )
    )
    )
    )
    )
    )
    ),
    ),
    ):
    ):
    ):
    ):
    ):
    ]
    ]:
    _, by_lean, by_name = table()
    _, by_lean, by_name = table()
    _, by_lean, by_name = table()
    _, by_lean, by_name = table()
    _, here, module, there = row
    above = [s for s in sets() if whole(s) and inside(s) & {*direct}]
    after = {w for p in split for w in p[1:]} - starts | set(")=→:×,")
    apart = "◌#◌" in text
    arrows = [n for n, w in enumerate(top[:stop]) if w in ("→", ":")]
    asked = [w for w in asked if w != "_"]
    before = {w for p in split for w in p[:-1]} - ends | set("(=→:×,¬") | {"in"}
    below, have = defaultdict(set), set(words)
    binders, depth, start, top = [], 0, 0, []
    blocks = " ".join(" ".join(b).rpartition(" where")[0] for b in d[4])
    blocks = r"^mod \S+ where\n(?:\n?  +(?:unfoldable )?pub (?:use|from|mod) .*\n(?:   .*\n|  }\n)*)+"
    both = {lean for lean, _ in defaults().values()}
    bound = bound | set(" ".join(a + b for a, b in inner).replace("(", " ").split())
    bound = {
    by_lean, by_name = defaultdict(list), {}
    by_name, first = table()[2], text
    by_name, here = table()[2], names_here()
    classes = lacking(words | maps | {"ℕ"} & set(WORD.findall(text)))
    classes = {r[2].split()[0] for r in table_}
    classes |= {"SmallCategory", "LargeCategory"} if cls == "Category" else set()
    clause = place(row[2])[0].read_text("utf-8").split("\n")[d[3] - 1 + len(d[5])]
    coded = (f for f in (ROOT / "coded/src").rglob("*.antt") if f.stem != "Lib")
    d = row and declaration(*row[2:])
    dashed = word.replace(".", "-")
    data = {short(g[0]) for g in gives} & of["Coded"] - of["Mere"]
    decls = list(declarations(file))
    deep = [len(x) - len(x.lstrip()) if x.strip() else 999 for x in lines]
    def atom(w):
    def below(start, among):
    def name(w):
    def settle(places):
    def words(a, z):
    depth = 0
    elif args[0] == "-H":
    elif args[0] == "-i":
    elif args[0] == "-p":
    elif args[0] == "-s" and len(args) == 1:
    elif args[0] == "-S":
    elif args[0] == "-w":
    elif re.fullmatch("--?[a-zA-Z]+", args[0]) and not (
    else:
    else:
    end = 0
    every = [d for d in all_simp_lemmas() if not d[1] & classes]
    except (OSError, UnicodeError) as e:
    except BrokenPipeError:
    except re.error as e:
    far = {b[3]: b[1:3] for b in brought(text)}
    file, blocks = place(module)
    file, blocks = place(module)
    file, words = job
    files = (ROOT / "names/renamed.tsv", ROOT / "names/renamed-later.tsv")
    files = sorted((ROOT / "src").rglob("*.antt"))
    Filtration StandardBorelSpace BorelSpace OuterMeasure SignedMeasure""".split()
    for (block, mark, module), names in sorted(blocks.items()):
    for *_, module, name, says in found[:40]:
    for *_, module, there, gives, note in found[:60]:
    for _ in range(5):
    for _, _, module, _, _, general, term, *_ in rows(ROOT / "names/defaults.tsv"):
    for _, lean, label, owner, module, *_ in rows(ROOT / "names/fields.tsv"):
    for _, name, _, _, term, *_ in rows(ROOT / "names/notation.tsv"):
    for _, old, _, new, *_ in rows(ROOT / "names/aliases.tsv"):
    for block in re.findall(blocks, text, re.M):
    for branch in re.findall(r"[\[|]([^\[|↦]*)↦", text):
    for data in (usual, every):
    for file in sorted(
    for file in sorted((ROOT / "src/Instances").rglob("*.antt")):
    for file in sorted((ROOT / "src/Rules").glob("*.antt")):
    for file in sorted(roots()["std"].rglob("*.antt")):
    for file in sources("Base") if hits else []:
    for k in range(n, len(ws)):
    for lean, here, module, _ in found[:most]:
    for levels in re.findall(r"^ *(?:pub )?mod(?:ule)? \S+ {([^}:]*)}", text, re.M):
    for line in path.read_text("utf-8").split("\n")[1:] if path.exists() else []:
    for m in re.finditer(
    for m in re.finditer(
    for m in re.finditer(
    for m in re.finditer(r"[({⦃]|[)}⦄]|[^\s(){}⦃⦄]+", text):
    for m in re.finditer(r"^ *(\S+) ([^:\n]*?) ?=(?: |$)", text, re.M):
    for m in sets()[name][1]:
    for m in USE.finditer(text):
    for made in re.findall(r"^ +((?:[^\s(){}⦃⦄=→.λ]+ )+): ", text, re.M):
    for marks, own, around, rest in statements(text):
    for module, name, after, there, written in listed:
    for module, there, gives, *_ in rows(ROOT / "names/instances.tsv"):
    for module, there, gives, *_ in rows(ROOT / "names/instances.tsv"):
    for module, there, gives, *_ in table_:
    for module, there, gives, remark, *_ in rows(ROOT / "names/instances.tsv"):
    for module, there, gives, remark, *_ in rows(ROOT / "names/instances.tsv"):
    for n in range(len(parts), 1, -1):
    for n in range(len(path) * (top in roots()), 0, -1):
    for n, line in enumerate(lines):
    for n, line in enumerate(lines):
    for n, w in enumerate(words):
    for n, w in enumerate(words):
    for n, w in enumerate(ws):
    for name in blocks:
    for name in set().union(*(inside(s) for s in sets() if whole(s))):
    for name in sorted({row[1] for row in table()[0]}):
    for name, (_, direct, far) in sets().items():
    for name, (_, direct, far) in sets().items():
    for name, (module, there, _) in prelude().items():
    for name, parts in zip(names, split, strict=True):
    for name, row in table()[2].items():
    for named, lemma, marks, _, around, lines in decls:
    for named, name, marks, line, around, lines in declarations(file):
    for names in re.findall(r"[({⦃]([^(){}⦃⦄:=λ]+?) : ", text):
    for op in operators(["(", *words, ")"]):
    for p in map(re.compile, patterns):
    for path in sorted((ROOT / "names").glob("*.tsv")):
    for row in [r for r in hits if r[2:] in defaults()]:
    for row in hits:
    for row in sorted(found, key=lambda r: bool(HELPER.search(r[0]))):
    for row in table()[0]:
    for row in table()[0]:
    for sign in ("↔", "≡"):
    for t, n in count.items():
    for through in ("mathlib.SolverAdapter.Calls", "mathlib.Prelude.Base"):
    for w in [*WORD.findall(text), *operators(["(", *WORD.findall(text), ")"])]:
    for w in WORD.findall(text):
    for w in {w for w in words if "◌" in w} - known:
    for w, n in [*words, (")", 0)]:
    for word in lost & set(words):
    for word in set(words) - own - set(prelude()):
    for word in set(words) - own:
    for word in sorted({*words, *more} - set("(),") - signs - KEYWORDS):
    for word in words:
    for word in {w for w in own - starts if w[0].isupper() and w in prelude()} - used:
    found += [(lean, here, module, here.split(".")[-1]) for lean, here, module in given]
    found = [("", name, module, name) for name, (module, *_) in sets().items()]
    found = []
    found = [d[2] for d in found if here.get(tuple(d[2].rsplit(".", 1))) not in loops]
    found = [r for r in table()[0] if not HELPER.search(r[0] + " " + r[1])]
    found = defaultdict(list)
    found = defaultdict(set, {"Prod": {"×"}, "Nat": {"ℕ"}, "Int": {"ℤ"}, "Not": {"¬"}})
    found = rows(ROOT / "names/defaults.tsv")
    found = rows(ROOT / "names/renamed.tsv")
    found = set()
    found = set()
    found = sorted(
    found = {
    found = {k: ROOT / v / "src" for k, v in mounts.items()}
    found = {}
    found = {}
    found = {}
    found, bound, sample = set(), set(), False
    found, here = [], {r[2:]: r[1] for r in table()[0]}
    found, types, n = {b[0]: b for b in binders(ws)}, [], 0
    found, types, part, n = {b[0]: b for b in binders(ws)}, [], [], 0
    found.sort()
    gathered()  # before the workers fork, so that they share it
    given = [b[3][0] for b in binders_ if b[1] == "⦃" and b[3][1:2] == kind[:1]]
    given = re.findall(r"^\| `(.+?)` \| `(.+?)` \| `(.+?)` \|", text, re.M)
    given = set(re.findall(r"⦃\S+ : (\S+)", text))
    given, found = [s for s in usual if s[4] in have], []
    gives = (r[2] for r in rows(ROOT / "names/instances.tsv"))
    gives = [WORD.findall(r[2]) for r in rows(ROOT / "names/instances.tsv")]
    have = {m for s in chosen for m in members(s)}
    head = last[len(last) > 1]
    held = {}
    here = names_here()
    here = {r[2:]: r[1] for r in table()[0]}
    here, found = {r[2:]: r[1] for r in table()[0]}, {}
    hits = list(by_lean.get(name, []))
    hlevel assumption reify grind_qf steps only""".split()
    holds = defaultdict(list)
    holds, count = defaultdict(set), defaultdict(lambda: defaultdict(int))
    home = (
    homes = {w.rpartition(".")[0] for w in lean.values() if short(w)[:1].islower()} - {
    if "[" in words and re.search(r"(?<!elim )(?<!\S)\[ [^\[\]|↦]*\]", text):
    if "reify" in words and "by_default" in by_name:
    if "untag" not in words:
    if (row := by_name.get(name.replace(".", "-"))) and row[2:] not in [
    if antt := os.environ.get("ANTT"):
    if chosen := (wanted | own) & sets().keys():
    if d := declaration(module, there):
    if d and "abbrev" in d[2]:
    if file.is_relative_to(ROOT / "src"):
    if head not in kinds:
    if head not in names:
    if last[0] in "‖∣" or "↑" in head:
    if len(found) > 400:
    if len(found) > 40:
    if len(found) > 60:
    if len(found) > most:
    if len(last) > 1:
    if name in PLAIN_IFF:
    if not (d := row and declaration(*row[2:])) or not {"abbrev", "unfoldable"} & {
    if not (d := row and declaration(*row[2:])):
    if not (d := row and declaration(*row[2:])):
    if not all(any(s in text for s in w) for w in words):
    if not args or args[0] in ("-h", "--help"):
    if not BEHIND[sign]:
    if not found or found[0][0]:
    if not found:
    if not found["std"].is_dir():
    if not hits and bare(name) in loose():
    if not hits and name in prelude():
    if not hits:
    if not members:
    if prelude().get(here, ())[:2] == (module, there):
    if prim.exists():
    if real or "[X]" in words:
    if row and row[1] in SHORT:
    if sample and "Ω" not in own:
    if set("，（") & set(words) - signs:
    if there.startswith("."):
    if word not in by_lean:
    if ws[n] == ")":
    if ws[n][0] in "‖∣":
    in do λ Type 𝕀 𝔽 coe fcoe tcoe hcom com at with depth rw simp search grw cc omega grind
    inner = re.findall(r"λ([^.:]*)|[({⦃]([^(){}⦃⦄:=λ]+?) : ", text)
    inner = set().union(*map(inside, chosen))
    inner = set().union(*map(inside, chosen))
    inner, result = places(TOKEN.findall(" ".join(d[5]).partition(" :")[2]))
    jobs = [(file, words) for file in sources()]
    kept = home / f"simp-{hashlib.sha256(repr(marks).encode()).hexdigest()[:16]}.json"
    kept = word in by_lean or by_name.get(dashed, "--")[1] == word
    kind = kinds.get(head, [""])
    known = {*table()[2], *prelude()}
    known = {c for s in given for c in s[:2]}
    labels = {f"{r[3]}.{r[2]}" for r in rows(ROOT / "names/fields.tsv")}
    last = ()
    lean = {r[1]: r[0] for r in table()[0] if r[1] in words}
    leans = {word, by_name.get(word.replace(".", "-"), "-")[0]}
    leans |= {lean for (_, x), (lean, _) in defaults().items() if x == word}
    leans |= {n for n, of in signs().items() if short(word) in {*of, short(n)}}
    least = [s for s in above if inside(s) & {*above} == {s}]
    lines, around = text.split("\n"), []
    lines, around, fields = file.read_text("utf-8").split("\n"), [], None
    lines, blocks, lost, signs = defaultdict(set), defaultdict(set), set(), set()
    listed = [r[1:6] for file in files for r in rows(file) if r[2]]
    loops = LOOPS | (LOOPS_ON_INTEGERS if "ℤ" in words else set())
    lost |= {f"{p} (now {now(p)})" for p in paths if now(p) != p}
    made = {(r[0], r[1].split(".")[1]) for r in listed if "." in r[1]}
    maps = set()
    marks = [(f, f.stat().st_mtime_ns) for f in [*files, *tables, Path(__file__)]]
    members = {w for s in sets for w in WORD.findall(s)}
    members |= {w[len(module) + 1 :] for w in gathered() if w.startswith(module + ".")}
    mine = {m[3] for m in map(SIGNATURE.match, text.split("\n")) if m}
    module = ""
    module = ".".join(
    module = module_of(file)
    more = words.union(*(d[2] for d in every if d[0] <= words and d[0] & named))
    more |= {"𝟘", "𝟙"} & set().union(
    mounts = json.loads((ROOT / "antt-project.json").read_text("utf-8"))["mounts"]
    named = {w for w in words if w[0].isalpha() or w[0] == "."} - set("ℝℂℤℚ")
    names = [
    names = [n for n in {*table()[2], *prelude()} if "◌" in n]
    notes, bound, sample = doubts(text)
    of = {
    opened = re.findall(r"unfolding (.*(?:\n {4}.*)*)|unfold (.*?) in", text)
    opened = set(WORD.findall(" ".join(a + b for a, b in opened)))
    other = {r[1]: r[3] for r in rows(ROOT / "names/aliases.tsv")}
    out = [f"from {m} use {', '.join(sorted(lines[m]))}" for m in sorted(lines)]
    outer = places([w for w in TOKEN.findall(blocks) if w not in ("pub", "mod")])[0]
    own = {".".join([*d[0], d[1]]) for d in decls}
    own = {here for *_, here in brought(text)} | used
    own |= set(re.findall(r"^ *(?:pub )?(?:ruleset|instances) (\S+)", text, re.M))
    parts = file.relative_to(ROOT / "coded/src").with_suffix("").parts
    parts = path.split(".")
    parts = {*"({⦃}⦄:=¬|←", "then", "else"}.union(KEYWORDS, *shapes())
    path = []
    paths = set(re.findall(r"(?:from|use) (mathlib\.\S+)", text))
    prim = roots()["std"].parent.parent / "crates/antt-elab/prelude/Prim.antt"
    print("ruleset fitting = (" + ",\n    ".join(found[:400]) + ")")
    r"^((?:unfoldable |pub )*)(?:use (\S+?)\.\{([^}]*)\}|from (\S+) use((?:.|\n )*))",
    r"Coded|Decidable.*|Fintype|Unique|Invertible|Is(Prop|Set)|Category|Listed"
    re.M,
    readme = ROOT / "names/README.md"
    real = "ℝ" in words and not words & CARRIERS and "Add" in lacking(given)
    rest = [f"{s} ({sets()[s][0]})" for s in shown]
    return "; ".join([", ".join(least) or "in no all_ set", *rest]) if direct else ""
    return "mathlib", "Base", *parts
    return (
    return [*(ROOT / "src" / below).rglob("*.antt"), *coded]
    return [now(word) for word in words]
    return [s for s in found if s[4] in held], found
    return any("unfoldable" in b[0] for b in brought(within(module)) if b[3] == there)
    return binders, " ".join(top), ""
    return bool(re.search(BEHIND[sign], " ".join(kind + given * (kind[0] in names))))
    return bool(re.search(r" = (\w|.* [→×] .*)$", clause))
    return bool(re.search(r"^(pub )?mod [A-Z]\S* where$", text, re.M))
    return file and declared(file).get((".".join(blocks), there))
    return found
    return found
    return found
    return found
    return found
    return found
    return found
    return found
    return found
    return found
    return found
    return found
    return found
    return found | {"mathlib": ROOT / "src", "coded": ROOT / "coded/src"}
    return found, by_lean, by_name
    return found.union(*(signs().get(lean, ()) for lean in leans))
    return here | {(v[2], k): here.get(v[:2], k) for k, v in prelude().items()}
    return len(ws) - 1
    return max(usual, default=0)
    return module, there
    return module, there.split(".")[0]
    return n
    return name.startswith("all_") or name == "real_analysis"
    return None, []
    return out, sorted(lost), notes
    return outer + inner, result
    return parts, {p[0] for p in shapes() if p[1:]}
    return path
    return re.sub(r"[-_.]", "", name).lower()
    return set(re.findall(r"(?<=[( ])mathlib\.[^\s,()]+(?=[,)])", " ".join(texts)))
    return sorted(found), bound, sample
    return sum(c in "(（｛⟨⟮⁅⟦⦋⟪⟬" for c in word) - sum(
    return text
    return text.split()
    return types, part
    return word
    return word if kept else renamed().get(dashed) or module_now(word)
    return word[0] if word in ("⊆ₗ", "⊂ₗ") else word
    return words, found
    return {(".".join(d[0]), d[1]): d for d in declarations(file)}
    return {("mathlib." + r[2], r[3]): (r[1], r[6]) for r in found}
    return {*below, "Add"} - have
    return {ALIKE.get(w, w) for w in found} - PLAIN
    return {c for c in data if not IDLE.fullmatch(c)}, shut
    return {f"mathlib.{r[1]}": f"mathlib.{r[3]}" for r in found if r[3] and not r[2]}
    return {name}.union(*(inside(m) for m in sets()[name][1] if m in sets()))
    return {tuple(filter(None, n.split("◌"))) for n in names} | {("→",), ("×",)}
    row = (by_lean.get(word) or [by_name.get(word.replace(".", "-"))])[0]
    row = table()[2].get(word.replace(".", "-"))
    row = table()[2].get(word.replace(".", "-"))
    row = table()[2].get(word.replace(".", "-"))
    seen, found = set(words), list(found & known)
    sets = re.findall(r"^pub ruleset \S*(?:simps|entries) =\s*\(([^)]*)\)", text, re.M)
    shown = [s for s in direct if s not in least and not INNER.fullmatch(s)]
    shut = {t for t in of["Wrap"] if t[0].isupper() and t[1:] and t != "Set"}
    split = [n.split("◌") for n in names]
    start = None
    starts = KEYWORDS - {"λ"}
    starts, ends = {p[0] for p in split}, {p[-1] for p in split}
    stop -= arrows[-1] + 1 if arrows else 0
    stop = top.index("λ") if "λ" in top else len(top)
    stops = set("=→:×,，≡↔≢≤<∈") | {"∨₁", "in"}
    table_ = list(rows(ROOT / "names/instances.tsv"))
    tables = [*sorted(ROOT.glob("names/*")), *sorted(roots()["std"].rglob("*.antt"))]
    terms = [[]]
    text = (ROOT / "src/Data/Finset/Card.antt").read_text("utf-8")
    text = file.read_text("utf-8") if file else ""
    text = re.sub(
    text = re.sub(
    text = re.sub(blocks, "", text, flags=re.M)
    text = re.sub(r"([{⦃;] *|^ +)[^\s{⦃;]+ =(?= |$)", r"\1 =", text, flags=re.M)
    text = re.sub(r"[{⦃][^\s{}⦃⦄]+ = ", "(", text)
    text = re.sub(r"^use .*|--.*", "", USE.sub("", text), flags=re.M)
    text = re.sub(r"Type \((?:[^()]|\([^()]*\))*\)|{[^{}:=]*}", "Type", text)
    text = readme.read_text("utf-8") if readme.exists() else ""
    text = text.translate(str.maketrans("{⦃}⦄", "(())"))
    text = USE.sub(lambda m: "\n" * m[0].count("\n"), text)
    text, found = file.read_text("utf-8"), []
    text, found = file.read_text("utf-8"), []
    texts = [f.read_text("utf-8") for f in (ROOT / "src/Rules").glob("*Simps.antt")]
    to another at any type: those in some set, and all."""
    todo = list(have)
    top = top[arrows[-1] + 1 :] if arrows else top
    top, *path = CODED.sub("coded.", module).split(".")
    try:
    types = {short(w) for w in words}
    used = set(re.findall(r"^use .*?([^\s.]+)$", text, re.M))
    usual = [k for k, t in enumerate(types, 1) if t in ("Measure", "SummationFilter")]
    usual, every = ([s for s in x if s[1] in classes()[0]] for x in steps())
    wanted = {
    while "(" in text and text != (text := re.sub(r"\([^()]*\)", "", text)):
    while n < len(ws):
    while n < len(ws):
    while todo:
    with Pool(min(8, len(os.sched_getaffinity(0)))) as pool:
    with Pool(min(8, len(os.sched_getaffinity(0)))) as pool:
    with suppress(OSError):
    with suppress(OSError, ValueError):
    word = re.split(r"(?<=\w)[.-](?=[\w«])", word)[-1].strip("«»")
    word = re.sub(r"^([A-Z]\w*[a-z])ᶜ$", r"\1", word)
    word = word.rstrip("⟨⟬[").removesuffix("ᵖ") or word
    words = constants(text, bound - {"π"}, name)
    words = re.findall(r"[(),]|[^\s(),;]+", text)
    words |= homes | {s for w in homes for s in signs().get(w, ())}
    words |= {"Finset.univ"} if {"∑", "∏"} & set(text.split()) else set()
    words |= {"ℝ"} if "ℂ" in words else set()
    words |= {"ℝ"} if "ℝ" in text else set()
    words |= {"≃"} if "Equiv" in homes else set()
    words |= {s for w in lean.values() for s in signs().get(w, ())}
    words |= {short(w) for w in words}
    words |= {w for sign in words & WIDER.keys() for w in WIDER[sign].split()}
    words, classes, named = [spelled(w) for w in asked], spelled(cls), set()
    words, found = bars(words)
    words, found, level = list(words), set(), [[]]
    words, here = [spelled(w) for w in asked], {r[2:]: r[1] for r in table()[0]}
    ws = TOKEN.findall(" ".join([*map(" ".join, d[4]), *d[5]]))
    }
    }
    }
    }
    }
    }:
"""
"""Find names and instances of the library.
# -H doesn't treat these classes as data: it gives no binder notes and adds no steps for them.
# Copyright 2026 Anthropic PBC
# How a file writes a name that one of its blocks hides.
# Lean's → doesn't join the right side of these.
# Lemmas on these are often stated for a more general form.
# On types these are std.Logic.Iff's; the library's Iff-rfl and its kin are for codes (El a).
# Postfix signs that bind tighter than a call in Lean, each with a pattern for the types it applies to (empty: it applies to a type).
# SPDX-License-Identifier: Apache-2.0
# The paths under Base that lead into the library coded
# Their left side computes to the right, at any type or at ℕ and ℤ, so simp would go on forever.
# With the dilation alone, n • s for n in ℕ or ℤ isn't Lean's sumset. With both, antt refuses it.
#!/usr/bin/env python3
)
)
)
)
)
)
)
-H also lists lines that may not mean what they seem to. For a class that FILE binds at a library type (⦃s : Semigroup ℝ⦄),
-S reads the whole library once, and keeps its index in ~/.cache/mathlib-antt (or under XDG_CACHE_HOME).
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
@cache
A WORD is a name, Lean's or this library's, or an operator: Finset.card, ♯, ≃ₗ, ℝ≥0∞.
ALIKE = {"0": "𝟘", "1": "𝟙", "≥": "≤", ">": "<", "max": "⊔", "min": "⊓", "≢": "≡"}
ALIKE |= dict.fromkeys(["#", "#'", "ℤ#", "ℚ#", "ℝ#", "nat_cast"], "ℕ↑")
ALIKE |= dict.fromkeys(["^ₙ", "^ℤ", "^ℝ"], "^") | {"∉": "∈", "≐": "≡", "⟺": "↔"}
ALIKE |= {"𝟘ℝ": "𝟘", "𝟙ℝ": "𝟙", "*ₘ": "*", "∑": "∑∈", "∏": "∏∈", "-#": "-"}
ANTT names antt's folder, if it isn't where antt-project.json mounts it.
ARITHMETIC = set("+-*/^𝟘𝟙∣•2") | {"⁻¹", "ℕ↑"}
ARROW = (
BEHIND = {"⁻¹": NUMBERS, "ᶜ": "Set|set|Boolean|Heyting|Opens|Graph|[∪∩∖⋃⋂⊔⊓]|''"}
BEHIND |= dict.fromkeys("[X] ⟦X⟧ ⟮X⟯ ⸨X⸩ [T⁻¹] [ε] ˣ ᵐᵒᵖ ᵃᵒᵖ ᵒᵈ ᵒᵖ".split(), "")
BEHIND |= dict.fromkeys("ᵀᴴ", "Matrix|[*]ₘ") | dict.fromkeys("!‼", "^ℕ$| [*+-] ")
BEHIND |= dict.fromkeys("⁺⁻", "[ℝℚℤ]|Lattice|LinearOrder| [+-] ") | {"ᗮ": "Sub|⊔|⊓"}
BEHIND |= {"^⟨": "→", "ᵒᵖᶜ": "Category"}
Beside a dilation of sets that FILE imports, it imports the sumset, so antt refuses n • s.
BLOCK = re.compile(r" *(?:pub )?mod(?:ule)? (\S+)")
BUNDLED = re.compile("(?![→↪≃][rg]$)([↪≃]|→[^ᵖ]).*|×ₗ|⊕ₗ")
CARRIERS = set("ℂℤℚ⧸") | {"ℝ≥0", "ℝ≥0∞", "EReal", "[X]", "Matrix", "MvPolynomial"}
CARRIERS |= {"EuclideanSpace", "Lp", "→ₗ", "→L", "→₀", "ZMod", "PowerSeries"}
CODED = re.compile(r"^mathlib\.Base\.(?=(Prop|Sets)\b)")
DECL = re.compile(rf" *((?:(?:{MARKS}) )+)([^\s{{(]+)")
def all_simp_lemmas():
def arity(word):
def arrows(words):
def bare(name):
def bars(words):
def binders(ws):
def brought(text):
def called(word):
def claims(word):
def classes():
def closing(ws, n):
def codes(types, chosen):
def constants(text, bound, name):
def declaration(module, there):
def declarations(file):
def declared(file):
def deeper(word):
def defaults():
def doubts(text):
def elsewhere(types, chosen):
def gathered():
def gathers():
def grammar():
def header(text, more):
def holders(direct):
def inside(name):
def instances(cls, asked):
def item(row):
def lacked(cls, chosen):
def lacking(words):
def loose():
def main(args):
def members(name):
def module_now(path):
def module_of(file):
def moved():
def names_here():
def now(word):
def opening(ws, n):
def operators(words):
def origin(module, there):
def outside(text):
def parts(text):
def pattern(*patterns, most=200):
def place(module):
def places(ws):
def prelude():
def renamed():
def roots():
def rows(path):
def sets():
def shapes():
def short(word):
def show(name):
def signs():
def simp_lemmas(file):
def simp_set(text):
def sources(below=""):
def spelled(word):
def stated(asked):
def statements(text):
def stating(job):
def steps():
def table():
def takers(cls):
def takes(sign, before, last, kinds, names, binders_):
def turned(words):
def twins():
def unfolded(word):
def unfolds(module, there):
def whole(name):
def within(module):
def wraps(word):
DEFINES = {"abbrev", "unfoldable", "instance", "record", "data"}
find.py -H FILE [NAME...]    the lines that FILE's header lacks, for its names and each NAME (sets, instances)
find.py -i _ WORD...         the same, of any class
find.py -i CLASS [WORD...]   the instances of a class whose type has each word, and the sets that hold them
find.py -p REGEX...          the names that match each pattern
find.py -s [SET...]          the sets of instances, or the members of those named
find.py -S STATEMENT         a ruleset of the lemmas in the sets for simp that may fit; give the binders too
find.py -w WORD...           the declarations whose statement or block has each word
find.py NAME...              the import line and the statement of each name, Lean's or this library's
from collections import defaultdict
from contextlib import suppress
from functools import cache
from itertools import pairwise, takewhile
from multiprocessing import Pool
from pathlib import Path
from string import ascii_uppercase
HELPER = re.compile(r"\._|match_\d|proof_\d|-cast(_|$)|-via_|lemma_\d")
HIDDEN = re.compile(r"\b(?:Root|Up\.\w+)\.")
IDLE = re.compile(
IDLE_BINDER = "{0} isn't an instance and isn't used again. Bind it in ⦃ ⦄, or pass it where you mean it"
if __name__ == "__main__":
IFF = (
import hashlib
import json
import os
import re
import sys
INNER = re.compile(r".*'|late_.*_steps")
it imports the instances that lead to simpler classes, so antt reports a clash instead of ignoring the binder.
KEYWORDS = set(MARKS.split("|")) | set(
LEVEL = "braces after {0} give universe levels. Write a set as ｛ {1} ｝ˢ or, if finite, ｛ {1} ｝ᶠ, with ℕ# or the like before the first numeral and ↥ in front where a type is due"
LOOPS = {"smul-eq-mul", "nsmul-eq-mul", "add-vadd-zero", "Nat.cast-id", "Int.cast-id"}
LOOPS_ON_INTEGERS = {"zsmul-eq-mul", "ring_nsmul"}
MARKS = "instance|instances|pattern|unfoldable|abbrev|axiom|pub|record|data|ruleset"
MINUS = "-# 2 ^ n is -# (2 ^ n): write (-# 2) ^ n or - # 2 ^ n"
NATURAL = "{0} {1} {2} is computed in ℕ, where it is {3}. In a ring or a field write {4} {1} {5}"
NO_NUMERAL = "{0} is for numerals. With another term it casts what ℕ computes. Write ℕ↑ {{R = ℝ}} n for a cast, (𝟙 / ℝ# 2) for a half, ((ℝ# 2) ⁻¹) for an inverse, and keep the parentheses"
NUMBERS = r"[ℝℂℚ↥]|EReal|ˣ|Group|[Ff]ield|Division|Inv|Matrix|ZMod|Perm|≃|Set|set|Filter|RcLike|Circle|RatFunc|Fraction|Closure| [*/+-] "
NUMERAL = re.compile("-?#|#⟨|[ℤℚℝℂ]#|ℝ≥0∞?#")
OTHER = {
OTHER |= {"defaults", "open", "renamed", "renamed-later"}
OTHER |= {"spelling", "unfold", "Unwritten"}
OTHER_INSTANCE = "{0} doesn't use {1}, because {1} isn't an instance. Write {0}⟬ {1} ⟭"
PASSED = "{0} isn't an instance, so terms that don't mention it use the instance in scope. Pass it with ⟬ {0} ⟭, as in IsOpen⟬ t ⟭ s, or state the line for a type variable"
PLAIN = set("→×≡↔¬∃∀λ:=_，（）⇑⇓↥⊥⟩⟭⟧") | {"∨₁", "El", "Unit", "Type", "ℕ", "ℕ#", "Ω"}
PLAIN_IFF = {f"Iff.{n}": n for n in ("rfl", "symm", "trans")}
POINTWISE = set("* / 𝟙 ⁻¹ ^ ^ₙ ^ℤ ≤ < ≤ᵖ <ᵖ ‖ dist".split())
POSTFIX = "f x {0} is (f x) {0}: write that, or f (x {0})"
PRODUCT = "({0} : …) × … doesn't name {0} again, so it is the product: Lean's Σ is Sigma λ {0}. …"
PROPOSITIONS = "Ω is the type of propositions: bind a space of your own, {Ω₀ : Type ℓ}"
QUOTED = r"""(?<![\w'])b'\\?.'(?![\w'])|("(?:\\.|[^"\\\n])*")|(?:^| )--.*"""
REACH = "the λ reaches as far right as it can, so the last term is inside the sum, product or integral, unlike Lean's: write the parentheses"
RELATIONS = set("≡≢≤<≥>≐≭") | {r + "ᵖ" for r in "≡≢≤<≥>"}
ROOT = Path(__file__).resolve().parent.parent
SAMPLES = set(
SHORT = {"List.extract": 3, "Array.extract": 3, "ByteArray.copy_slice": 6}
SHORT |= {"Rat.normalize": 3}
SHORT_RIGHT = set(
SIGNATURE = re.compile(rf"( *)((?:(?:{MARKS}) )*)([^\s{{(]+)(?: {{[^}}:]*}})? :(?: |$)")
SUMSETS = {
TOKEN = re.compile(r"[(){}⦃⦄]|[^\s(){}⦃⦄]+")
TOO_FEW = "{0} takes {1} arguments. With fewer it is a function, and the line compares all its values"
UNFOLDED = "where {0} unfolds, *, ≤, 𝟙 and the like can be those of the type that {0} wraps. Use ⇑ and ⇓"
USE = re.compile(
VALUED = "the topology of {0} isn't an instance, so the line uses the one in scope. State it for a type variable and write let instance u = Valued-to_uniform_space ⦃i = {0}⦄ in"
VALUES = set("ℕ ℤ ℚ ℝ ℂ ℝ≥0 ℝ≥0∞ EReal Ω Set Finset Matrix Measure Filter List".split())
VARIABLE = re.compile(r"[^\W\d_][₀-₉']*")
WIDER = {"∑'": "tsum_along SummationFilter", "∏'": "tprod_along SummationFilter"}
WIDER |= {"∫⁻": "∫⁻∂ volume", "∫∈": "∫∈∂ volume", "∫": "∫∂ interval_integral volume"}
WORD = re.compile(r"[^\s(){}⦃⦄,;]+")
Words match by their last part, so Finset.card also finds Nat.card.
}
}
