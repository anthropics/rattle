
























                    break
                    return j + 1
                    return rest.end()
                break
                close = '"' + found[1]
                depth += (text[head] == "[") - (text[head] == "]")
                depth += 1 if mark[0] == "/*" else -1
                end = mark.end()
                end = src.index(close, end) + len(close)
                if depth == 0:
                if is_item or (rest and rest[1] == "\n"):
                if rest:
                rest = re.compile(r"[ \t]*([,;\n])").match(text, j + 1)
                return j
            ""
            "antt-elab",
            "antt-terms",
            "antt-text",
            depth += 1
            depth -= 1
            depth = 0
            depth = 1
            else name.removesuffix("mod.rs").removesuffix(".rs").rstrip("/") + "/"
            for head in range(head + 1, len(text)):  # noqa: B020
            for path in {p for at in crates().values() for p in at.rglob("*.rs")}
            head += 1
            head += len(text[head:]) - len(text[head:].lstrip())
            if at_root
            if depth == 0 and c == "}":
            if depth == 0:
            if found[1] is not None:
            if not text.startswith("#[", head):
            modules.append(declared[3])
            out.append('"' + fill(src[start + 1 : end - 1], "S") + '"')
            out.append(fill(found[0], " "))
            out.append(fill(found[0], "S"))
            out.append(fill(src[start:end], " "))
            path.read_text().count("#[test]")
            path.read_text().count("\n") for path in texts("lib") + ports
            r"(artifact|records|judged|incr/|by_need|carried|stated|atomic_write|directory|appended|evacuate)",
            r"(globals|published|syntax(/scratch)?|native|data|record|level)\.rs",
            r"(print|names|quoted|digest|lexer|invisible_table|session|hashed|door(/write)?)\.rs",
            return j + 1
            while depth and (mark := re.compile(r"/\*|\*/").search(src, end)):
        "accept": sum(head.startswith("-- expect: accept") for head in heads),
        "advice": total("antt-proved-kernel", "advice/")
        "arena": total("antt-appendvec"),
        "cache": total(
        "core": total("antt-core")
        "elaborator": sum(total(f"antt-{crate}") for crate in ELABORATOR),
        "judge": total("antt-judge"),
        "library-lines": sum(
        "native": total("antt-native"),
        "printer": total(
        "proved": sum(total(it) for it in crates() if it.startswith("antt-proved")),
        "reader": total("antt-text", r"(binary|digest|hashed|wire)\.rs")
        "reject": sum(head.startswith("-- expect: reject") for head in heads),
        "session": total("antt-elab", "session"),
        "terms": total("antt-terms"),
        "tests": sum(
        "unproved": total("antt-proved", "(?!grammar)")
        "whole": sum(total(crate) for crate in crates() if crate != "antt-export"),
        "wire": total("antt-text", r"door(\.rs|/(client|read|write)\.rs)")
        # (neither `antt` nor `antt-core` links antt-export)
        )
        )
        )
        )
        ),
        ),
        + total(
        + total("antt-appendvec"),
        + total("antt-appendvec"),
        + total("antt-bytes", r"(bytes|reads)\.rs"),
        + total("antt-bytes", r"(checksum|hash|items)\.rs"),
        + total("antt-bytes", r"(hash|made|atoms)\.rs")
        + total("antt-bytes", r"(straight|wire|items)\.rs")
        + total("antt-bytes", r"wire\.rs")
        + total("antt-elab", r"session/kernel\.rs")
        + total("antt-formats")
        + total("antt-proved", "grammar")
        + total("antt-proved-kernel", r"knot\.rs")
        + total("antt-proved-store", r"(raw|life|pool)\.rs")
        + total("antt-proved-store", r"hint\.rs"),
        + total("antt-proved-wide"),
        + total("antt-terms", r"(behind|globals|published|syntax|native|trust)\.rs")
        + total("antt-terms", r"prelude\.rs"),
        at = end
        at = end
        at_root = name in ("lib.rs", "main.rs")
        c = text[j]
        elif c in ")]}":
        elif depth == 0 and (c == ";" or (c == "," and not is_item)):
        elif found[0].startswith("'"):
        elif found[0].startswith("//"):
        else:
        end = item_end(text, head, bool(ITEM.match(text, head)))
        folder = (
        for at in folders
        for name, at in found.items()
        for name, n in lines.items()
        for path in ROOT.glob(f"{at}/Cargo.toml")
        gated += [folder + module for module in modules]
        head = found.end()
        if c in "([{":
        if declared := MOD.match(text, head):
        if found[0] == "/*":
        if not any((it / NOT_COUNTED).exists() for it in (at, at.parent))
        if not any(name == g + ".rs" or name.startswith(g + "/") for g in gated)
        lines[name] = sum(1 for line in text.split("\n") if line.strip())
        name = path.relative_to(src).as_posix()
        name: at
        name: n
        out += [text[at : found.start()], fill(text[found.start() : end], " ")]
        out.append(src[at:start])
        print("\n".join(f"{name}\t{n}" for name, n in found.items()))
        return
        return list((ROOT / folder).rglob("*.antt"))
        return sum(n for name, n in code_lines(crate).items() if re.match(names, name))
        start, end = found.span()
        text = re.sub(rf"(<!--{name}-->)[^<]*(<!---->)", rf"\g<1>{n}\g<2>", text)
        text, modules = without_tests(mask(path.read_text()))
        tomllib.loads(path.read_text())["package"]["name"]: path.parent
        while True:
    """Blanks comments, and writes S over what strings and characters hold."""
    """The folder of each crate that is counted, by the crate's name."""
    """The text with test-only items blanked, and the modules that such items declare."""
    def texts(folder: str) -> list[pathlib.Path]:
    def total(crate: str, names: str = "") -> int:
    depth = 0
    folders = ("crates/*", "kernels/*", "kernels/*/*")
    for j in range(at, len(text)):
    for name, n in found.items():
    for path in src.rglob("*.rs"):
    found = {
    found = {name: f"{n:,}" for name, n in figures().items()}
    found["counted"] = datetime.datetime.now(tz=datetime.UTC).date().isoformat()
    heads = [path.read_text()[:40] for path in texts("fixtures")]
    if sys.argv[1:] != ["--write"]:
    lines, gated = {}, []
    main()
    out, at = [], 0
    out, modules, at = [], [], 0
    page = ROOT / "docs" / "overview.md"
    page.write_text(text)
    ports = texts("port/collections") + texts("port/cubical") + texts("port/seplogic")
    r"""//[^\n]*|/\*|(?<![A-Za-z0-9_])[bc]?r(#*)"|"(?:\\.|[^"\\])*"|'\\.[^']*'|'[^'\n]'""",
    r"#\[cfg\((test|antt_second_reading)\)\]|#\[cfg\(any\(test,\s*antt_\w+\)\)\]|#\[cfg\(all\(test[^\]]*\)\]"
    r"(fn|mod|impl|struct|enum|trait|use|const|static|type|macro_rules|union|extern)\b"
    r'(pub(\s*\([^)]*\))?\s+)?((unsafe|const|async|extern(\s*"S*")?|default)\s+)*'
    re.S,
    return "".join(out) + src[at:]
    return "".join(out) + text[at:], modules
    return len(text)
    return re.sub(r"[^\n]", by, text)
    return {
    return {
    return {
    src = crates()[crate] / "src"
    text = page.read_text()
    while found := TEST.search(text, at):
    while found := TOKEN.search(src, at):
    }
    }
    }
    }
  counts.py           prints the figures
  counts.py --write   renews them there, with today's date
"""
"""Counts what docs/overview.md quotes of this folder, and writes the figures between its marks.
# A crate is in no figure if a file of this name lies in its folder or in the one above.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
)
)
)
A code line holds a character once comments are removed; tests and test-only items do not count.
def code_lines(crate: str) -> dict[str, int]:
def crates() -> dict[str, pathlib.Path]:
def figures() -> dict[str, int]:
def fill(text: str, by: str) -> str:
def item_end(text: str, at: int, is_item: bool) -> int:
def main() -> None:
def mask(src: str) -> str:
def without_tests(text: str) -> tuple[str, list[str]]:
ELABORATOR = ("elab", "matches", "tree", "values", "refiner", "tactics")
if __name__ == "__main__":
import datetime
import pathlib
import re
import sys
import tomllib
ITEM = re.compile(
MOD = re.compile(r"(pub(\s*\([^)]*\))?\s+)?mod\s+(\w+)\s*;")
NOT_COUNTED = "NOT-COUNTED"
ROOT = pathlib.Path(__file__).resolve().parents[2]
TEST = re.compile(
TOKEN = re.compile(
