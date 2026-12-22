













                d.with_name(d.name + ".antt") for d in file.parents if SRC in d.parents
            "reach.py: no .antt or .rt file in those folders imports mathlib, so nothing was changed"
            # The file beside a folder lists the folder's modules.
            )
            above = (
            f"reach.py: {out} has files that aren't in this library. Remove it yourself, then run this again."
            f"reach.py: {out}/antt-project.json has to be a link to this library's antt-project.json, in another folder"
            f"{it}.{word}" for it in opened if file_of(f"{it}.{head}") != file_of(it)
            kept |= new
            lambda it, d=folder: it[0] * (d / f"{it[1]}.antt" in kept), text
            new = {file, *above} - kept
            todo += new
        ".".join(file.relative_to(SRC).with_suffix("").parts)
        (b, a)
        )
        )
        )
        )
        else ""
        f
        folder = SRC if file == SRC / "Lib.antt" else file.with_suffix("")
        for a, b in re.findall(r"mathlib\.(\S+)\s+as\s+(\S+)", text)
        for d in folders
        for f in Path(d).rglob("*")
        for file in named(todo.pop()) - kept:
        head, _, rest = word.partition(".")
        if a in folders
        if f.suffix in (".antt", ".rt") and f.is_file()
        if SRC in file.parents
        not (SRC / f.relative_to(out)).exists() for f in out.rglob("*")
        out.unlink()
        paths |= {
        paths |= {f"{a}.{rest}" for b, a in short if b == head and rest}
        sys.exit(
        sys.exit(
        sys.exit(
        target = out / file.relative_to(SRC)
        target.parent.mkdir(parents=True, exist_ok=True)
        target.write_text(text, "utf-8")
        text = CHILD.sub(
        text = file.read_text("utf-8")
        }
    """The file of the longest beginning of the dotted path that is a module, or None."""
    """The library's files that this one names, by a whole path or by a path from a folder."""
    # In Order.antt, and after `from mathlib.Order use`, `Basic` means Order/Basic.antt.
    )
    ):
    ]
    file = SRC / (path.replace(".", "/") + ".antt")
    folders = {it for it in paths | {own} if it and is_folder(it)}
    for file in kept:
    for word in set(WORD.findall(text)) if folders else ():
    head = path.rpartition(".")[0]
    heads = () if own else re.findall(r"from\s+(\S+)\s+use", text)
    if len(kept) == 1:
    if not out.is_symlink() and any(
    if out.is_symlink():
    if project != SRC.parent / "antt-project.json" or Path(out).resolve() == SRC.parent:
    kept = {SRC / "Lib.antt"}
    opened = folders & {own, *re.findall(r"from\s+mathlib\.(\S+)", text)}
    opened |= {a for b, a in short if b in heads}
    out = Path(out) / "src"
    own = (
    paths = set(PATH.findall(text.replace("package.mathlib.", "mathlib.")))
    print(f"{len(kept)} modules in {out}")
    project = (Path(out) / "antt-project.json").resolve()
    return (SRC / path.replace(".", "/")).is_dir()
    return file if file.is_file() else file_of(head) if head else None
    return {file_of(it) for it in paths} - {None}
    short = {(it.rpartition(".")[2], it) for it in folders}
    short |= {
    shutil.rmtree(out, ignore_errors=True)
    sys.exit(__doc__)
    text = CHILD.sub("", COMMENT.sub("", file.read_text("utf-8", "replace")))
    todo = [
    while todo:
    }
"""reach.py OUT FOLDER...: deletes OUT/src and writes there the modules of this library that the .antt and .rt files in those folders import, directly or not.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
#!/usr/bin/env python3
@cache
@cache
CHILD = re.compile(r"^pub mod (\S+)\n", re.M)
COMMENT = re.compile(r"--(?<!\S--) .*")
def file_of(path):
def is_folder(path):
def main(out, *folders):
def named(file):
from functools import cache
from pathlib import Path
if len(sys.argv) < 3 or not all(Path(it).is_dir() for it in sys.argv[2:]):
import re
import shutil
import sys
main(*sys.argv[1:])
OUT/antt-project.json has to be a link to this library's."""
PATH = re.compile(r"mathlib\.(?<![\w.'-]mathlib\.)([^\s(){}\[\]⦃⦄,;]+)")
SRC = Path(__file__).resolve().parent.parent / "src"
WORD = re.compile(r"[^\s(){}\[\]⦃⦄,;]+")
