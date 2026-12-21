#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Writes the paths of the 'use' and 'from' lines of antt's texts whole, so that each begins with a library's name.

  own_library_paths.py [--check] [--leave-covered] [--keep LIST]... [--project FILE]... [--beside PROJECT LIBRARY DIR]... DIR...
  own_library_paths.py --cases

In a file below its library's root, 'from Top use T' becomes 'from c.Top use T', where 'c' is the file's own library. README.md beside
this file says why (a path's first name is looked up in the scope of the module that writes it).

The tool finds every 'antt-project.json' under each DIR. From those files it learns each library's name, its folder of texts and the
names at which it mounts others. It visits each folder of texts once, however many files name it. A library whose folder of texts lies
outside the folders that were named, links resolved, is neither read nor written: the tool names it at the end. The folders that were named
are each DIR, the folder of each --project FILE, and the DIR of each --beside. The tool changes 'use' and 'from' lines alone, and puts nothing but
'c.', 'package.' or 'package.c.' in front of a path, so no line of a text moves to another line.

  --check          change nothing; print each line that the tool would change, and exit 1 if there is one
  --leave-covered  leave the lines that want 'package.' as they are, and list them (README.md, "Lines that want package.")
  --keep LIST      LIST names texts that keep their paths, one path a line, relative to LIST's own folder; '#' begins a comment
  --project FILE   FILE lists libraries that a program makes up and no project file declares, as
                   {"libraries": [{"name": NAME, "src": DIR, "deps": [NAME, ...]}, ...]}. A library's entry may hold "top-modules": [NAME, ...], the modules at its top that no 'mod' line declares
  --beside PROJECT LIBRARY DIR
                   the texts under DIR lie in no library's folder, and are read as modules below the root of LIBRARY, a library
                   of PROJECT/antt-project.json
  --cases          run this tool's own cases, which need no antt

A path whose first name is neither a library in reach nor a module at the top of the file's library was refused before that rule. Under
the rule it may mean a child of the file, or a name that another leaf brings. The tool leaves it, and says so.

Exit status: 0 nothing is left to change but lines whose first name the tool cannot place, or the cases pass; 1 --check found a line to change, --leave-covered left one, one file is a
text of two libraries that want different paths in it, a text or a header could not be read, or a case fails; 2 nothing can be said, and
nothing was written: the tool was called incorrectly, no folder of texts lies in the folders that were named, a folder of texts is not
there, a file that it needs cannot be read, or two project files disagree about a library.
"""

import contextlib
import io
import json
import os
import re
import shutil
import sys
import tempfile

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (importing antt_words must leave no __pycache__ in the source tree)
sys.dont_write_bytecode = True
try:
    from ..antt_words import (
        ALONE,
        BYTE,
        CLOSERS,
        DELIMITERS,
        LINE_COMMENT,
        MARKS,
        MARKS_OF_A_USE_LINE,
        OPENERS,
        RESERVED,
        TEXT,
        leading_marks,
        use_of_a_from_line,
    )
except ImportError:  # run by its path
    from antt_words import (
        ALONE,
        BYTE,
        CLOSERS,
        DELIMITERS,
        LINE_COMMENT,
        MARKS,
        MARKS_OF_A_USE_LINE,
        OPENERS,
        RESERVED,
        TEXT,
        leading_marks,
        use_of_a_from_line,
    )


class Unread(Exception):
    """The header does not go on as the grammar of docs/packaging.md §1.1 says."""


# ------------------------------------------------------------------------------------------------ reading a header


def name_char(c):
    return not c.isspace() and c not in DELIMITERS


def comment_end(t, i):
    """Where the block comment whose '{-' stands at 'i' ends. Block comments nest. One that nothing closes runs to the text's end."""
    depth = 0
    while i < len(t):
        if t.startswith("{-", i):
            depth, i = depth + 1, i + 2
        elif t.startswith("-}", i):
            depth, i = depth - 1, i + 2
            if depth == 0:
                return i
        else:
            i += 1
    return len(t)


def line_end(t, i):
    end = t.find("\n", i)
    return len(t) if end < 0 else end


def skip(t, i):
    """The place of the next token at or after 'i', which is a place where a token may begin: white space and comments are passed over."""
    while i < len(t):
        if t[i].isspace():
            i += 1
        elif t.startswith("{-", i):
            i = comment_end(t, i)
        elif t.startswith("--", i):
            i = line_end(t, i)
        else:
            break
    return i


def segment(t, i):
    """Where the segment of a name that begins at 'i' ends: a run of name characters and escapes, «…»."""
    while i < len(t):
        if t[i] == "«":
            close = t.find("»", i)
            if close < 0 or "\n" in t[i:close]:
                raise Unread
            i = close + 1
        elif name_char(t[i]):
            i += 1
        else:
            break
    return i


def path(t, i):
    """The segments of the dotted name that begins at 'i', as written, and where it ends. A dot before a '{' is not taken."""
    segments = []
    while True:
        end = segment(t, i)
        if end == i:
            raise Unread
        segments.append(t[i:end])
        if (
            t.startswith(".", end)
            and end + 1 < len(t)
            and (t[end + 1] == "«" or name_char(t[end + 1]))
        ):
            i = end + 1
        else:
            return segments, end


def plain(written):
    """A segment without the marks of an escape that encloses all of it: «Top» is the name Top."""
    whole = (
        written.startswith("«") and written.endswith("»") and written.count("«") == 1
    )
    return written[1:-1] if whole else written


TOKEN = re.compile(f"[{ALONE}]|[^\\s{ALONE}]+")


def rest_of_the_line(t, i, column):
    """The tokens from 'i' to the end of the line that begins at 'column', its further lines too, as matches."""
    tokens, depth = [], 0
    while (at := skip(t, i)) < len(t):
        if "\n" in t[i:at] and at - t.rfind("\n", 0, at) - 1 <= column:
            if depth == 0 or t[at] not in CLOSERS:
                break
        if depth == 0 and t[at] == ";":
            break
        tokens.append(BYTE.match(t, at) or TEXT.match(t, at) or TOKEN.match(t, at))
        depth += (tokens[-1][0] in OPENERS) - (tokens[-1][0] in CLOSERS)
        i = tokens[-1].end()
    return tokens


def outside_brackets(tokens):
    """The tokens outside all brackets, and the outermost brackets themselves."""
    outside, depth = [], 0
    for token in tokens:
        depth -= token[0] in CLOSERS
        outside += [token] * (depth == 0)
        depth += token[0] in OPENERS
    if depth:
        raise Unread
    return outside


def tree(t, i, leaves, behind=None):
    """Reads the tree of a 'use' line that begins at 'i', adds the name that each of its leaves brings to 'leaves', and returns its end.
    'behind': where the arguments of its first path end, if it has any."""
    segments, end = path(t, i)
    end = behind or end
    if t.startswith(".{", end) and not t.startswith(".{-", end):
        i = skip(t, end + 2)
        while not t.startswith("}", i):
            if marks_syntax(t, i):
                i = syntax_leaf_end(t, i)
            else:
                i = tree(t, i, leaves)
            i = skip(t, i)
            if t.startswith(",", i):
                i = skip(t, i + 1)
            elif not t.startswith("}", i):
                raise Unread
        return i + 1
    after = skip(t, end)
    if t[after : segment(t, after)] == "as":
        renamed, end = path(t, skip(t, after + 2))
        segments = renamed
    leaves.append(plain(segments[-1]))
    return end


def marks_syntax(t, i):
    """Whether the word at 'i', where a leaf of a group begins, is the mark 'syntax'. It is one only before a name: 'syntax as s' and 'syntax.x'
    are paths."""
    end = segment(t, i)
    after = skip(t, end)
    follows = t[after : segment(t, after)]
    return t[i:end] == "syntax" and bool(follows) and follows not in RESERVED


def syntax_leaf_end(t, i):
    """Where a leaf 'syntax quote {_}' ends: before the comma or the brace that closes its group. It brings no name."""
    depth = 0
    while i < len(t):
        i = skip(t, i)
        c = t[i : i + 1]
        if depth == 0 and c in (",", "}"):
            return i
        depth += (c == "{") - (c == "}")
        i += 1
    raise Unread


def listed(t, tokens, leaves):
    """Adds to 'leaves' the names that the list of a 'from' line brings. 'tokens': those behind its 'use'."""
    begins = True
    for token in outside_brackets(tokens):
        if begins and not marks_syntax(t, token.start()):
            tree(t, token.start(), leaves)
        begins = token[0] == ","


class Use:
    """One 'use' or 'from' line: that word, where its path begins, the path's segments as written, and the names that its leaves bring."""

    def __init__(self, word, at, segments, leaves):
        self.word, self.at, self.segments, self.leaves = word, at, segments, leaves


def header(t):
    """A text's 'use' and 'from' lines, the names of its children, where its header ends or the reading stopped, and whether the header was read to its end."""
    uses, children, i = [], [], skip(t, 0)
    try:
        while i < len(t):
            at = i
            word = t[at : segment(t, at)]
            while word in MARKS_OF_A_USE_LINE:
                at = skip(t, at + len(word))
                word = t[at : segment(t, at)]
            if word not in ("use", "from", "mod", "module"):
                return uses, children, i, True
            line = rest_of_the_line(t, at, i - t.rfind("\n", 0, i) - 1)
            words = [token[0] for token in line]
            at, leaves, end = skip(t, at + len(word)), [], line[-1].end()
            if word == "use":
                outside = outside_brackets(line)
                if words[1:2] == ["("]:
                    at, behind = skip(t, at + 1), outside[2].end()
                elif words[1:2] and words[1].endswith("."):
                    behind = None
                else:
                    behind = outside[-3 if words[-2:-1] == ["as"] else -1].end()
                end = tree(t, at, leaves, behind)
                uses.append(Use(word, at, path(t, at)[0], leaves))
            elif its_use := use_of_a_from_line(words):
                listed(t, line[its_use + 1 :], leaves)
                uses.append(Use(word, at, path(t, at)[0], leaves))
            elif word == "from" or words[1:2] == ["_"]:
                return uses, children, i, True
            elif word == "mod" and words[-1] != "where":
                segments, end = path(t, at)
                children.append(plain(segments[0]))
            i = skip(t, end)
    except (Unread, RecursionError):
        return uses, children, i, False
    return uses, children, i, True


def without_comments_and_quotes(t):
    """'t' with each comment, quoted text and byte literal blanked, line ends kept."""
    out, i = [], 0
    blank = lambda s: "".join(c if c == "\n" else " " for c in s)
    while i < len(t):
        if t.startswith("{-", i):
            end = comment_end(t, i)
        elif m := LINE_COMMENT.match(t, i) or BYTE.match(t, i) or TEXT.match(t, i):
            end = m.end()
        else:
            out.append(t[i])
            i += 1
            continue
        out.append(blank(t[i:end]))
        i = end
    return "".join(out)


def declared(body):
    """The names that 'body' declares as names of its module; 'body' is a text from its header's end on. They are its definitions, its data types with
    their constructors, its records, its rulesets and what its 'open' lines bring, in 'mod _' and 'mutual'
    blocks too. A record's field and a 'where' function are no names of the module.

    Blocks are found as antt's layout finds them: 'where' and 'mutual' open one at the column of the next token, a line that begins at a
    block's column begins the block's next item, and a line that begins left of it ends the block. A block whose first token would stand no
    further right than the block around it is empty."""
    names = set()
    # the column and the kind of each block that the token at hand stands in
    blocks = []
    # the words of the item at hand, and the kinds of the blocks that it began in
    item, kinds = [], []
    # the kind of the block that the next token opens, if it opens one
    opens = "section"

    def item_ends():
        words = item[leading_marks(item) :]
        at_the_top = all(kind == "section" for kind in kinds)
        in_a_type = kinds[-1:] in (["data"], ["record"]) and all(
            kind == "section" for kind in kinds[:-1]
        )
        if words[:1] in (["data"], ["record"], ["ruleset"]):
            names.update(words[1:2] if at_the_top else [])
        elif words[:1] == ["open"]:
            # ('open r use a, b as c, d.{e}' brings 'a', 'c' and 'e')
            brought = " ".join(
                words[words.index("use") + 1 :] if at_the_top and "use" in words else []
            )
            names.update(
                entry.split()[-1]
                for entry in brought.replace("}", " ").replace("{", " ").split(",")
                if entry.split()
            )
        elif ":" in words and (at_the_top or (in_a_type and kinds[-1] == "data")):
            before = words[: words.index(":")]
            if before[-1:] == ["}"] and "{" in before:
                before = before[: before.index("{")]
            if all(
                w not in RESERVED and w not in ALONE and "." not in w for w in before
            ):
                names.update(before)
        del item[:]

    for line in without_comments_and_quotes(body).split("\n"):
        for k, m in enumerate(TOKEN.finditer(line)):
            first_on_its_line = k == 0
            if opens and blocks and first_on_its_line and m.start() <= blocks[-1][0]:
                opens = None  # (the block is empty: what would begin it stands no further right than the block around it)
            if opens:
                item_ends()
                blocks.append((m.start(), opens))
                kinds, opens = [kind for _, kind in blocks], None
            elif first_on_its_line:
                while blocks and m.start() < blocks[-1][0]:
                    blocks.pop()
                if not blocks or m.start() == blocks[-1][0]:
                    item_ends()
                    blocks = blocks or [(m.start(), "section")]
                    kinds = [kind for _, kind in blocks]
            item.append(m[0])
            if m[0] in ("where", "mutual"):
                head = next((w for w in item if w not in MARKS), "")
                opens = {
                    "mod": "section",
                    "module": "section",
                    "mutual": "section",
                    "data": "data",
                    "record": "record",
                }.get(head, "other")
    item_ends()
    return {plain(n) for n in names}


# ------------------------------------------------------------------------------------------------ rewriting a text


def written(library):
    """A library's name as the first segment of a path. Unescaped, the word 'package' stands for the libraries themselves, and '--' begins a comment."""
    return (
        f"«{library}»" if library == "package" or library.startswith("--") else library
    )


class Change:
    """One line that the tool changes, would change or cannot place: its number, its word, its path as it was, its path as it is to be (None:
    the tool cannot place its first name), and what covers that path's first name, if anything, or why the tool cannot place it."""

    def __init__(self, line, word, was, now, cover):
        self.line, self.word, self.cover = line, word, cover
        self.was, self.now = was, now


def rewritten(t, own, reach, tops, is_root, leave_covered=False):
    """'t', a text of the library 'own', with the paths of its header written whole. 'reach' holds the names of the libraries that the text may name, its
    own among them. 'tops' holds the names of the modules at the top of 'own'.
    Returns the new text; the changes made; the changes left undone, because of 'leave_covered' or because the path's first name is nothing
    that the tool knows; and the number of the line at which the reading of the header stopped, or None if it was read to its end."""
    uses, children, end, whole = header(t)
    own_names = None
    pieces, last, made, left = [], 0, [], []
    for k, use in enumerate(uses):
        rooted = use.segments[0] == "package" and len(use.segments) > 1
        head = plain(use.segments[1 if rooted else 0])
        at = use.at + len("package.") if rooted else use.at
        # (what today's resolver answers: a library in reach, the prelude, or else a module at the top of the file's own library)
        short = head not in reach and head != "Prim"
        if short and is_root and not rooted:
            continue
        shown = ".".join(use.segments)
        behind = use.segments[1:] if rooted else use.segments
        alone_and_reserved = len(behind) == 1 and behind[0] in RESERVED
        if short and (head not in tops or alone_and_reserved):
            # (refused today: a text that is meant to be refused, or a slip)
            why = "a reserved word" if alone_and_reserved else None
            line = t.count("\n", 0, use.at) + 1
            left.append(Change(line, use.word, shown, None, why))
            continue
        first = own if short else head
        cover = None
        if not rooted:
            others = [n for j, u in enumerate(uses) if j != k for n in u.leaves]
            # (a leaf's own name is no candidate for its own head; its fellows in a group are)
            others += use.leaves if len(use.leaves) > 1 else []
            if own_names is None:
                own_names = declared(t[end:])
            cover = (
                "a child of this module" if first in children
                else "a name that another leaf of the header brings" if first in others
                else "a declaration of this file" if first in own_names
                else None
            )  # fmt: skip
        front = ("package." if cover else "") + (written(own) + "." if short else "")
        if not front:
            continue
        change = Change(
            t.count("\n", 0, use.at) + 1,
            use.word,
            shown,
            ("package." if rooted else "")
            + front
            + shown[len("package.") if rooted else 0 :],
            cover,
        )
        if cover and leave_covered:
            left.append(change)
            continue
        made.append(change)
        pieces += [t[last:at], front]
        last = at
    stopped = None if whole else t.count("\n", 0, end) + 1
    return "".join(pieces) + t[last:], made, left, stopped


# ------------------------------------------------------------------------------------------------ the libraries


def fail(words):
    print("own-library-paths: " + words, file=sys.stderr)
    sys.exit(2)


def libraries_of(project):
    """The libraries of one project file: name -> (folder of texts, with links resolved; names in reach; modules at its top that the file itself states)."""
    folder = os.path.dirname(os.path.abspath(project))
    try:
        with open(project, encoding="utf-8") as f:
            said = json.load(f)
        listed = [l for l in said.get("libraries", []) if "src" in l]
        if "name" in said:
            reach = [at.split(".")[0] for at in said.get("mounts", {})]
            own = {"name": said["name"], "src": said.get("src", "src"), "deps": reach}
            listed.append(own)
        for l in listed:
            strings = [
                l["name"],
                l["src"],
                *l.setdefault("deps", []),
                *l.setdefault("top-modules", []),
            ]
            lists = isinstance(l["deps"], list) and isinstance(l["top-modules"], list)
            if not lists or not all(isinstance(s, str) for s in strings):
                raise ValueError(
                    '"name" and "src" are to be strings, "deps" and "top-modules" lists of strings'
                )
    except (OSError, ValueError, KeyError, TypeError, AttributeError) as why:
        fail(f"{project} cannot be read as a project file: {type(why).__name__}: {why}")
    return {
        l["name"]: (
            os.path.realpath(os.path.join(folder, l["src"])),
            frozenset([l["name"], *l["deps"]]),
            frozenset(l["top-modules"]),
        )
        for l in listed
    }


def found_libraries(dirs, projects=()):
    """Every library that a project file under 'dirs', or a file of 'projects', lists: folder of texts -> (name, names in reach, stated tops)."""
    files = list(projects)
    for top in dirs:
        if not os.path.isdir(top):
            fail(f"{top} is no folder")
        for folder, subfolders, names in os.walk(top):
            subfolders[:] = sorted(
                d
                for d in subfolders
                if d not in ("target", "node_modules") and not d.startswith(".")
            )
            if "antt-project.json" in names:
                files.append(os.path.join(folder, "antt-project.json"))
    found = {}
    for project in files:
        for name, (src, reach, tops) in libraries_of(project).items():
            if found.setdefault(src, (name, reach, tops)) != (name, reach, tops):
                told = lambda v: f"{v[0]}, which reaches {sorted(v[1])}" + (
                    f" and has the top modules {sorted(v[2])}" if v[2] else ""
                )
                fail(
                    f"{project} lists {src} as {told((name, reach, tops))}; another project file lists it as {told(found[src])}"
                )
    return found


def tops_of(src, stated):
    """The names of the modules at the top of the library whose texts lie in 'src': the 'mod' lines of its root, and what its project file states."""
    root = os.path.join(src, "Lib.antt")
    if not os.path.isfile(root):
        return stated
    with open(root, encoding="utf-8", errors="replace") as f:
        return stated | frozenset(header(f.read())[1])


def texts_under(src, others):
    """The surface texts under 'src', but for those in a folder of 'others', which are other libraries' folders of texts."""
    for folder, subfolders, files in os.walk(src):
        subfolders[:] = sorted(
            d for d in subfolders if os.path.join(folder, d) not in others
        )
        for f in sorted(files):
            if f.endswith(".antt") and not f.endswith(".core.antt"):
                yield os.path.join(folder, f)


def kept_texts(lists):
    kept = set()
    for l in lists:
        try:
            with open(l, encoding="utf-8") as f:
                lines = f.read().split("\n")
        except (OSError, ValueError) as why:
            fail(f"the list {l} cannot be read: {why}")
        folder = os.path.dirname(os.path.abspath(l))
        named = [line.split("#")[0].strip() for line in lines]
        kept.update(os.path.realpath(os.path.join(folder, n)) for n in named if n)
    return kept


def within(path, folders):
    """Whether 'path' is one of 'folders' or lies in one. All have their links resolved."""
    return any(path == folder or path.startswith(folder + os.sep) for folder in folders)


def so_many(n, what):
    return f"{n} {what}" + ("" if n == 1 else "s")


def replace(file, text):
    """Gives 'file' the contents 'text': written beside it under another name and moved into its place, so that no half of it is ever there."""
    # (a name of the system's making, made anew: a name that could be foreseen might be there already, as a link that leads out of the folders that were named)
    handle, beside = tempfile.mkstemp(
        dir=os.path.dirname(file), prefix=".own-library-paths-"
    )
    try:
        with os.fdopen(handle, "w", encoding="utf-8", newline="") as f:
            f.write(text)
        shutil.copymode(file, beside)
        os.replace(beside, file)
    except BaseException:
        os.unlink(beside)
        raise


def run(dirs, projects, beside, keep, check, leave_covered, say=print):
    found = found_libraries(dirs, projects)
    # (a project file may list a library of another tree, by '..' or through a link: that one is its own tree's to rewrite)
    named = [os.path.realpath(d) for d in dirs]
    named += [os.path.dirname(os.path.realpath(p)) for p in projects]
    named += [os.path.realpath(folder) for _, _, folder in beside]
    outside = sorted((v[0], src) for src, v in found.items() if not within(src, named))
    work = [
        (name, reach, tops_of(src, tops), src, os.path.join(src, "Lib.antt"))
        for src, (name, reach, tops) in sorted(found.items())
        if within(src, named)
    ]
    for project, library, folder in beside:
        listed = libraries_of(os.path.join(project, "antt-project.json"))
        if library not in listed:
            fail(f"{project}/antt-project.json lists no library {library}")
        src, reach, tops = listed[library]
        work.append(
            (library, reach, tops_of(src, tops), os.path.realpath(folder), None)
        )
    if not work:
        fail(
            "no library's folder of texts lies in the folders that were named, so there is nothing to look at. Name a folder that holds "
            "the project file and the texts: a library's own folder of texts holds no project file"
        )
    for name, _, _, src, _ in work:
        if not os.path.isdir(src):
            fail(f"{src}, where the texts of {name} are to lie, is no folder")
    kept, met = kept_texts(keep), set()
    # Every text is read, and every rewriting worked out, before the first is written. One file may be a text of two libraries,
    # through a link: 'visits' holds, for each file by its real place, what each of them wants it to be.
    visits, unread = {}, 0
    for name, reach, tops, src, root in work:
        for file in texts_under(src, set(found) - {src}):
            real, shown = os.path.realpath(file), os.path.relpath(file)
            if real in kept:
                met.add(real)
            elif not within(real, named):
                unread += 1
                say(
                    f"{shown}: left: it is a link that leads out of the folders that were named"
                )
            else:
                try:
                    with open(file, encoding="utf-8", newline="") as f:
                        text = f.read()
                except UnicodeDecodeError:
                    unread += 1
                    say(f"{shown}: left: it is not UTF-8")
                    continue
                except OSError as why:
                    fail(f"{shown} cannot be read: {why}. Nothing was written")
                wanted = rewritten(text, name, reach, tops, file == root, leave_covered)
                visits.setdefault(real, []).append((name, src, shown, wanted))
    lines = files = covered = unknown = torn = 0
    by_folder = {}
    for real, seen in visits.items():
        name, src, shown, (new, made, left, stopped) = seen[0]
        if len({wanted[0] for _, _, _, wanted in seen}) > 1:
            torn += 1
            as_what = " and ".join(
                f"{shown} (a text of {name})" for name, _, shown, _ in seen
            )
            say(
                f"{as_what}: left: they are one file, and the libraries want different paths in it. Make them two files, or write its paths by hand"
            )
            continue
        if stopped:
            unread += 1
            say(
                f"{shown}:{stopped}: this line of the header cannot be read: it and the lines below it are left as they are"
            )
        for c in left:
            if c.cover == "a reserved word":
                word = c.was.split(".")[-1]
                say(
                    f"{shown}:{c.line}: left: {c.word} {c.was}: {word} is a reserved word, which antt refuses where it stands alone. The module is written «{word}»"
                )
            elif c.now is None:
                say(
                    f"{shown}:{c.line}: left: {c.word} {c.was}: its first name is no library that {name} reaches and no module at the top of {name}"
                )
            else:
                say(
                    f"{shown}:{c.line}: left: {c.word} {c.was} wants {c.word} {c.now}: the library's name is spelled like {c.cover}"
                )
        for c in made if check else []:
            say(
                f"{shown}:{c.line}: {c.word} {c.was} is to be {c.word} {c.now}"
                + (f": the library's name is spelled like {c.cover}" if c.cover else "")
            )
        if made:
            here = by_folder.setdefault((name, src), [0, 0])
            here[0], here[1] = here[0] + len(made), here[1] + 1
        lines, files = lines + len(made), files + bool(made)
        covered += sum(c.now is not None for c in left)
        unknown += sum(c.now is None for c in left)
        if made and not check:
            replace(real, new)
    for (name, src), (n, m) in by_folder.items():
        say(
            f"{name} ({os.path.relpath(src)}): {so_many(n, 'line')} in {so_many(m, 'file')}"
        )
    for file in sorted(kept - met):
        say(
            f"{os.path.relpath(file)}: a list of --keep names it, and it is no text of these libraries"
        )
    for name, src in outside:
        say(
            f"{name} ({os.path.relpath(src)}): not looked at: its texts lie outside the folders that were named"
        )
    say(
        f"{'to change' if check else 'changed'}: {so_many(lines, 'line')} in {so_many(files, 'file')} of {so_many(len(work), 'folder')} of texts; "
        f"left because they want package.: {covered}; left because their first name is nothing that the tool knows: {unknown}; "
        f"left because two libraries want different paths in one file: {torn}; texts or headers that could not be read: {unread}"
    )
    return 1 if (check and lines) or covered or torn or unread else 0


# ------------------------------------------------------------------------------------------------ the tool's own cases

BELOW = """-- use Top.{no}: a comment
{- use Top.{no} {- nested -} -}
use Top.{T}
pub use Top.Deep as D -- use Top.{no}
unfoldable pub use Top.{
  a, -- a comment, with a brace }
  b.{c as d, e},
}
use «Top».{f}
use c.Top.{g}
use store.X.{S}
use store
use Prim.Native.Nat.{ℕ}
use package.store.X.{S2}
use package.Top.{h}
use Plug.{syntax quote {_}, syntax ⟦_⟧ as ⟪_⟫, i}
use Top.{ -_}
mod Kid
pub mod Kid2

pub x : T
x = use
"""
BELOW_AFTER = """-- use Top.{no}: a comment
{- use Top.{no} {- nested -} -}
use c.Top.{T}
pub use c.Top.Deep as D -- use Top.{no}
unfoldable pub use c.Top.{
  a, -- a comment, with a brace }
  b.{c as d, e},
}
use c.«Top».{f}
use c.Top.{g}
use package.store.X.{S}
use store
use Prim.Native.Nat.{ℕ}
use package.store.X.{S2}
use package.c.Top.{h}
use c.Plug.{syntax quote {_}, syntax ⟦_⟧ as ⟪_⟫, i}
use c.Top.{ -_}
mod Kid
pub mod Kid2

pub x : T
x = use
"""
# the same lines without brackets, then lines that give arguments, round the file's own line
FROM = """from Top use T
pub use Top.Deep as D
unfoldable pub from Top use
    a, -- a comment, with a brace }
    b.c as d, b.e,
from «Top» use f
from store.X use S
use store
from package.Top use h
from Plug use syntax quote {_}, syntax ⟦_⟧ as ⟪_⟫, i
unfoldable pub from Top use *
from Top use
mod Kid
mod U {ℓ}
    (A : Type ℓ) where
from Top {x = A}
    (λ (y : A). y) use j
use Top A as N
use (Top A).{k}
use (Top ..) as O
pub mod Kid2

from : T
from = t
"""
FROM_AFTER = re.sub(
    r"(?m)((?:^use|^from|pub use|pub from) \(?(?:package\.)?)(?=«?(?:Top|Plug))",
    r"\1c.",
    FROM.replace("from store", "from package.store"),
)


def cases():
    failed = []

    def expect(what, got, wanted):
        if got != wanted:
            failed.append(f"{what}: got {got!r}, wanted {wanted!r}")

