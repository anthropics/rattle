# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The antt sources that the compiler reads when it proves a crate."""

load(":antt.bzl", "AnttLibraryInfo")

LogicInfo = provider(
    doc = "The logic's libraries.",
    fields = {
        "bases": "The `hashes` of each logic that this one adds to, at any depth.",
        "checked": "The File of antt's cache for the libraries, if they have been checked.",
        "hashes": "The File that lists the libraries, each with a hash of its files.",
        "roots": "Each library's name and a file directly in its src/, with dependencies first.",
        "sources": "A depset of the libraries' Files.",
    },
)

def _is_plain(name):
    return name.replace("_", "").isalnum()

def _root(files):
    """Returns a file directly in a library's src/, and checks that each is a module below that."""
    root = sorted(files, key = lambda file: len(file.dirname))[0]
    for file in files:
        names = file.path.removeprefix(root.dirname + "/").removesuffix(".antt").split("/")
        if not (root.dirname.endswith("/src") and file.path.startswith(root.dirname + "/") and all([_is_plain(it) for it in names])):
            fail("%s isn't a module of its library" % file.path)
    return root

def _logic_impl(ctx):
    base = ctx.attr.base[LogicInfo] if ctx.attr.base else None
    libraries = {}
    for target, name in ctx.attr.libraries.items():
        if name in libraries or base and name in base.roots:
            fail("the logic already has a library named %s" % name)
        if not _is_plain(name):
            fail("a library's name has only letters, digits and `_`, unlike %r" % name)
        libraries[name] = target[AnttLibraryInfo].srcs

    roots = {name: _root(files) for name, files in libraries.items()}
    sources = [file for files in libraries.values() for file in files]

    earlier = [base.hashes] if base else []
    lines = ["cat " + file.path for file in earlier]
    for name, files in libraries.items():
        folder = roots[name].dirname
        paths = " ".join([file.path.removeprefix(folder + "/") for file in files])
        lines.append("bash %s %s '%s' %s" % (ctx.file._script.path, name, folder.replace("'", "'\\''"), paths))
