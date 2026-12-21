












            fail("%s isn't a module of its library" % file.path)
            fail("a library's name has only letters, digits and `_`, unlike %r" % name)
            fail("the logic already has a library named %s" % name)
        "_logic": attr.label(default = "//bazel:linux_logic"),
        "_script": attr.label(default = "//bazel:hash_library.sh", allow_single_file = True),
        "base": attr.label(doc = "A logic that this one adds to.", providers = [LogicInfo]),
        "bases": "The `hashes` of each logic that this one adds to, at any depth.",
        "checked": "The File of antt's cache for the libraries, if they have been checked.",
        "compiler": attr.label(doc = "The program finds it in $RATTLE.", executable = True, cfg = "target"),
        "data": attr.label_list(allow_files = True),
        "hashes": "The File that lists the libraries, each with a hash of its files.",
        "libraries": attr.label_keyed_string_dict(doc = "Each library with its name, after those that it imports."),
        "program": attr.label(allow_files = True, executable = True, cfg = "target"),
        "roots": "Each library's name and a file directly in its src/, with dependencies first.",
        "sources": "A depset of the libraries' Files.",
        bases = base.bases + earlier if base else [],
        checked = None,
        command = "set -e\nexec > %s\n%s" % (hashes.path, "\n".join(lines)),
        folder = roots[name].dirname
        hashes = hashes,
        if name in libraries or base and name in base.roots:
        if not (root.dirname.endswith("/src") and file.path.startswith(root.dirname + "/") and all([_is_plain(it) for it in names])):
        if not _is_plain(name):
        inputs = [ctx.file._script] + earlier + sources,
        libraries[name] = target[AnttLibraryInfo].srcs
        lines.append("bash %s %s '%s' %s" % (ctx.file._script.path, name, folder.replace("'", "'\\''"), paths))
        names = file.path.removeprefix(root.dirname + "/").removesuffix(".antt").split("/")
        outputs = [hashes],
        paths = " ".join([file.path.removeprefix(folder + "/") for file in files])
        roots = (base.roots if base else {}) | roots,
        sources = depset(sources, transitive = [base.sources] if base else []),
        words += [name, root.short_path.rpartition("/")[0]]
    """Returns a file directly in a library's src/, and checks that each is a module below that."""
    )
    )
    attrs = {
    attrs = {
    base = ctx.attr.base[LogicInfo] if ctx.attr.base else None
    ctx.actions.run_shell(
    ctx.actions.write(script, "#!/bin/sh\nexec env %s\n" % " ".join(words + ['"$@"']), is_executable = True)
    doc = "Runs a program on a folder for antt's cache, each library's name and folder, and then the test's args. Their list is in $LOGIC_HASHES.",
    doc = "The logic's libraries.",
    earlier = [base.hashes] if base else []
    fields = {
    for file in files:
    for name, files in libraries.items():
    for name, root in ctx.attr._logic[LogicInfo].roots.items():
    for target, name in ctx.attr.libraries.items():
    hashes = ctx.actions.declare_file(ctx.label.name + ".hashes")
    hashes = ctx.attr._logic[LogicInfo].hashes
    implementation = _logic_impl,
    implementation = _logic_test_impl,
    info = LogicInfo(
    libraries = {}
    lines = ["cat " + file.path for file in earlier]
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles([ctx.executable.program, hashes] + tools + ctx.files.data + ctx.files._logic))]
    return [info, DefaultInfo(files = info.sources), OutputGroupInfo(hashes = [hashes])]
    return name.replace("_", "").isalnum()
    return root
    root = sorted(files, key = lambda file: len(file.dirname))[0]
    roots = {name: _root(files) for name, files in libraries.items()}
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    sources = [file for files in libraries.values() for file in files]
    test = True,
    tools = [ctx.executable.compiler] if ctx.attr.compiler else []
    words = ["LOGIC_HASHES=" + hashes.short_path, ctx.executable.program.short_path, '"$TEST_TMPDIR/cache"']
    words = ["RATTLE=" + tool.short_path for tool in tools] + words
    },
    },
    },
"""The antt sources that the compiler reads when it proves a crate."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
)
)
def _is_plain(name):
def _logic_impl(ctx):
def _logic_test_impl(ctx):
def _root(files):
load(":antt.bzl", "AnttLibraryInfo")
logic = rule(
logic_test = rule(
LogicInfo = provider(
