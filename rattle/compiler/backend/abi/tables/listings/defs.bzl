






            antt = ctx.executable._antt.path,
            definition = ctx.attr.definition,
            header = ctx.file.header.path,
            lay_out = ctx.file._lay_out.path,
            module = library.folder + "/src/" + ctx.attr.module,
            out = out.path,
        "_antt": attr.label(default = "@antt_src//:antt", executable = True, cfg = "target"),
        "_lay_out": attr.label(default = "//bazel:lay_out.sh", allow_single_file = True),
        "definition": attr.string(),
        "header": attr.label(allow_single_file = True),
        "library": attr.label(providers = [AnttLibraryInfo]),
        "module": attr.string(),
        ),
        arguments = [ctx.actions.args().add_all(library.layout)],
        command = _COMMAND.format(
        inputs = depset([ctx.file.header], transitive = [library.sources]),
        outputs = [out],
        tools = [ctx.executable._antt, ctx.file._lay_out],
        use_default_shell_env = True,
    )
    _printed(name = name + "_source", tags = [], **printing)
    attrs = {
    ctx.actions.run_shell(
    implementation = _printed_impl,
    library = ctx.attr.library[AnttLibraryInfo]
    out = ctx.actions.declare_file("src/lib.rt")
    rattle_library(name = name, srcs = [name + "_source"], const_eval = True, root = name + "_source", large = large, logic = logic, proves_on_build = False, deps = deps)
    return [DefaultInfo(files = depset([out]))]
    },
"""
"""Makes a crate from the text that an antt definition computes."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
_COMMAND = """
_printed = rule(
cat {header} > {out}
def _printed_impl(ctx):
def printed_crate(name, deps, logic, large = False, **printing):
load("//bazel:antt.bzl", "AnttLibraryInfo")
load("//bazel:rules.bzl", "rattle_library")
set -euo pipefail
trap 'rm -rf "$tree"' EXIT
tree=$(mktemp -d)
{antt} nf --whole --no-cache "$tree/{module}" {definition} | tr -d '"' >> {out}
{lay_out} "$tree" "$@"
