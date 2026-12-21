# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Makes a crate from the text that an antt definition computes."""

load("//bazel:antt.bzl", "AnttLibraryInfo")
load("//bazel:rules.bzl", "rattle_library")

_COMMAND = """
set -euo pipefail
tree=$(mktemp -d)
trap 'rm -rf "$tree"' EXIT
{lay_out} "$tree" "$@"
cat {header} > {out}
{antt} nf --whole --no-cache "$tree/{module}" {definition} | tr -d '"' >> {out}
"""

def _printed_impl(ctx):
    library = ctx.attr.library[AnttLibraryInfo]
    out = ctx.actions.declare_file("src/lib.rt")

    ctx.actions.run_shell(
        command = _COMMAND.format(
            antt = ctx.executable._antt.path,
            definition = ctx.attr.definition,
            header = ctx.file.header.path,
            lay_out = ctx.file._lay_out.path,
