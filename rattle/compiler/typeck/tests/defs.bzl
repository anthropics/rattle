


        "data": attr.label_list(allow_files = True),
        "program": attr.label(executable = True, cfg = "target", mandatory = True),
    attrs = {
    ctx.actions.symlink(output = link, target_file = ctx.executable.program, is_executable = True)
    implementation = _program_test_impl,
    link = ctx.actions.declare_file(ctx.label.name)
    return [DefaultInfo(executable = link, runfiles = ctx.runfiles(ctx.files.data))]
    test = True,
    },
"""A test that runs a program on files from any package."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
def _program_test_impl(ctx):
program_test = rule(
