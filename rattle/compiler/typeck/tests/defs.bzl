# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""A test that runs a program on files from any package."""

def _program_test_impl(ctx):
    link = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.symlink(output = link, target_file = ctx.executable.program, is_executable = True)
    return [DefaultInfo(executable = link, runfiles = ctx.runfiles(ctx.files.data))]
