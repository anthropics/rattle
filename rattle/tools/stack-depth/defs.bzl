










        "_tool": attr.label(default = "//tools/stack-depth:stack_depth", executable = True, cfg = "target"),
        "as_baseline": attr.bool(doc = "Whether to measure a program that is built otherwise as if it had only baseline code."),
        "error": attr.string(doc = "If set, the check has to fail with an error that starts with this text."),
        "program": attr.label(providers = [CrateInfo], aspects = [_level], mandatory = True),
        "recursion": attr.label(doc = "The list of its cycles.", allow_single_file = True, mandatory = True),
        "stack_size": attr.int(doc = "In bytes.", mandatory = True),
        command = "! %s 2> $TEST_TMPDIR/errors && grep -F 'error: %s' $TEST_TMPDIR/errors" % (command, ctx.attr.error)
        fail("%s isn't proved with `baseline = True`, so its frames may be larger than those that this measures; set `as_baseline` to accept that" % ctx.attr.program.label)
    """Checks that the program has only the listed cycles of calls, and that its frames fit its stack."""
    # An unproved baseline build links the library's code at O3.
    _stack_test(**dict(kwargs, size = "medium"))
    attributes = ctx.rule.attr
    attrs = {
    command = " ".join(words)
    crate = ctx.attr.program[CrateInfo]
    ctx.actions.write(script, "#!/bin/sh\n%s\n" % command, is_executable = True)
    files = [ctx.executable._tool, ctx.file.recursion] + mir + objects
    if ctx.attr.error:
    if not ctx.attr.program[_LevelInfo].is_all_baseline and not ctx.attr.as_baseline:
    implementation = _stack_test_impl,
    mir, objects = crate.mir.to_list(), crate.unoptimized_objects.to_list()
    return [_LevelInfo(is_all_baseline = getattr(attributes, "baseline", False) and getattr(attributes, "proved", False))]
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(files))]
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    test = True,
    words += [file.short_path for file in [ctx.file.recursion] + mir] + ["--"] + [file.short_path for file in objects]
    words = [ctx.executable._tool.short_path, ctx.attr.program.label.name, str(ctx.attr.stack_size)]
    },
"""A test that a program's stack is bounded."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
_level = aspect(implementation = _level_impl)
_LevelInfo = provider(doc = "How a program is built.", fields = ["is_all_baseline"])
_stack_test = rule(
def _level_impl(_target, ctx):
def _stack_test_impl(ctx):
def stack_test(**kwargs):
load("//bazel:rules.bzl", "CrateInfo")
