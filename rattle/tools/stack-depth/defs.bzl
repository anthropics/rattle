# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""A test that a program's stack is bounded."""

load("//bazel:rules.bzl", "CrateInfo")

_LevelInfo = provider(doc = "How a program is built.", fields = ["is_all_baseline"])

def _level_impl(_target, ctx):
    # An unproved baseline build links the library's code at O3.
    attributes = ctx.rule.attr
    return [_LevelInfo(is_all_baseline = getattr(attributes, "baseline", False) and getattr(attributes, "proved", False))]

_level = aspect(implementation = _level_impl)

def _stack_test_impl(ctx):
    if not ctx.attr.program[_LevelInfo].is_all_baseline and not ctx.attr.as_baseline:
        fail("%s isn't proved with `baseline = True`, so its frames may be larger than those that this measures; set `as_baseline` to accept that" % ctx.attr.program.label)

    crate = ctx.attr.program[CrateInfo]
    mir, objects = crate.mir.to_list(), crate.unoptimized_objects.to_list()
    words = [ctx.executable._tool.short_path, ctx.attr.program.label.name, str(ctx.attr.stack_size)]
    words += [file.short_path for file in [ctx.file.recursion] + mir] + ["--"] + [file.short_path for file in objects]

