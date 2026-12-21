# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Links and runs a program after raising the alignment of its statics."""

load("//bazel:limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load("//bazel:rules.bzl", "CrateInfo")

def _realigned_test_impl(ctx):
    objects = ctx.attr.crate[CrateInfo].objects.to_list()
    tools = [ctx.executable._rattle, ctx.executable._realign]
    images = [ctx.executable.image] if ctx.attr.image else []
    text = """#!/bin/sh -e
{realign} {widest} {own} $TEST_TMPDIR/object
{rattle} link --crate-name {name} --output $TEST_TMPDIR/program --unproved {limits} {image} $TEST_TMPDIR/object {others}
$TEST_TMPDIR/program {widest}
""".format(
        rattle = tools[0].short_path,
        realign = tools[1].short_path,
        widest = ctx.attr.widest,
        name = ctx.attr.crate.label.name.split(".")[0],
