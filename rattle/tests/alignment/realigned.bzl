




        "_rattle": attr.label(default = "//bazel:rattle", executable = True, cfg = "target"),
        "_realign": attr.label(default = "//tests/alignment/realign", executable = True, cfg = "target"),
        "crate": attr.label(providers = [CrateInfo]),
        "image": attr.label(executable = True, cfg = "target"),
        "widest": attr.string(),
        image = " ".join(["--image " + file.short_path for file in images]),
        limits = " ".join(limit_words(ctx)),
        name = ctx.attr.crate.label.name.split(".")[0],
        others = " ".join([file.short_path for file in objects if file.owner != ctx.attr.crate.label]),
        own = " ".join([file.short_path for file in objects if file.owner == ctx.attr.crate.label]),
        rattle = tools[0].short_path,
        realign = tools[1].short_path,
        widest = ctx.attr.widest,
    )
    attrs = LIMIT_ATTRIBUTES | {
    ctx.actions.write(script, text, is_executable = True)
    images = [ctx.executable.image] if ctx.attr.image else []
    implementation = _realigned_test_impl,
    objects = ctx.attr.crate[CrateInfo].objects.to_list()
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(tools + images + objects))]
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    test = True,
    text = """#!/bin/sh -e
    tools = [ctx.executable._rattle, ctx.executable._realign]
    },
""".format(
"""Links and runs a program after raising the alignment of its statics."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
$TEST_TMPDIR/program {widest}
)
def _realigned_test_impl(ctx):
load("//bazel:limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load("//bazel:rules.bzl", "CrateInfo")
realigned_test = rule(
{rattle} link --crate-name {name} --output $TEST_TMPDIR/program --unproved {limits} {image} $TEST_TMPDIR/object {others}
{realign} {widest} {own} $TEST_TMPDIR/object
