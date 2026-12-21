# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Rules for testing the compiler on whole programs."""

load("//bazel:limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load("//bazel:proofs.bzl", "ProofInfo")
load("//bazel:rules.bzl", "CrateInfo", "rattle_binary", "rattle_join")

# The statuses that a shell reports for a program that dies of SIGILL and of SIGTRAP.
PANICKED = 132
OVERFLOWED = 133

def _script(ctx, text, files):
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    ctx.actions.write(script, "#!/bin/sh\n" + text, is_executable = True)
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(files))]

_SIGNAL = """ &
while [ ! -s $TEST_TMPDIR/output ] && kill -0 $!; do sleep 0.01; done
kill -{} $!
wait $!"""

def _run_test_impl(ctx):
    program = ctx.executable.program
    text = """
{limits}{variables}{program} {arguments} < {input} > $TEST_TMPDIR/output{signal}
status=$?
echo "exited with $status"
[ $status = {status} ] && cmp {output} $TEST_TMPDIR/output
""".format(
        limits = "".join(["ulimit %s || exit\n" % limit for limit in ctx.attr.ulimits]),
        variables = "".join(["%s='%s' " % it for it in ctx.attr.variables.items()]),
        program = program.short_path,
        arguments = " ".join(["'%s'" % word for word in ctx.attr.arguments]) or "$TEST_TMPDIR",
        input = ctx.file.input.short_path if ctx.file.input else "/dev/null",
        output = ctx.file.output.short_path if ctx.file.output else "/dev/null",
        signal = _SIGNAL.format(ctx.attr.signal) if ctx.attr.signal else "",
        status = ctx.attr.status,
    )
    return _script(ctx, text, [program] + ctx.files.input + ctx.files.output)

_run_test = rule(
    implementation = _run_test_impl,
    attrs = {
        "arguments": attr.string_list(),
        "input": attr.label(allow_single_file = True),
        "output": attr.label(allow_single_file = True),
        "program": attr.label(executable = True, cfg = "target"),
        "signal": attr.string(),
        "status": attr.int(),
        "ulimits": attr.string_list(),
        "variables": attr.string_dict(),
    },
    test = True,
)

def _interpreter_test_impl(ctx):
    rattle, mir = ctx.executable._rattle, ctx.attr.program[CrateInfo].mir.to_list()
    text = """
{rattle} interpret --crate-name {name} --output $TEST_TMPDIR/outcome {limits} {mir} > $TEST_TMPDIR/output || exit
cat $TEST_TMPDIR/outcome
head -n 1 $TEST_TMPDIR/outcome | grep -qx '{outcome}' && cmp {output} $TEST_TMPDIR/output
""".format(
        rattle = rattle.short_path,
        name = ctx.attr.program.label.name,
        limits = " ".join(limit_words(ctx)),
        mir = " ".join([file.short_path for file in mir]),
        outcome = "aborted.*" if ctx.attr.status in (PANICKED, OVERFLOWED) else "returned %d" % ctx.attr.status,
        output = ctx.file.output.short_path if ctx.file.output else "/dev/null",
    )
    return _script(ctx, text, [rattle] + mir + ctx.files.output)

interpreter_test = rule(
    implementation = _interpreter_test_impl,
    attrs = LIMIT_ATTRIBUTES | {
        "output": attr.label(allow_single_file = True),
        "program": attr.label(providers = [CrateInfo]),
        "status": attr.int(),
        "_rattle": attr.label(default = "//bazel:rattle", executable = True, cfg = "target"),
    },
    test = True,
)

def _theorem_test_impl(ctx):
    proof = ctx.attr.crate[ProofInfo]
    return _script(ctx, "test -s %s\n" % proof.theorem.short_path, [proof.theorem]) + [OutputGroupInfo(_validation = proof.checks)]

_theorem_test = rule(
    doc = "Proves a crate without building its code.",
    implementation = _theorem_test_impl,
    attrs = {"crate": attr.label(providers = [ProofInfo])},
    test = True,
)

def theorem_test(name, tags = [], **kwargs):
    """Proves a crate without building its code."""
    _theorem_test(name = name, tags = tags, **kwargs)

def _verdict_test_impl(ctx):
    program = ctx.executable.program
    return _script(ctx, "test -s %s\n" % program.short_path, [program])

_verdict_test = rule(
    implementation = _verdict_test_impl,
    attrs = {"program": attr.label(executable = True, cfg = "target")},
    test = True,
)

