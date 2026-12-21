
























            arguments = arguments,
            input = input,
            name = program + "_test",
            output = output,
            program = program,
            programs.append(name + suffix)
            rattle_binary(name = name + suffix, **(kwargs | {"fallback": False, "o3": True, "whole_program": is_whole}))
            signal = signal,
            size = "small",
            status = status,
            tags = ["manual", "needs_loopback", "runs_program"] if loopback else ["manual", "needs_processor", "runs_program"] if kwargs.get("processor") else kwargs.get("tags", []) + ["runs_program"],
            ulimits = ulimits,
            variables = variables,
        "_rattle": attr.label(default = "//bazel:rattle", executable = True, cfg = "target"),
        "_rattle": attr.label(default = "//bazel:rattle", executable = True, cfg = "target"),
        "arguments": attr.string_list(),
        "const_eval": attr.bool(default = True),
        "crate": attr.label(providers = [CrateInfo]),
        "deps": attr.label_list(providers = [CrateInfo]),
        "expected": attr.label(allow_single_file = True),
        "has": attr.string(mandatory = True),
        "input": attr.label(allow_single_file = True),
        "lacks": attr.string(mandatory = True),
        "output": attr.label(allow_single_file = True),
        "output": attr.label(allow_single_file = True),
        "program": attr.label(executable = True, cfg = "target"),
        "program": attr.label(providers = [CrateInfo]),
        "signal": attr.string(),
        "src": attr.label(allow_single_file = [".rs", ".rt"]),
        "status": attr.int(),
        "status": attr.int(),
        "ulimits": attr.string_list(),
        "variables": attr.string_dict(),
        )
        _run_test(
        arguments = " ".join(["'%s'" % word for word in ctx.attr.arguments]) or "$TEST_TMPDIR",
        fail("%s isn't proved" % program)
        for suffix, is_whole in [(".o3", True), (".o3_crates", False)]:
        has = ctx.attr.has,
        input = ctx.file.input.short_path if ctx.file.input else "/dev/null",
        interpreter_test(name = name + "_interpreter_test", program = name, status = status, output = output)
        lacks = ctx.attr.lacks,
        limits = " ".join(limit_words(ctx)),
        limits = "".join(["ulimit %s || exit\n" % limit for limit in ctx.attr.ulimits]),
        mir = " ".join([file.short_path for file in mir]),
        name = ctx.attr.program.label.name,
        object = files[0].short_path,
        outcome = "aborted.*" if ctx.attr.status in (PANICKED, OVERFLOWED) else "returned %d" % ctx.attr.status,
        output = ctx.file.output.short_path if ctx.file.output else "/dev/null",
        output = ctx.file.output.short_path if ctx.file.output else "/dev/null",
        program = program.short_path,
        programs.append(name + ".baseline")
        rattle = rattle.short_path,
        rattle_binary(name = name + ".baseline", **(kwargs | {"baseline": True}))
        signal = _SIGNAL.format(ctx.attr.signal) if ctx.attr.signal else "",
        status = ctx.attr.status,
        variables = "".join(["%s='%s' " % it for it in ctx.attr.variables.items()]),
    """
    """Builds the program NAME. NAME_test runs it on these arguments, or else on a scratch directory, with
    """Checks that compiling `src` fails, and prints exactly `expected`."""
    """Checks that some symbol in a crate's object matches `has`, and none matches `lacks`."""
    """Gets the verdict of a program that is declared above it, without running the program."""
    """Joins a library to an image that has a foreign `main`. NAME_test runs that, as for a program."""
    """Proves a crate without building its code."""
    )
    )
    )
    _errors_test(**dict(kwargs))
    _imports_test(**dict(kwargs, size = "small"))
    _run_test(name = name + "_test", program = name, status = status, size = "small", tags = ["runs_program"])
    _theorem_test(name = name, tags = tags, **kwargs)
    _verdict_test(name = name, program = program, size = "small", tags = tags, **kwargs)
    A program with `o3` or `baseline` has no such twin.
    A verdict, or a build at O3, fails if its first try does.
    attrs = LIMIT_ATTRIBUTES | {
    attrs = {
    attrs = {
    attrs = {
    attrs = {"crate": attr.label(providers = [ProofInfo])},
    attrs = {"program": attr.label(executable = True, cfg = "target")},
    ctx.actions.write(script, "#!/bin/sh\n" + text, is_executable = True)
    declared = native.existing_rule(program.removeprefix(":"))
    doc = "Proves a crate without building its code.",
    files = [file for file in ctx.attr.crate[CrateInfo].objects.to_list() if file.owner == ctx.attr.crate.label]
    for program in programs:
    if declared["kind"] == "_hosted_binary" or not declared.get("proved", True):
    if interpret and not input:
    if not kwargs.get("o3") and not kwargs.get("baseline"):
    if optimize_too:
    implementation = _errors_test_impl,
    implementation = _imports_test_impl,
    implementation = _interpreter_test_impl,
    implementation = _run_test_impl,
    implementation = _theorem_test_impl,
    implementation = _verdict_test_impl,
    interfaces = [dep[CrateInfo].interface for dep in ctx.attr.deps]
    kwargs.pop("fuel", None)
    layouts = [dep[CrateInfo].codegen_interface for dep in ctx.attr.deps if ctx.attr.const_eval]
    NAME.baseline is the same program from the baseline generator, and it has a test too.
    NAME_interpreter_test runs the program's MIR instead, unless it has an input.
    program = ctx.executable.program
    program = ctx.executable.program
    programs = [name]
    proof = ctx.attr.crate[ProofInfo]
    rattle, mir = ctx.executable._rattle, ctx.attr.program[CrateInfo].mir.to_list()
    rattle, source, expected = ctx.executable._rattle, ctx.file.src, ctx.file.expected
    rattle_binary(name = name, **({"fallback": False} | kwargs))
    rattle_join(name = name, **kwargs)
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(files))]
    return _script(ctx, "test -s %s\n" % program.short_path, [program])
    return _script(ctx, "test -s %s\n" % proof.theorem.short_path, [proof.theorem]) + [OutputGroupInfo(_validation = proof.checks)]
    return _script(ctx, text, [program] + ctx.files.input + ctx.files.output)
    return _script(ctx, text, [rattle, source, expected] + interfaces + layouts)
    return _script(ctx, text, [rattle] + mir + ctx.files.output)
    return _script(ctx, text, files)
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    So do those of a program that names a `processor`, which the machine may lack.
    step = "object --baseline" if ctx.attr.const_eval else "interface"
    test = True,
    test = True,
    test = True,
    test = True,
    test = True,
    test = True,
    text = """
    text = """
    text = """
    text = "grep -q '{has}' {object} && ! grep -q '{lacks}' {object}\n".format(
    these `ulimit` options and environment variables, and checks its status and output.
    With `loopback`, its tests need a network of their own, so they run only when named.
    With `optimize_too`, NAME.o3 and NAME.o3_crates are built at O3, as one program and crate by crate.
    With a `signal`, they send the program that one once it has printed something.
    words += ["--codegen-interface $root/" + file.short_path for file in layouts]
    words += ["--interface $root/" + interface.short_path for interface in interfaces]
    words += [] if interfaces else ["--library-crates app"]
    words = ["$root/" + rattle.short_path, step, "--crate-name app", "--output /dev/null"]
    },
    },
    },
    },
""".format(
""".format(
""".format(command = " ".join(words), source = source.short_path, expected = expected.short_path)
"""Rules for testing the compiler on whole programs."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The statuses that a shell reports for a program that dies of SIGILL and of SIGTRAP.
)
)
)
)
)
)
[ $? = 1 ] && diff -u $root/{expected} $TEST_TMPDIR/errors
[ $status = {status} ] && cmp {output} $TEST_TMPDIR/output
_errors_test = rule(
_imports_test = rule(
_run_test = rule(
_SIGNAL = """ &
_theorem_test = rule(
_verdict_test = rule(
cat $TEST_TMPDIR/outcome
cd "$(dirname {source})"
def _errors_test_impl(ctx):
def _imports_test_impl(ctx):
def _interpreter_test_impl(ctx):
def _run_test_impl(ctx):
def _script(ctx, text, files):
def _theorem_test_impl(ctx):
def _verdict_test_impl(ctx):
def errors_test(**kwargs):
def imports_test(**kwargs):
def joined_test(name, status = 0, **kwargs):
def program_test(name, status = 0, input = None, output = None, interpret = True, optimize_too = False, loopback = False, ulimits = ["-s 8192"], arguments = [], variables = {}, signal = None, **kwargs):
def theorem_test(name, tags = [], **kwargs):
def verdict_test(name, program, tags = [], **kwargs):
echo "exited with $status"
head -n 1 $TEST_TMPDIR/outcome | grep -qx '{outcome}' && cmp {output} $TEST_TMPDIR/output
interpreter_test = rule(
kill -{} $!
load("//bazel:limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load("//bazel:proofs.bzl", "ProofInfo")
load("//bazel:rules.bzl", "CrateInfo", "rattle_binary", "rattle_join")
OVERFLOWED = 133
PANICKED = 132
root=$PWD
status=$?
wait $!"""
while [ ! -s $TEST_TMPDIR/output ] && kill -0 $!; do sleep 0.01; done
{command} "$(basename {source})" 2> $TEST_TMPDIR/errors
{limits}{variables}{program} {arguments} < {input} > $TEST_TMPDIR/output{signal}
{rattle} interpret --crate-name {name} --output $TEST_TMPDIR/outcome {limits} {mir} > $TEST_TMPDIR/output || exit
