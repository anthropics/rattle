# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Rules for the crates that this compiler builds.

Each step is its own action, so no crate waits for another's object or proofs. Compiling reads only the
crate's source and its direct dependencies' interfaces, so an edit stops at the first crate whose
interfaces stay the same. Proving also reads those dependencies' contracts, and the standard library's.

An unproved binary links the standard library's code at O3, whatever the level of its own.

A binary gets a dev build, or with `o3 = True` the fastest code (compiler/backend). A proved one is compiled whole,
by its verdict. In an unproved dev build, each object also reads the generic and inline bodies of every crate below.

NAME.tests is the same crate as a library, with its tests. Building a proved crate proves that too, and every crate below.
Building an unproved one proves nothing, and nor does building a library with `--output_groups=code`.

A crate is identified by its target's name alone, so two crates in one program can't share one.
TODO(crate-ids): give each crate an id apart from its name.
"""

load(":dev.bzl", "dev_script")
load(":foreign.bzl", "FOREIGN_ATTRIBUTES", "ForeignInfo", "compile_shims", "foreign_info", "image_library", "link_image")
load(":limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load(":malloc.bzl", "MALLOC_TUNING")
load(":proofs.bzl", "PROOF_ATTRIBUTES", "ProofInfo", "crate_name", "crate_words", "if_io_tests", "is_io_harness", "is_library", "prove_and_compile", "prove_crate")

CrateInfo = provider(
    doc = "A compiled crate.",
    fields = {
        "interface": "The File of its signatures and types, which its dependents are checked against.",
        "codegen_interface": "The File of its layouts and inline functions, for its dependents' code.",
        "mir": "A depset of the File of its MIR and those of all the crates below it, for the interpreter.",
        "objects": "A depset of its baseline object File and those of all the crates below it. The library's are at O3.",
        "unoptimized_objects": "The same, with the library's baseline objects too.",
        "bodies": "A depset of the File of its bodies, and those of all the crates below it.",
        "named_interfaces": "A depset of its name with its interface, and those of all the crates below it.",
        "exports": "A depset of the File of its generic and inline bodies, and those of all the crates below it.",
        "dev_objects": "Like objects, for a dev build.",
        "o3_objects": "Like objects, at O3.",
        "whole_program_object": "The File of one object at O3, for it and all the crates below it.",
        "test_list": "The File that lists its tests.",
    },
)

# This leaves the amount to the compiler.
_DEFAULT_FUEL = -1

# Every unproved program waits for the library's code at O3.
_LIBRARY_THREADS = 8

def _run_step(ctx, step, extension, arguments, inputs, other_outputs = [], least_threads = 1):
    threads = max(ctx.attr.threads, least_threads)
    output = ctx.actions.declare_file("%s.%s" % (ctx.label.name, extension))

    common = ctx.actions.args()
    common.add(step)
    common.add_all(crate_words(ctx))
    common.add("--threads", threads)
    common.add("--output", output)
    if output.extension == "unproved":
        common.add("--unproved")
    common.add_all(limit_words(ctx))

    ctx.actions.run(
        executable = ctx.executable._rattle,
        arguments = [common, arguments],
        inputs = inputs,
        outputs = [output] + other_outputs,
        env = MALLOC_TUNING,
        execution_requirements = {"cpu:%d" % threads: ""},
        mnemonic = "Rattle" + step.title().replace("-", ""),
        progress_message = "Running the %s step of %%{label}" % step,
    )
    return output

def _run_source_step(ctx, step, extension, codegen_interfaces = [], other_outputs = {}, options = []):
    interfaces = [dep[CrateInfo].interface for dep in ctx.attr.deps]

    arguments = ctx.actions.args().add_all(options)
    arguments.add_all(interfaces, before_each = "--interface")
    arguments.add_all(codegen_interfaces, before_each = "--codegen-interface")
    for option, file in other_outputs.items():
        arguments.add(option, file)
    arguments.add(ctx.file.root)
    return _run_step(ctx, step, extension, arguments, ctx.files.srcs + interfaces + codegen_interfaces, other_outputs.values())

def _for_constants(ctx):
    """The codegen interfaces that every step of the crate takes. Most crates need none, and wait for none."""
    return [dep[CrateInfo].codegen_interface for dep in ctx.attr.deps] if ctx.attr.const_eval else []

def _optimize(ctx, extension, options, bodies, below, least_threads = 1):
    arguments = ctx.actions.args().add(bodies).add_all(below).add_all(options)
    return _run_step(ctx, "object", extension, arguments, depset([bodies], transitive = [below]), least_threads = least_threads)

def _fuel_options(ctx):
    return [] if ctx.attr.fuel == _DEFAULT_FUEL else ["--fuel", str(ctx.attr.fuel)]

def _above(file, below):
    return depset([file], transitive = below, order = "postorder")

def _check_names(named_interfaces):
    targets = {}
    for name, interface in named_interfaces.to_list():
        first = targets.setdefault(name, interface.owner)
        if first != interface.owner:
            fail("%s and %s are both crates named `%s`, so rename one" % (first, interface.owner, name))

def _compile(ctx):
    deps = [dep[CrateInfo] for dep in ctx.attr.deps]
    below = [dep.codegen_interface for dep in deps]

    layouts = ctx.actions.declare_file(ctx.label.name + ".rtc")
    export = ctx.actions.declare_file(ctx.label.name + ".rtg")
    bodies = _run_source_step(ctx, "bodies", "rtb", below, {"--export-output": export})
    exports_below = depset(transitive = [dep.exports for dep in deps])
    bodies_below = depset(transitive = [dep.bodies for dep in deps])

    # `rattle build` links the .rts that lies beside a crate's interface, or with `--baseline` the .rto. At O3 it reads the .rtb.
    ships_optimized = is_library(ctx) and not ctx.attr.keeps_tests
    plain, optimized, threads = ("baseline.rto", "rto", _LIBRARY_THREADS) if ships_optimized else ("rto", "crates.rts", 1)
    baseline = _run_source_step(ctx, "object", plain, below, options = ["--baseline"])
    at_o3 = _optimize(ctx, optimized, ["-O3"], bodies, bodies_below, threads)
    if ships_optimized:
        dev = ctx.actions.declare_file(ctx.label.name + ".rts")
        ctx.actions.symlink(output = dev, target_file = at_o3)
    else:
        dev = _optimize(ctx, "rts", _fuel_options(ctx), bodies, exports_below)

    interface = _run_source_step(ctx, "interface", "rti", below, {"--codegen-output": layouts})
    named_interfaces = depset([(crate_name(ctx), interface)], transitive = [dep.named_interfaces for dep in deps])
    _check_names(named_interfaces)

    return CrateInfo(
        interface = interface,
        codegen_interface = layouts,
        mir = depset([_run_source_step(ctx, "mir", "rtm", _for_constants(ctx))], transitive = [dep.mir for dep in deps]),
        objects = _above(at_o3 if ships_optimized else baseline, [dep.objects for dep in deps]),
        unoptimized_objects = _above(baseline, [dep.unoptimized_objects for dep in deps]),
        bodies = depset([bodies], transitive = [bodies_below]),
        named_interfaces = named_interfaces,
        exports = depset([export], transitive = [exports_below]),
        dev_objects = _above(dev, [dep.dev_objects for dep in deps]),
        o3_objects = _above(at_o3, [dep.o3_objects for dep in deps]),
        whole_program_object = _optimize(ctx, "program.rts", ["-O3", "--whole-program"], bodies, bodies_below),
        test_list = _run_source_step(ctx, "test-list", "test-list", below),
    )

def _runtime_options(ctx):
    words = []
    for name in _RUNTIME_CONFIG:
        if getattr(ctx.attr, name, 0):
            words += ["--" + name.replace("_", "-"), str(getattr(ctx.attr, name))]
    return words

def _link(ctx, step, extension, objects, images = []):
    arguments = ctx.actions.args().add_all(images, before_each = "--image").add_all(objects)
    arguments.add_all(_runtime_options(ctx))
    return _run_step(ctx, step, extension, arguments, depset(images, transitive = [objects]))

def _check_level(ctx):
    if ctx.attr.o3 and ctx.attr.baseline:
        fail("a program has only one of `o3` and `baseline`")
    if ctx.attr.fuel != _DEFAULT_FUEL and (ctx.attr.o3 or ctx.attr.baseline):
        fail("only a dev build takes `fuel`")
    if ctx.attr.whole_program and not ctx.attr.o3:
        fail("`whole_program` needs `o3`")
    if _profile(ctx) and not ctx.attr.o3:
        fail("`profile` needs `o3`")

def _profile(ctx):
    return getattr(ctx.files, "profile", [])

def _level_options(ctx):
    _check_level(ctx)
    if ctx.attr.baseline:
        return ["--baseline"]

    words = ["-O3"] if ctx.attr.o3 else _fuel_options(ctx)
    if ctx.attr.whole_program:
        words.append("--whole-program")
    if not getattr(ctx.attr, "fallback", True):
        words.append("--no-fallback")
    return words + [word for file in _profile(ctx) for word in ["--profile", file.path]]

def _hints(ctx, crate):
    """The bodies that guide a verdict."""
    return [] if ctx.attr.baseline else crate.bodies.to_list()

def _unproved_objects(ctx, crate):
    _check_level(ctx)
    if ctx.attr.o3:
        return depset([crate.whole_program_object]) if ctx.attr.whole_program else crate.o3_objects
    return crate.objects if ctx.attr.baseline else crate.dev_objects

def _prove(ctx, is_program):
    is_shared = not (is_program or ctx.attr.keeps_tests)
    return prove_crate(ctx, [dep[CrateInfo].interface for dep in ctx.attr.deps], _for_constants(ctx), is_shared)

def _verdict(ctx, options, bodies, listed):
    interfaces = [dep[CrateInfo].interface for dep in ctx.attr.deps] if is_io_harness(ctx) else []
    return prove_and_compile(ctx, _prove(ctx, is_program = True), options + if_io_tests(ctx, interfaces), bodies, interfaces + _profile(ctx), listed)

def _publish(ctx, linked):
    executable = ctx.actions.declare_file(ctx.label.name)
    ctx.actions.run_shell(
        # A symbolic link would lead to the next build's file before that one is proved.
        command = 'cp "$1" "$2"',
        arguments = [linked.path, executable.path],
        inputs = [linked],
        outputs = [executable],
        mnemonic = "RattlePublish",
    )
    return executable

def _library_impl(ctx):
    crate = _compile(ctx)
    beside = [crate.bodies, crate.dev_objects, crate.exports, crate.objects]
    code = depset([crate.interface, crate.codegen_interface], transitive = beside)
    common = [crate, foreign_info(ctx), OutputGroupInfo(code = code)]
    if not ctx.attr.proved:
        return common + [DefaultInfo(files = code)]

    # These can't be validations, which Bazel would run for an unproved dependent too.
    proof = _prove(ctx, is_program = False)
    return common + [proof, DefaultInfo(files = depset(transitive = [code, proof.checks]))]

def _build_whole(ctx, crate):
    """Compiles every crate's bodies in one step, as a verdict would."""
    crates = crate.named_interfaces.to_list()
    words = _level_options(ctx) + _runtime_options(ctx) + ["%s=%s" % (name, interface.path) for name, interface in crates]
    inputs = depset([interface for _, interface in crates] + _profile(ctx), transitive = [crate.bodies])
    return _run_step(ctx, "build", "unproved", ctx.actions.args().add_all(words), inputs)

def _binary_impl(ctx):
    if foreign_info(ctx).shims:
        fail("a crate below this program calls foreign code, so the program needs `cc_deps = []`")

    crate, listed, checks = _compile(ctx), [], []
    if ctx.attr.proved:
        checks = ctx.attr.with_tests[ProofInfo].checks

        # An IO harness with no test writes no list, so only the plain harness declares one. The two would be equal.
        if ctx.attr.axioms and not is_io_harness(ctx):
            listed.append(ctx.actions.declare_file(ctx.label.name + ".verdict.axioms"))
        executable = _verdict(ctx, _level_options(ctx) + _runtime_options(ctx), _hints(ctx, crate), listed)
    elif ctx.attr.o3:
        executable = _build_whole(ctx, crate)
    else:
        executable = _link(ctx, "link", "unproved", _unproved_objects(ctx, crate))
    published = _publish(ctx, executable)
    return [crate, DefaultInfo(executable = published, files = depset([published] + listed)), OutputGroupInfo(_validation = checks)]

def _test_impl(ctx):
    files = [ctx.file._runner, ctx.executable.harness, ctx.executable.io_harness, ctx.attr.crate[CrateInfo].test_list]

    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    command = " ".join([file.short_path for file in files])
    ctx.actions.write(script, '#!/bin/sh\nexec %s "$@"\n' % command, is_executable = True)
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(files))]

def _dev_impl(ctx):
    return [dev_script(ctx, [dep[CrateInfo].interface for dep in ctx.attr.deps], _for_constants(ctx))]

def _shims_impl(ctx):
    return [DefaultInfo(files = depset([_run_source_step(ctx, "shims", "rs", _for_constants(ctx))]))]

def _imports_impl(ctx):
    objects = _unproved_objects(ctx, ctx.attr.crate[CrateInfo])
    return [DefaultInfo(files = depset([_run_step(ctx, "imports", "o", ctx.actions.args().add_all(objects), objects)]))]
