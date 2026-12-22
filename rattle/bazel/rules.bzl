

























































































            fail("%s and %s are both crates named `%s`, so rename one" % (first, interface.owner, name))
            fail("%s calls no foreign code, so it has no use for `foreign_stack` or foreign `axioms`" % name)
            fail("the crate `%s` adds foreign code to this program, so `axioms` needs a path in it" % name)
            listed.append(ctx.actions.declare_file(ctx.label.name + ".verdict.axioms"))
            words += ["--" + name.replace("_", "-"), str(getattr(ctx.attr, name))]
        "_runner": attr.label(default = "//bazel:run_tests.sh", allow_single_file = True),
        "bodies": "A depset of the File of its bodies, and those of all the crates below it.",
        "codegen_interface": "The File of its layouts and inline functions, for its dependents' code.",
        "crate": attr.label(providers = [CrateInfo]),
        "deps": ([Label("//library/core")] if uses_core else []) + deps,
        "deps": attributes["deps"] + test_deps,
        "dev_objects": "Like objects, for a dev build.",
        "exports": "A depset of the File of its generic and inline bodies, and those of all the crates below it.",
        "foreign_stack": str(foreign_stack) if foreign_stack else None,
        "harness": attr.label(executable = True, cfg = "target"),
        "interface": "The File of its signatures and types, which its dependents are checked against.",
        "io_harness": attr.label(executable = True, cfg = "target"),
        "keeps_tests": True,
        "mir": "A depset of the File of its MIR and those of all the crates below it, for the interpreter.",
        "named_interfaces": "A depset of its name with its interface, and those of all the crates below it.",
        "o3_objects": "Like objects, at O3.",
        "objects": "A depset of its baseline object File and those of all the crates below it. The library's are at O3.",
        "proofs": native.glob(["proofs/**/*.antt"], allow_empty = True),
        "root": root,
        "sliced": False,
        "specs": native.glob(["specs/**/*.antt", "lemmas/**/*.antt"], allow_empty = True),
        "srcs": native.glob(["src/**"], allow_empty = True),
        "stack_size": str(stack_size) if stack_size else None,
        "table_space": str(table_space) if table_space else None,
        "tags": ["manual"],
        "test_list": "The File that lists its tests.",
        "unoptimized_objects": "The same, with the library's baseline objects too.",
        "unproved": attributes.get("unproved", []) + unproved_tests,
        "visibility": ["//visibility:public"],
        "whole_program_object": "The File of one object at O3, for it and all the crates below it.",
        # A symbolic link would lead to the next build's file before that one is proved.
        # An IO harness with no test writes no list, so only the plain harness declares one. The two would be equal.
        _binary(name = name, **(_with_tests(name, test_deps, unproved_tests, attributes) | config))
        _conditional_binary(name = name, axioms = axioms, crate = crate, fallback = fallback, image = image, profile = profile, **(common | level | config | proving))
        _dev(name = name + ".dev", tags = ["manual"], **_among(attributes, _ATTRIBUTES))
        _hosted_binary(name = name, crate = crate, image = image, **(common | level | config))
        arguments = [common, arguments],
        arguments = [linked.path, executable.path],
        arguments.add(option, file)
        bodies = depset([bodies], transitive = [bodies_below]),
        checks = ctx.attr.with_tests[ProofInfo].checks
        codegen_interface = layouts,
        command = 'cp "$1" "$2"',
        common.add("--unproved")
        ctx.actions.symlink(output = dev, target_file = at_o3)
        default = _DEFAULT_FUEL,
        dev = _optimize(ctx, "rts", _fuel_options(ctx), bodies, exports_below)
        dev = ctx.actions.declare_file(ctx.label.name + ".rts")
        dev_objects = _above(dev, [dep.dev_objects for dep in deps]),
        doc = "A dev build's budget. A verdict gives every crate the binary's, and otherwise each crate has its own.",
        env = MALLOC_TUNING,
        executable = _build_whole(ctx, crate)
        executable = _link(ctx, "link", "unproved", _unproved_objects(ctx, crate))
        executable = _verdict(ctx, _level_options(ctx) + _runtime_options(ctx), _hints(ctx, crate), listed)
        executable = ctx.executable._rattle,
        execution_requirements = {"cpu:%d" % threads: ""},
        exports = depset([export], transitive = [exports_below]),
        fail("%s calls foreign code and isn't proved, so nothing would read its `profile`" % name)
        fail("%s calls foreign code, so it needs either foreign `axioms` or `proved = False`" % name)
        fail("`profile` needs `o3`")
        fail("`whole_program` needs `o3`")
        fail("a crate below this program calls foreign code, so the program needs `cc_deps = []`")
        fail("a program has only one of `o3` and `baseline`")
        fail("only a dev build takes `fuel`")
        fail("proofs/ and lemmas/ may have only .antt files, and no package, but there is %s" % others[0])
        fail("there is both a %s and a %s, so remove one or set `root`" % tuple(found))
        first = targets.setdefault(name, interface.owner)
        if ctx.attr.axioms and not is_io_harness(ctx):
        if first != interface.owner:
        if foreign_stack or foreign:
        if getattr(ctx.attr, name, 0):
        if name not in listed:
        inputs = [linked],
        inputs = inputs,
        interface = interface,
        mir = depset([_run_source_step(ctx, "mir", "rtm", _for_constants(ctx))], transitive = [dep.mir for dep in deps]),
        mnemonic = "Rattle" + step.title().replace("-", ""),
        mnemonic = "RattlePublish",
        name = name + "_files",
        named_interfaces = named_interfaces,
        o3_objects = _above(at_o3, [dep.o3_objects for dep in deps]),
        objects = _above(at_o3 if ships_optimized else baseline, [dep.objects for dep in deps]),
        outputs = [executable],
        outputs = [output] + other_outputs,
        progress_message = "Running the %s step of %%{label}" % step,
        proving = _among(attributes, ["large", "logic", "proof_megabytes"])
        return
        return ["--baseline"]
        return attributes
        return common + [DefaultInfo(files = code)]
        return depset([crate.whole_program_object]) if ctx.attr.whole_program else crate.o3_objects
        return kwargs["root"]
        srcs = native.glob(["BUILD.bazel", "src/**", "specs/**", "lemmas/**", "proofs/**"], allow_empty = True),
        test_list = _run_source_step(ctx, "test-list", "test-list", below),
        unoptimized_objects = _above(baseline, [dep.unoptimized_objects for dep in deps]),
        visibility = ["//visibility:public"],
        whole_program_object = _optimize(ctx, "program.rts", ["-O3", "--whole-program"], bodies, bodies_below),
        words.append("--no-fallback")
        words.append("--whole-program")
    """
    """
    """
    """
    """A C library with the functions that `crate` and the crates below it export.
    """A crate that others can depend on, made of its package's src/, specs/, lemmas/ and proofs/.
    """A crate with a `main`, linked into a Linux executable.
    """A foreign crate is named after its target, so that can't have a dot."""
    """A review may skip proofs/ and most of lemmas/, so they may hold nothing that a build would run."""
    """Adds a crate's code to an image that links its `rattle_exports`. No verdict covers the result."""
    """Compiles every crate's bodies in one step, as a verdict would."""
    """Declares NAME.tests, and returns the crate's attributes with it."""
    """Foreign code can run with no import, as a constructor does."""
    """NAME.dev rechecks a proved crate as it is edited."""
    """NAME_files is the crate's own files, for a test that builds an edited copy."""
    """Runs a crate's #[test] functions.
    """The bodies that guide a verdict."""
    """The codegen interfaces that every step of the crate takes. Most crates need none, and wait for none."""
    "_rattle": attr.label(default = "//bazel:rattle", executable = True, cfg = "target"),
    "baseline": attr.bool(doc = "Whether to use only the baseline generator, for testing the compiler."),
    "const_eval": attr.bool(doc = "Its constants run another crate's `const fn`, or need the layout of another crate's type."),
    "crate_edition": attr.string(doc = "The edition that its `.rs` files were written for. Before 2024, some temporaries end later.", values = ["", "2015", "2018", "2021", "2024"]),
    "crate_env": attr.string_dict(doc = "What `env!` and `option_env!` find."),
    "crate_features": attr.string_list(doc = "The features for `cfg` in its `.rs` files."),
    "debug_assertions": attr.bool(doc = "Whether its `.rs` files have them.", default = True),
    "deps": attr.label_list(doc = "The crates that it names.", providers = [CrateInfo]),
    "fallback": attr.bool(doc = "Whether O3 or a verdict may try again with fewer optimizations if its first try fails.", default = True),
    "foreign_stack": attr.string(doc = "How much stack foreign code can count on."),
    "fuel": attr.int(
    "keeps_tests": attr.bool(doc = "Whether it is another target's NAME.tests."),
    "large": attr.bool(doc = "Its proving steps reserve more memory. Outside the library and the compiler, its theorem also has fewer threads."),
    "o3": attr.bool(doc = "Whether to run every pass, for a release."),
    "profile": attr.label(doc = "What ran when it was last measured, which guides O3.", allow_single_file = [".txt"]),
    "proof_megabytes": attr.int(doc = "The memory that each step of proving reserves, or only the theorem of a large crate, if that needs more than most."),
    "proves_on_build": attr.bool(doc = "If False, only a theorem_test or a verdict checks its proofs.", default = True),
    "root": attr.label(doc = "The file of its root module.", allow_single_file = [".rs", ".rt"], mandatory = True),
    "srcs": attr.label_list(doc = "All its source files, and those that they include.", allow_files = True),
    "stack_size": attr.string(doc = "The stack size to use when `ulimit -s` is too large."),
    "table_space": attr.string(doc = "Room for the tables that generic code builds."),
    "threads": attr.int(doc = "Threads for each step, though proving uses at least 12. Raise it for a large crate.", default = 1),
    "whole_program": attr.bool(doc = "Whether O3 optimizes all the crates as one."),
    "with_tests": attr.label(doc = "Its NAME.tests, which is proved with it."),
    # `rattle build` links the .rts that lies beside a crate's interface, or with `--baseline` the .rto. At O3 it reads the .rtb.
    # A verdict does its own optimizing.
    # Each crate builds its own objects, so only a verdict can take these.
    # These can't be validations, which Bazel would run for an unproved dependent too.
    # With cfg = "exec", Bazel would build and prove the compiler a second time.
    )
    )
    )
    )
    ),
    _add_dev(name + ".tests", own)
    _add_dev(name, attributes)
    _add_dev(name, attributes)
    _check_axioms(ctx)
    _check_level(ctx)
    _check_level(ctx)
    _check_names(named_interfaces)
    _check_proofs_folder()
    _crate_test(name = name, crate = with_tests, harness = harness, io_harness = io_harness, tags = tags, **own)
    _export_files(name)
    _export_files(name)
    _harness(harness, Label("//bazel/harness:plain.rt"), with_tests, [], kwargs)
    _harness(io_harness, Label("//bazel/harness:with_io.rt"), with_tests, [Label("//bazel/harness:proofs/Lib.antt")], kwargs)
    _hosted_binary(name = name, crate = crate, image = image, tags = tags, **(_sizes(stack_size, table_space, foreign_stack) | kwargs))
    _imports(name = name + ".imports", crate = crate, **(common | ({} if foreign else level)))
    _imports(name = name + ".imports", crate = crate, tags = tags)
    _library(name = crate, **_with_tests(name, test_deps, unproved_tests, _with_shims(name, cc_deps, rust_deps, attributes)))
    _library(name = name + ".tests", **own)
    _library(name = name, **_with_tests(name, test_deps, unproved_tests, _with_shims(name, cc_deps, rust_deps, attributes)))
    _shims(name = name + ".shims", **attributes)
    `processor` and `axioms` too.
    `test_deps` has the crates that only its tests name, and `unproved_tests` is like `unproved`, for modules that only tests have.
    A crate with `extern` blocks gives the libraries that define their items, in `cc_deps` or `rust_deps`.
    An empty list is enough for libc, and for a `rust_path` in `std`.
    Any program's `axioms` may also have the logic's, like `Prim.Axiom.lem`, which that file lists too.
    arguments = ctx.actions.args().add(bodies).add_all(below).add_all(options)
    arguments = ctx.actions.args().add_all(images, before_each = "--image").add_all(objects)
    arguments = ctx.actions.args().add_all(options)
    arguments.add(ctx.file.root)
    arguments.add_all(_runtime_options(ctx))
    arguments.add_all(codegen_interfaces, before_each = "--codegen-interface")
    arguments.add_all(interfaces, before_each = "--interface")
    at_o3 = _optimize(ctx, optimized, ["-O3"], bodies, bodies_below, threads)
    attributes = _defaults(_root("src/lib", kwargs), deps, uses_core) | kwargs
    attributes = _defaults(_root("src/main", kwargs), deps, True) | kwargs | {"axioms": of_logic}
    attrs = _ATTRIBUTES | _RUNTIME_CONFIG | _LEVEL | _FALLBACK,
    attrs = _LINK_ATTRIBUTES | _FALLBACK | _RUNTIME_CONFIG | PROOF_ATTRIBUTES | {"image": attr.label(executable = True, cfg = "target")},
    attrs = _LINK_ATTRIBUTES | _RUNTIME_CONFIG | {"image": attr.label(executable = True, cfg = "target")},
    attrs = {
    baseline = _run_source_step(ctx, "object", plain, below, options = ["--baseline"])
    below = [dep.codegen_interface for dep in deps]
    beside = [crate.bodies, crate.dev_objects, crate.exports, crate.objects]
    bodies = _run_source_step(ctx, "bodies", "rtb", below, {"--export-output": export})
    bodies_below = depset(transitive = [dep.bodies for dep in deps])
    code = depset([crate.interface, crate.codegen_interface], transitive = beside)
    command = " ".join([file.short_path for file in files])
    common = [crate, foreign_info(ctx), OutputGroupInfo(code = code)]
    common = ctx.actions.args()
    common = {key: attributes[key] for key in ["tags", "threads", "visibility"] if key in attributes}
    common.add("--output", output)
    common.add("--threads", threads)
    common.add(step)
    common.add_all(crate_words(ctx))
    common.add_all(limit_words(ctx))
    compile_shims(shims, name + ".shims", cc_deps, rust_deps)
    config = _sizes(stack_size, table_space, foreign_stack)
    crate = _compile(ctx)
    crate = ctx.attr.crate[CrateInfo]
    crate = name + ".crate"
    crate, listed, checks = _compile(ctx), [], []
    crate, proof, image = ctx.attr.crate[CrateInfo], ctx.attr.crate[ProofInfo], ctx.executable.image
    crates = crate.named_interfaces.to_list()
    ctx.actions.run(
    ctx.actions.run_shell(
    ctx.actions.write(script, '#!/bin/sh\nexec %s "$@"\n' % command, is_executable = True)
    deps = [dep[CrateInfo] for dep in ctx.attr.deps]
    doc = "A compiled crate.",
    elif ctx.attr.o3:
    else:
    else:
    else:
    executable = _link(ctx, "link", "unproved", _unproved_objects(ctx, crate), [ctx.executable.image])
    executable = ctx.actions.declare_file(ctx.label.name)
    executable = prove_and_compile(ctx, proof, options, _hints(ctx, crate), [image] + _profile(ctx), [listed])
    executable = True,
    executable = True,
    executable = True,
    export = ctx.actions.declare_file(ctx.label.name + ".rtg")
    exports_below = depset(transitive = [dep.exports for dep in deps])
    fallback, profile = attributes.pop("fallback", True), attributes.pop("profile", None)
    fields = {
    files = [ctx.file._runner, ctx.executable.harness, ctx.executable.io_harness, ctx.attr.crate[CrateInfo].test_list]
    for name in _RUNTIME_CONFIG:
    for name in ctx.attr.crate[ForeignInfo].crates.to_list():
    for name, interface in named_interfaces.to_list():
    for option, file in other_outputs.items():
    found = native.glob([stem + ".rs", stem + ".rt"], allow_empty = True)
    harness, io_harness = _identifier(name) + "_harness", _identifier(name) + "_io_harness"
    if "root" in kwargs:
    if _profile(ctx) and not ctx.attr.o3:
    if attributes.get("proved", True) != bool(foreign):
    if attributes.get("proved", True) and "." not in name.removesuffix(".tests"):
    if cc_deps == None and rust_deps == None:
    if cc_deps == None and rust_deps == None:
    if ctx.attr.baseline:
    if ctx.attr.fuel != _DEFAULT_FUEL and (ctx.attr.o3 or ctx.attr.baseline):
    if ctx.attr.o3 and ctx.attr.baseline:
    if ctx.attr.o3:
    if ctx.attr.proved:
    if ctx.attr.whole_program and not ctx.attr.o3:
    if ctx.attr.whole_program:
    if foreign:
    if foreign_info(ctx).shims:
    if len(found) > 1:
    if not ctx.attr.proved:
    if not getattr(ctx.attr, "fallback", True):
    if others:
    if output.extension == "unproved":
    if profile and not foreign:
    if ships_optimized:
    image = _identifier(name) + "_image"
    image_library(name, crate, name + ".imports", tags = tags, **kwargs)
    implementation = _binary_impl,
    implementation = _conditional_binary_impl,
    implementation = _hosted_binary_impl,
    implementation = _test_impl,
    inputs = depset([interface for _, interface in crates] + _profile(ctx), transitive = [crate.bodies])
    interface = _run_source_step(ctx, "interface", "rti", below, {"--codegen-output": layouts})
    interfaces = [dep[CrateInfo].interface for dep in ctx.attr.deps]
    interfaces = [dep[CrateInfo].interface for dep in ctx.attr.deps] if is_io_harness(ctx) else []
    is_shared = not (is_program or ctx.attr.keeps_tests)
    It has only their names. An executable or a shared object that links it is an image for `rattle_join`.
    label = native.package_relative_label(crate)
    layouts = ctx.actions.declare_file(ctx.label.name + ".rtc")
    level = {key: attributes.pop(key) for key in _LEVEL if key in attributes} | _among(attributes, _FUEL)
    link_image(image, crate, name + ".imports")
    listed = [crate_name(ctx)] + [path.partition("::")[0] for path in ctx.attr.axioms]
    listed = ctx.actions.declare_file(ctx.label.name + ".verdict.axioms")
    modules, as `app::ffi::*`, whose foreign contracts that may assume, and NAME.verdict.axioms lists each one.
    NAME_harness is their executable, a `rattle_binary` that takes all but a test's own arguments. It gets a
    NAME_io_harness is the same, for the tests that have `io` clauses. With none, it may be an empty file.
    named_interfaces = depset([(crate_name(ctx), interface)], transitive = [dep.named_interfaces for dep in deps])
    native.filegroup(
    objects = _unproved_objects(ctx, ctx.attr.crate[CrateInfo])
    of_logic, foreign = [it for it in axioms if "." in it], [it for it in axioms if "." not in it]
    options = ["--image", image.path] + _level_options(ctx) + _runtime_options(ctx)
    others += native.subpackages(include = ["lemmas", "lemmas/**", "proofs", "proofs/**"], allow_empty = True)
    others = native.glob(["lemmas/**", "proofs/**"], exclude = ["**/*.antt"], allow_empty = True)
    output = ctx.actions.declare_file("%s.%s" % (ctx.label.name, extension))
    own = _among(attributes, _ATTRIBUTES.keys() + ["testonly", "visibility"]) | {
    own = {key: kwargs.pop(key) for key in ["args", "flaky", "size", "timeout"] if key in kwargs}
    plain, optimized, threads = ("baseline.rto", "rto", _LIBRARY_THREADS) if ships_optimized else ("rto", "crates.rts", 1)
    proof = _prove(ctx, is_program = False)
    published = _publish(ctx, executable)
    published = _publish(ctx, executable)
    rattle_binary(name, [with_tests, Label("//library/std")], root = root, srcs = sources, specs = [], proofs = proofs, **attributes)
    return [] if ctx.attr.baseline else crate.bodies.to_list()
    return [] if ctx.attr.fuel == _DEFAULT_FUEL else ["--fuel", str(ctx.attr.fuel)]
    return [crate, DefaultInfo(executable = _publish(ctx, executable))]
    return [crate, DefaultInfo(executable = published, files = depset([published, listed])), OutputGroupInfo(_validation = proof.checks)]
    return [crate, DefaultInfo(executable = published, files = depset([published] + listed)), OutputGroupInfo(_validation = checks)]
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(files))]
    return [DefaultInfo(files = depset([_run_source_step(ctx, "shims", "rs", _for_constants(ctx))]))]
    return [DefaultInfo(files = depset([_run_step(ctx, "imports", "o", ctx.actions.args().add_all(objects), objects)]))]
    return [dep[CrateInfo].codegen_interface for dep in ctx.attr.deps] if ctx.attr.const_eval else []
    return [dev_script(ctx, [dep[CrateInfo].interface for dep in ctx.attr.deps], _for_constants(ctx))]
    return _run_step(ctx, "build", "unproved", ctx.actions.args().add_all(words), inputs)
    return _run_step(ctx, "object", extension, arguments, depset([bodies], transitive = [below]), least_threads = least_threads)
    return _run_step(ctx, step, extension, arguments, ctx.files.srcs + interfaces + codegen_interfaces, other_outputs.values())
    return _run_step(ctx, step, extension, arguments, depset(images, transitive = [objects]))
    return attributes | {"keeps_tests": False, "with_tests": name + ".tests"}
    return attributes | {"shims": shims}
    return common + [proof, DefaultInfo(files = depset(transitive = [code, proof.checks]))]
    return crate.objects if ctx.attr.baseline else crate.dev_objects
    return CrateInfo(
    return depset([file], transitive = below, order = "postorder")
    return executable
    return found[0] if found else stem + ".rt"
    return getattr(ctx.files, "profile", [])
    return name.replace(".", "_")
    return output
    return prove_and_compile(ctx, _prove(ctx, is_program = True), options + if_io_tests(ctx, interfaces), bodies, interfaces + _profile(ctx), listed)
    return prove_crate(ctx, [dep[CrateInfo].interface for dep in ctx.attr.deps], _for_constants(ctx), is_shared)
    return words
    return words + [word for file in _profile(ctx) for word in ["--profile", file.path]]
    return {
    return {
    return {key: it for key, it in attributes.items() if key in keys}
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    shims = _identifier(name) + "_shims"
    ships_optimized = is_library(ctx) and not ctx.attr.keeps_tests
    sources = [root, Label("//bazel/harness:protocol.rt")]
    tags = {it: None for it in ["runs_program"] + kwargs.get("tags", [])}.keys()
    targets = {}
    test = True,
    The sizes are in bytes, and 0 means the compiler's default.
    threads = max(ctx.attr.threads, least_threads)
    verdict, so if a test or the crate is unproved, this has to say `proved = False`. It needs the crate's
    With `cc_deps` or `rust_deps`, libc starts it, and its verdict is conditional. `axioms` has the crates, functions or
    with_tests = label.same_package_label(label.name + ".tests")
    words = ["-O3"] if ctx.attr.o3 else _fuel_options(ctx)
    words = []
    words = _level_options(ctx) + _runtime_options(ctx) + ["%s=%s" % (name, interface.path) for name, interface in crates]
    }
    }
    }
    },
    },
"""
"""Rules for the crates that this compiler builds.
# Copyright 2026 Anthropic PBC
# Every unproved program waits for the library's code at O3.
# SPDX-License-Identifier: Apache-2.0
# The executable's default sizes in bytes. They are strings, since Bazel's integer attributes have 32 bits.
# This leaves the amount to the compiler.
)
)
)
)
)
_ATTRIBUTES = _STEP_ATTRIBUTES | _FUEL | FOREIGN_ATTRIBUTES | PROOF_ATTRIBUTES | {
_binary = rule(
_conditional_binary = rule(
_crate_test = rule(
_DEFAULT_FUEL = -1
_dev = rule(implementation = _dev_impl, attrs = _ATTRIBUTES, executable = True)
_FALLBACK = {
_FUEL = {
_hosted_binary = rule(
_imports = rule(implementation = _imports_impl, attrs = _LINK_ATTRIBUTES)
_LEVEL = {
_library = rule(implementation = _library_impl, attrs = _ATTRIBUTES)
_LIBRARY_THREADS = 8
_LINK_ATTRIBUTES = _STEP_ATTRIBUTES | _FUEL | _LEVEL | {"crate": attr.label(providers = [CrateInfo])}
_RUNTIME_CONFIG = {
_shims = rule(implementation = _shims_impl, attrs = _ATTRIBUTES)
_STEP_ATTRIBUTES = LIMIT_ATTRIBUTES | {
A binary gets a dev build, or with `o3 = True` the fastest code (compiler/backend). A proved one is compiled whole,
A crate is identified by its target's name alone, so two crates in one program can't share one.
An unproved binary links the standard library's code at O3, whatever the level of its own.
Building an unproved one proves nothing, and nor does building a library with `--output_groups=code`.
by its verdict. In an unproved dev build, each object also reads the generic and inline bodies of every crate below.
crate's source and its direct dependencies' interfaces, so an edit stops at the first crate whose
CrateInfo = provider(
def _above(file, below):
def _add_dev(name, attributes):
def _among(attributes, keys):
def _binary_impl(ctx):
def _build_whole(ctx, crate):
def _check_axioms(ctx):
def _check_level(ctx):
def _check_names(named_interfaces):
def _check_proofs_folder():
def _compile(ctx):
def _conditional_binary_impl(ctx):
def _defaults(root, deps, uses_core):
def _dev_impl(ctx):
def _export_files(name):
def _for_constants(ctx):
def _fuel_options(ctx):
def _harness(name, root, with_tests, proofs, attributes):
def _hints(ctx, crate):
def _hosted_binary_impl(ctx):
def _identifier(name):
def _imports_impl(ctx):
def _level_options(ctx):
def _library_impl(ctx):
def _link(ctx, step, extension, objects, images = []):
def _optimize(ctx, extension, options, bodies, below, least_threads = 1):
def _profile(ctx):
def _prove(ctx, is_program):
def _publish(ctx, linked):
def _root(stem, kwargs):
def _run_source_step(ctx, step, extension, codegen_interfaces = [], other_outputs = {}, options = []):
def _run_step(ctx, step, extension, arguments, inputs, other_outputs = [], least_threads = 1):
def _runtime_options(ctx):
def _shims_impl(ctx):
def _sizes(stack_size, table_space, foreign_stack):
def _test_impl(ctx):
def _unproved_objects(ctx, crate):
def _verdict(ctx, options, bodies, listed):
def _with_shims(name, cc_deps, rust_deps, attributes):
def _with_tests(name, test_deps, unproved_tests, attributes):
def rattle_binary(name, deps = [], cc_deps = None, rust_deps = None, axioms = [], stack_size = 0, table_space = 0, foreign_stack = 0, test_deps = [], unproved_tests = [], **kwargs):
def rattle_exports(name, crate, tags = [], **kwargs):
def rattle_join(name, crate, image, stack_size = 0, table_space = 0, foreign_stack = 0, tags = [], **kwargs):
def rattle_library(name, deps = [], cc_deps = None, rust_deps = None, uses_core = True, test_deps = [], unproved_tests = [], **kwargs):
def rattle_test(name, crate, **kwargs):
Each step is its own action, so no crate waits for another's object or proofs. Compiling reads only the
interfaces stay the same. Proving also reads those dependencies' contracts, and the standard library's.
load(":dev.bzl", "dev_script")
load(":foreign.bzl", "FOREIGN_ATTRIBUTES", "ForeignInfo", "compile_shims", "foreign_info", "image_library", "link_image")
load(":limits.bzl", "LIMIT_ATTRIBUTES", "limit_words")
load(":malloc.bzl", "MALLOC_TUNING")
load(":proofs.bzl", "PROOF_ATTRIBUTES", "ProofInfo", "crate_name", "crate_words", "if_io_tests", "is_io_harness", "is_library", "prove_and_compile", "prove_crate")
NAME.tests is the same crate as a library, with its tests. Building a proved crate proves that too, and every crate below.
TODO(crate-ids): give each crate an id apart from its name.
}
}
}
}
}
}
