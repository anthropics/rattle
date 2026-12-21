




















































            fail("a proved crate can't depend on %s, which isn't proved" % dep.label)
            fail("a sliced crate can't depend on %s, which isn't sliced" % dep.label)
            linked = _run_crate_step(ctx, "theorem", interfaces, codegen_interfaces, direct + [contracts], options, passed + [passed_on, records] + proofs, extension = "linked-theorem")
        "_rattle": attr.label(default = "//bazel:rattle", executable = True, cfg = "target"),
        "all_contracts": "A depset of its contracts and those of all the crates below it, for type checks.",
        "all_records": "A depset of what the contracts steps of it and of all the crates below it read, for trials.",
        "axioms": attr.string_list(),
        "base": attr.label(doc = "The checked_logic of a logic that this one adds to.", providers = [LogicInfo]),
        "checks": "A depset of its theorem, its tests' and those of all the crates below it, which a proved build needs.",
        "contracts": "The File that its direct dependents' proofs read.",
        "is_sliced": "Whether a verdict takes only what it reaches of the crate.",
        "layouts": "A depset of what else its dependents' type checks read, which shows private fields.",
        "library": "The standard library's crates at or below it, by name, each with its contracts and passed_on.",
        "logic": attr.label(providers = [LogicInfo]),
        "passed_on": "The File beside its contracts, of what its interface reaches in the crates below it.",
        "theorem": "The File of its theorem, or for a sliced crate one that says that its types check.",
        "theorems": "A depset of what a verdict reads of it and of all the crates below it, in link order.",
        # A harness reads the contracts, so its verdict needs a theorem that has their records.
        # A verdict type checks its own slice, so it needn't wait for the whole crate's check.
        **_prover_action(ctx, "logic", logic, output, threads = 1 if ctx.attr.base else 8, arguments = [], inputs = bases)
        all_contracts = depset([contracts], transitive = [dep.all_contracts for dep in deps]),
        all_records = depset([records], transitive = [dep.all_records for dep in deps]),
        alone = options + if_io_tests(ctx, interfaces) + _antt_files(ctx, "--spec", "specs", specs)
        arguments = [common] + arguments,
        arguments = ctx.actions.args().add_all(below, before_each = "--contracts").add(untyped)
        arguments.add_all(["--sliced"] if ctx.attr.sliced else [])
        axioms = axioms,
        base = checked,
        checked = native.package_relative_label(base)
        checks = depset([theorem] if ctx.attr.proves_on_build else [], transitive = [it.checks for it in deps + tests]),
        command = "\n".join(["set -e"] + lines + ['exec %s "$@"' % ctx.executable._rattle.path]),
        common.add("--logic", "%s=%s" % (name, root.dirname))
        common.add("--threads", _LARGE_THEOREM_THREADS)
        common.add("--threads", max(threads, _PROOF_THREADS))
        contracts = contracts,
        DefaultInfo(files = depset([output])),
        env = MALLOC_TUNING,
        execution_requirements = reserved,
        fail("%s isn't checked; declare it with rattle_logic" % target.label)
        fail("a crate below this one is also named `%s`" % crate_name(ctx))
        file
        for file in ctx.files.proofs
        if _in_package(file) == "proofs/Impls.antt" or _in_package(file).startswith("proofs/Impls/")
        if ctx.attr.keeps_tests:
        if ctx.attr.sliced and not dep[ProofInfo].is_sliced:
        if ProofInfo not in dep:
        inputs = depset(inputs + [logic.hashes], transitive = [logic.sources]),
        is_sliced = ctx.attr.sliced,
        layouts = depset([layouts], transitive = [layouts_below]),
        library = library,
        library[crate_name(ctx)] = struct(contracts = contracts, passed_on = passed_on)
        linked = theorem
        linked = untyped if ctx.attr.sliced else theorem
        logic = name + ".sources",
        LogicInfo(bases = logic.bases, checked = output, hashes = logic.hashes, roots = logic.roots, sources = logic.sources),
        megabytes = _LARGE_COMPILERS_CONTRACTS_MEGABYTES
        megabytes = max(megabytes, _COMPILERS_MEGABYTES[step])
        megabytes = max(megabytes, given)
        mnemonic = "Rattle" + step.title().replace("-", ""),
        name = name,
        options += ["--sliced"] if ctx.attr.sliced else []
        options += ["--unproved-module", module]
        outputs = [output] + other_outputs,
        passed_on = passed_on,
        progress_message = "Checking the %s of %%{label}" % step,
        return "../" + _in_package(file)
        return "Lemmas/" + _in_package(file).removeprefix("lemmas/")
        sources = checked.same_package_label(checked.name + ".sources")
        tags = tags,
        theorem = _run_crate_step(ctx, "theorem", interfaces, codegen_interfaces, direct, alone, passed + specs + proofs)
        theorem = _run_step(ctx, "typing", [arguments], [untyped] + below + layouts_below.to_list())
        theorem = theorem,
        theorems = depset([linked], transitive = [dep.theorems for dep in deps], order = "postorder"),
        tools = [ctx.executable._rattle],
        untyped = _run_crate_step(ctx, "theorem", interfaces, codegen_interfaces, direct + [contracts], options, passed + [passed_on, records] + proofs)
        visibility = visibility,
        words += ["--edition", "%s/%s" % (name, ctx.attr.crate_edition)]
        words += ["--env", "%s/%s=%s" % (name, variable, value)]
        words += ["--feature", "%s/%s" % (name, feature)]
        words += ["--no-debug-assertions", name]
      axioms: the whole name of each axiom that they declare or use. A crate still has to list those that it uses.
      base: another rattle_logic, which these add to.
      libraries: each antt_library with its name, after those that it imports.
      name: the target's name.
      visibility: Bazel's visibility.
    """
    """
    """A crate with `needs_type_depth` is proved at that depth, so changing the build's doesn't prove it again."""
    """A crate's helper targets add a dot and a suffix to its name."""
    """A file's path from its package, which may be a workspace's top, or in another repository."""
    """A file's path from specs/ or from proofs/. lemmas/ stands for specs/Lemmas/."""
    """A verdict always has our Linux, so it takes the program's logic only if that adds to ours."""
    """All that an action needs to run a step, but for the compiler itself."""
    """Checks `main`'s contract of the whole program, and compiles the proved MIR. `bodies` only guide the optimizer. Returns the executable's File."""
    """Only a crate in its own folder of //library is the standard library's."""
    """Our logic with more antt libraries, for a crate's `logic`. They are checked once, and may have no hole.
    """Proves the rule's crate, given its dependencies' interfaces, and returns its ProofInfo."""
    """The contracts that a crate's steps read, each with the File beside it.
    """The options that end a harness's step at once, if its dependencies have no test for it."""
    """The options that name a crate and its conditions."""
    """The options that say which of the rule's functions to prove."""
    """The rule's specs, and the proofs that give its impls' members."""
    """Whether it only runs its dependencies' tests that have `io` clauses. With none, its theorem and executable are empty files."""
    "_linux_logic": attr.label(default = "//bazel:checked_linux_logic"),
    "axioms": attr.string_list(doc = "The axioms that its specs and proofs may use: `Prim.Axiom.lem`, `Prim.Axiom.ac` or those of its logic's libraries. It needs all that its dependencies list."),
    "logic": attr.label(doc = "A rattle_logic, if its specs or proofs import other antt libraries. It needs all that its dependencies add.", default = "//bazel:checked_logic", providers = [LogicInfo]),
    "needs_type_depth": attr.int(doc = "Its theorem holds for every `max_type_depth` from this one up. It is proved at this depth, so its constants and futures have to fit. By default that is the build's.", default = -1),
    "processor": attr.string(values = ["", "x86-64-v3", "x86-64-v4+vbmi2+vnni+vpopcntdq"], doc = "With `x86-64-v4+vbmi2+vnni+vpopcntdq`, its `asm fn`s for that processor run their code. A program and the crates below it that have such functions have to agree, and a verdict with such code holds only there. An unproved build ignores this."),
    "proofs": attr.label_list(doc = "The files of its proofs/.", allow_files = [".antt"]),
    "proved": attr.bool(doc = "Whether building it checks its proofs.", default = True),
    "sliced": attr.bool(doc = "Whether each verdict takes only the items that the program's unsliced crates reach, and links and type checks those again. That is faster for a large library of which programs use little."),
    "specs": attr.label_list(doc = "The files of its specs/ and lemmas/.", allow_files = [".antt"]),
    "unproved": attr.string_list(doc = "Modules, like `io-error`, that its theorem leaves out, but for what the others use. A program that needs the rest gets no verdict."),
    # A harness has the attributes of its crate's test, but only a few functions.
    # antt trusts the cache beside a step's output. Declaring it has Bazel empty it first.
    # checks its contracts, and its verdict checks its types. A crate with its tests does the same.
    # It changes with its dependencies' contracts, so only the crate's own theorem reads it, for the verdict.
    # Otherwise any edit to a source would change the step's output, and so rerun its dependents.
    # The contracts and typing steps are for other crates to share, so a program skips both. Its theorem
    # The output is antt's cache, so with a copy of the base's it checks only the other libraries.
    )
    )
    )
    )
    ]
    ]
    action = _prover_action(ctx, step, logic, output, ctx.attr.threads, arguments, [logic.checked] + inputs, other_outputs + [cache])
    actions_for(ctx).run(executable = ctx.executable._rattle, **action)
    actions_for(ctx).run_shell(
    Args:
    arguments = ["--checked-logic", logic.checked.path] + limits_for(ctx, step) + arguments
    arguments = ctx.actions.args()
    arguments.add("--untracked")
    arguments.add(ctx.file.root)
    arguments.add_all(codegen_interfaces, before_each = "--codegen-interface")
    arguments.add_all(contracts, before_each = "--contracts")
    arguments.add_all(interfaces, before_each = "--interface")
    arguments.add_all(options)
    attrs = CHECKED_ATTRIBUTES | {
    bases = [_checked(ctx.attr.base).checked] if ctx.attr.base else []
    below = depset(transitive = [dep.all_contracts for dep in deps]).to_list()
    cache = ctx.actions.declare_directory(output.basename + ".cache")
    checked_logic(
    common = ctx.actions.args()
    common.add("--logic-hashes", logic.hashes)
    common.add("--output", output.path)
    common.add(step)
    common.add_all(axiom_words(ctx))
    common.add_all(crate_words(ctx, _library_below(ctx).keys() if step == "contracts" else []))
    contracts = _run_crate_step(ctx, "contracts", interfaces, codegen_interfaces, direct, _antt_files(ctx, "--antt", "specs", specs), passed + specs, [layouts, passed_on, records])
    deps = [dep[ProofInfo] for dep in ctx.attr.deps]
    direct, passed = contracts_below(ctx).keys(), contracts_below(ctx).values()
    doc = "A proved crate.",
    doc = "Checks the logic once per build of the compiler, for every crate's proofs to reuse.",
    elif is_compilers:
    else:
    else:
    fields = {
    for dep in ctx.attr.deps:
    for feature in getattr(ctx.attr, "crate_features", []):
    for module in ctx.attr.unproved:
    for name, root in logic.roots.items():
    for variable, value in getattr(ctx.attr, "crate_env", {}).items():
    given = getattr(ctx.attr, "proof_megabytes", 0)
    hints = [word for file in bodies for word in ["--bodies", file.path]]
    if _in_package(file).startswith("lemmas/"):
    if base:
    if crate_name(ctx) in library:
    if folder == "specs" and file not in ctx.files.specs:
    if getattr(ctx.attr, "crate_edition", ""):
    if is_compilers and is_large and step == "contracts":
    if is_library(ctx):
    if not getattr(ctx.attr, "debug_assertions", True):
    if not is_shared:
    if not target[LogicInfo].checked:
    if step == "theorem" and is_large and not is_library(ctx) and not is_compilers:
    if step == "theorem" or not is_large:
    implementation = _checked_logic_impl,
    is_compilers = step in _COMPILERS_MEGABYTES and ctx.attr.logic and ctx.attr.logic.label.package == "compiler"
    is_large = step in _LARGE_MEGABYTES and ctx.attr.large and not is_io_harness(ctx)
    layouts = ctx.actions.declare_file(ctx.label.name + ".contracts.layouts")
    layouts_below = depset(transitive = [dep.layouts for dep in deps])
    library = _library_below(ctx)
    library = Label("//library")
    library = library_below + ([name] if is_library(ctx) else [])
    lines = ["cp -RL {0}/. {1}\nchmod -R u+w {1}".format(base.path, output.path) for base in bases]
    logic = logic_for(ctx, step)
    logic, output = ctx.attr.logic[LogicInfo], ctx.actions.declare_directory(ctx.label.name)
    megabytes = large[step] if is_large else usual.get(step, _OTHER_MEGABYTES)
    megabytes = megabytes * percent // 100
    name = crate_name(ctx)
    options = _processor(ctx)
    options = selection(ctx) + _antt_files(ctx, "--antt", "proofs", proofs)
    output = ctx.actions.declare_file("%s.%s" % (ctx.label.name, extension or step))
    own, linux = _checked(ctx.attr.logic), _checked(ctx.attr._linux_logic)
    package = file.owner.package + "/" if file.owner.package else ""
    passed_on = ctx.actions.declare_file(ctx.label.name + ".contracts.below")
    percent = _RESERVED_LIBRARY_PERCENT if is_library(ctx) and step in _LARGE_MEGABYTES else _RESERVED_PERCENT
    read = _library_below(ctx).values() + [dep[ProofInfo] for dep in ctx.attr.deps]
    records = ctx.actions.declare_file(ctx.label.name + ".contracts.records")
    repository = "../%s/" % file.owner.repo_name if file.owner.repo_name else ""
    reserved = {"cpu:%d" % min(threads, _MOST_PROCESSORS.get(step, threads)): "", "resources:memory:%d" % megabytes: ""}
    return [
    return ["--processor", ctx.attr.processor] if ctx.attr.processor else []
    return [word for file in files for word in [option, "%s=%s" % (antt_name(ctx, folder, file), file.path)]]
    return [word for file in interfaces for word in ["--if-io-tests", file.path]] if is_io_harness(ctx) else []
    return [word for name in ctx.attr.axioms for word in ["--axiom", name]]
    return _in_package(file).removeprefix(folder + "/")
    return _run_step(ctx, "verdict", options + _processor(ctx) + hints + [file.path for file in theorems], bodies + theorems + other_inputs, other_outputs)
    return _run_step(ctx, step, [arguments], ctx.files.srcs + interfaces + codegen_interfaces + contracts + other_inputs, other_outputs, extension)
    return ctx.file.root.owner == Label("//bazel/harness:with_io.rt")
    return ctx.files.specs + [
    return ctx.label.name.partition(".")[0]
    return ctx.label.repo_name == library.repo_name and ctx.label.package == "%s/%s" % (library.package, crate_name(ctx))
    return dict(
    return file.short_path.removeprefix(repository + package)
    return limit_words(ctx, ctx.attr.needs_type_depth if step in ("contracts", "theorem") else -1)
    return linux if step == "verdict" and linux.hashes not in own.bases else own
    return options
    return output
    return ProofInfo(
    return target[LogicInfo]
    return words + (["--tests"] if getattr(ctx.attr, "keeps_tests", False) else [])
    return {it.contracts: it.passed_on for it in read}
    return {name: it for dep in ctx.attr.deps for name, it in dep[ProofInfo].library.items()}
    sources, checked = Label("//bazel:linux_logic"), Label("//bazel:checked_linux_logic")
    specs, proofs = read_by_contracts(ctx), ctx.files.proofs
    tests = [ctx.attr.with_tests[ProofInfo]] if ctx.attr.with_tests else []
    theorems = proof.theorems.to_list()
    They are its direct dependencies' and the standard library's, which no crate passes on.
    unchecked_logic(name = name + ".sources", base = sources, libraries = libraries, visibility = visibility)
    usual, large = (_LIBRARY_MEGABYTES, _LARGE_LIBRARY_MEGABYTES) if is_library(ctx) else (_MEGABYTES, _LARGE_MEGABYTES)
    words = ["--crate-name", name] + (["--library-crates", ",".join(library)] if library else [])
    },
    },
"""
"""The actions that prove a crate, which run beside those that compile it.
# A large crate's theorem needs more memory with each thread, and most of all when its proofs fail. The library's
# A step has at least this many threads. Bazel reserves only the crate's `threads`, since a small crate
# Bazel hands out two thirds of a machine's memory. A step reserves a larger share of its figure, so steps that keep
# Copyright 2026 Anthropic PBC
# fit, and the compiler's are proved on a machine with 32 GB.
# four fifths of the peaks. The compiler's own verdict takes more, and has that attribute.
# keeps the others busy only briefly.
# large ones, as measured, and an allowance in any other large crate. A step that isn't listed takes the last figure.
# more than they take, and on a machine with 16 GB no other proof runs beside that theorem. It costs 2% in time.
# others wait for.
# SPDX-License-Identifier: Apache-2.0
# The compiler's crates read the contracts of many others. These are reservations, like `proof_megabytes`, and about
# The library is to be proved in 8 GB, which one large theorem fills. So its contracts, theorems and typing reserve
# The memory that a step takes if its proofs pass: in a crate of 3,000 lines, in the library's small crates and in its
# These steps keep few of them busy. Two theorems fill each other's gaps, and leave room for the contracts that
# to theirs take at most 13,700 MB together on a machine with 16 GB.
)
)
_COMPILERS_MEGABYTES = {"contracts": 2400, "theorem": 3600, "typing": 2000, "verdict": 8000}
_LARGE_COMPILERS_CONTRACTS_MEGABYTES = 6700
_LARGE_LIBRARY_MEGABYTES = {"contracts": 3100, "theorem": 7900, "typing": 2500}
_LARGE_MEGABYTES = {"contracts": 7500, "theorem": 12500, "typing": 3500}
_LARGE_THEOREM_THREADS = 4
_LIBRARY_MEGABYTES = _MEGABYTES | {"contracts": 1200, "theorem": 2000, "typing": 800}
_MEGABYTES = {"contracts": 1900, "theorem": 4400, "typing": 1100, "verdict": 5000}
_MOST_PROCESSORS = {"contracts": 2, "theorem": 5, "typing": 2}
_OTHER_MEGABYTES = 3600
_PROOF_THREADS = 12
_RESERVED_LIBRARY_PERCENT = 135
_RESERVED_PERCENT = 80
changes which thread locals a function needs.
checked_logic = rule(
def _antt_files(ctx, option, folder, files):
def _checked(target):
def _checked_logic_impl(ctx):
def _in_package(file):
def _library_below(ctx):
def _processor(ctx):
def _prover_action(ctx, step, logic, output, threads, arguments, inputs, other_outputs = []):
def _run_crate_step(ctx, step, interfaces, codegen_interfaces, contracts, options, other_inputs, other_outputs = [], extension = None):
def _run_step(ctx, step, arguments, inputs, other_outputs = [], extension = None):
def antt_name(ctx, folder, file):
def axiom_words(ctx):
def contracts_below(ctx):
def crate_name(ctx):
def crate_words(ctx, library_below = []):
def if_io_tests(ctx, interfaces):
def is_io_harness(ctx):
def is_library(ctx):
def limits_for(ctx, step):
def logic_for(ctx, step):
def prove_and_compile(ctx, proof, options, bodies, other_inputs = [], other_outputs = []):
def prove_crate(ctx, interfaces, codegen_interfaces, is_shared):
def rattle_logic(name, libraries, base = None, axioms = [], visibility = None, tags = []):
def read_by_contracts(ctx):
def selection(ctx):
load(":checked.bzl", "CHECKED_ATTRIBUTES", "actions_for")
load(":limits.bzl", "limit_words")
load(":logic.bzl", "LogicInfo", unchecked_logic = "logic")
load(":malloc.bzl", "MALLOC_TUNING")
Only contracts pass from crate to crate. They don't depend on any body or proof, so editing one of
private static that a public constant or static gets its value from. The other is an edit that
PROOF_ATTRIBUTES = CHECKED_ATTRIBUTES | {
ProofInfo = provider(
those rechecks that crate and the program's verdict, and no other crate. One exception is a body or a
}
