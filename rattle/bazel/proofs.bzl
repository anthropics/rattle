# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The actions that prove a crate, which run beside those that compile it.

Only contracts pass from crate to crate. They don't depend on any body or proof, so editing one of
those rechecks that crate and the program's verdict, and no other crate. One exception is a body or a
private static that a public constant or static gets its value from. The other is an edit that
changes which thread locals a function needs.
"""

load(":checked.bzl", "CHECKED_ATTRIBUTES", "actions_for")
load(":limits.bzl", "limit_words")
load(":logic.bzl", "LogicInfo", unchecked_logic = "logic")
load(":malloc.bzl", "MALLOC_TUNING")

ProofInfo = provider(
    doc = "A proved crate.",
    fields = {
        "all_contracts": "A depset of its contracts and those of all the crates below it, for type checks.",
        "all_records": "A depset of what the contracts steps of it and of all the crates below it read, for trials.",
        "checks": "A depset of its theorem, its tests' and those of all the crates below it, which a proved build needs.",
        "contracts": "The File that its direct dependents' proofs read.",
        "is_sliced": "Whether a verdict takes only what it reaches of the crate.",
        "layouts": "A depset of what else its dependents' type checks read, which shows private fields.",
        "library": "The standard library's crates at or below it, by name, each with its contracts and passed_on.",
        "passed_on": "The File beside its contracts, of what its interface reaches in the crates below it.",
        "theorem": "The File of its theorem, or for a sliced crate one that says that its types check.",
        "theorems": "A depset of what a verdict reads of it and of all the crates below it, in link order.",
    },
)

# A step has at least this many threads. Bazel reserves only the crate's `threads`, since a small crate
# keeps the others busy only briefly.
_PROOF_THREADS = 12

# These steps keep few of them busy. Two theorems fill each other's gaps, and leave room for the contracts that
# others wait for.
_MOST_PROCESSORS = {"contracts": 2, "theorem": 5, "typing": 2}

# A large crate's theorem needs more memory with each thread, and most of all when its proofs fail. The library's
# fit, and the compiler's are proved on a machine with 32 GB.
_LARGE_THEOREM_THREADS = 4

# The memory that a step takes if its proofs pass: in a crate of 3,000 lines, in the library's small crates and in its
# large ones, as measured, and an allowance in any other large crate. A step that isn't listed takes the last figure.
_MEGABYTES = {"contracts": 1900, "theorem": 4400, "typing": 1100, "verdict": 5000}
_LIBRARY_MEGABYTES = _MEGABYTES | {"contracts": 1200, "theorem": 2000, "typing": 800}
_LARGE_LIBRARY_MEGABYTES = {"contracts": 3100, "theorem": 7900, "typing": 2500}
_LARGE_MEGABYTES = {"contracts": 7500, "theorem": 12500, "typing": 3500}
_OTHER_MEGABYTES = 3600

# Bazel hands out two thirds of a machine's memory. A step reserves a larger share of its figure, so steps that keep
# to theirs take at most 13,700 MB together on a machine with 16 GB.
_RESERVED_PERCENT = 80

# The library is to be proved in 8 GB, which one large theorem fills. So its contracts, theorems and typing reserve
# more than they take, and on a machine with 16 GB no other proof runs beside that theorem. It costs 2% in time.
_RESERVED_LIBRARY_PERCENT = 135

# The compiler's crates read the contracts of many others. These are reservations, like `proof_megabytes`, and about
# four fifths of the peaks. The compiler's own verdict takes more, and has that attribute.
_COMPILERS_MEGABYTES = {"contracts": 2400, "theorem": 3600, "typing": 2000, "verdict": 8000}
_LARGE_COMPILERS_CONTRACTS_MEGABYTES = 6700

def crate_name(ctx):
    """A crate's helper targets add a dot and a suffix to its name."""
    return ctx.label.name.partition(".")[0]

def is_library(ctx):
    """Only a crate in its own folder of //library is the standard library's."""
    library = Label("//library")
    return ctx.label.repo_name == library.repo_name and ctx.label.package == "%s/%s" % (library.package, crate_name(ctx))

def _library_below(ctx):
    return {name: it for dep in ctx.attr.deps for name, it in dep[ProofInfo].library.items()}

def contracts_below(ctx):
    """The contracts that a crate's steps read, each with the File beside it.

    They are its direct dependencies' and the standard library's, which no crate passes on.
    """
    read = _library_below(ctx).values() + [dep[ProofInfo] for dep in ctx.attr.deps]
    return {it.contracts: it.passed_on for it in read}

def crate_words(ctx, library_below = []):
    """The options that name a crate and its conditions."""
    name = crate_name(ctx)
    library = library_below + ([name] if is_library(ctx) else [])
    words = ["--crate-name", name] + (["--library-crates", ",".join(library)] if library else [])
    for feature in getattr(ctx.attr, "crate_features", []):
        words += ["--feature", "%s/%s" % (name, feature)]
    if not getattr(ctx.attr, "debug_assertions", True):
        words += ["--no-debug-assertions", name]
    if getattr(ctx.attr, "crate_edition", ""):
        words += ["--edition", "%s/%s" % (name, ctx.attr.crate_edition)]
    for variable, value in getattr(ctx.attr, "crate_env", {}).items():
        words += ["--env", "%s/%s=%s" % (name, variable, value)]
    return words + (["--tests"] if getattr(ctx.attr, "keeps_tests", False) else [])

def axiom_words(ctx):
    return [word for name in ctx.attr.axioms for word in ["--axiom", name]]

def _prover_action(ctx, step, logic, output, threads, arguments, inputs, other_outputs = []):
    """All that an action needs to run a step, but for the compiler itself."""
    common = ctx.actions.args()
    common.add(step)
    common.add_all(crate_words(ctx, _library_below(ctx).keys() if step == "contracts" else []))
    common.add("--output", output.path)

    # A harness has the attributes of its crate's test, but only a few functions.
    is_large = step in _LARGE_MEGABYTES and ctx.attr.large and not is_io_harness(ctx)
    usual, large = (_LIBRARY_MEGABYTES, _LARGE_LIBRARY_MEGABYTES) if is_library(ctx) else (_MEGABYTES, _LARGE_MEGABYTES)
    megabytes = large[step] if is_large else usual.get(step, _OTHER_MEGABYTES)
    percent = _RESERVED_LIBRARY_PERCENT if is_library(ctx) and step in _LARGE_MEGABYTES else _RESERVED_PERCENT
    megabytes = megabytes * percent // 100
    is_compilers = step in _COMPILERS_MEGABYTES and ctx.attr.logic and ctx.attr.logic.label.package == "compiler"
    if is_compilers and is_large and step == "contracts":
        megabytes = _LARGE_COMPILERS_CONTRACTS_MEGABYTES
    elif is_compilers:
        megabytes = max(megabytes, _COMPILERS_MEGABYTES[step])
    given = getattr(ctx.attr, "proof_megabytes", 0)
    if step == "theorem" or not is_large:
        megabytes = max(megabytes, given)
    reserved = {"cpu:%d" % min(threads, _MOST_PROCESSORS.get(step, threads)): "", "resources:memory:%d" % megabytes: ""}
    if step == "theorem" and is_large and not is_library(ctx) and not is_compilers:
        common.add("--threads", _LARGE_THEOREM_THREADS)
    else:
        common.add("--threads", max(threads, _PROOF_THREADS))

    common.add_all(axiom_words(ctx))
    common.add("--logic-hashes", logic.hashes)
    for name, root in logic.roots.items():
        common.add("--logic", "%s=%s" % (name, root.dirname))

    return dict(
        arguments = [common] + arguments,
        inputs = depset(inputs + [logic.hashes], transitive = [logic.sources]),
        outputs = [output] + other_outputs,
        env = MALLOC_TUNING,
        execution_requirements = reserved,
        mnemonic = "Rattle" + step.title().replace("-", ""),
        progress_message = "Checking the %s of %%{label}" % step,
    )

def limits_for(ctx, step):
    """A crate with `needs_type_depth` is proved at that depth, so changing the build's doesn't prove it again."""
    return limit_words(ctx, ctx.attr.needs_type_depth if step in ("contracts", "theorem") else -1)

def _checked(target):
    if not target[LogicInfo].checked:
        fail("%s isn't checked; declare it with rattle_logic" % target.label)
    return target[LogicInfo]

def logic_for(ctx, step):
    """A verdict always has our Linux, so it takes the program's logic only if that adds to ours."""
    own, linux = _checked(ctx.attr.logic), _checked(ctx.attr._linux_logic)
    return linux if step == "verdict" and linux.hashes not in own.bases else own

def _run_step(ctx, step, arguments, inputs, other_outputs = [], extension = None):
    output = ctx.actions.declare_file("%s.%s" % (ctx.label.name, extension or step))
    logic = logic_for(ctx, step)
    arguments = ["--checked-logic", logic.checked.path] + limits_for(ctx, step) + arguments

    # antt trusts the cache beside a step's output. Declaring it has Bazel empty it first.
    cache = ctx.actions.declare_directory(output.basename + ".cache")
    action = _prover_action(ctx, step, logic, output, ctx.attr.threads, arguments, [logic.checked] + inputs, other_outputs + [cache])
    actions_for(ctx).run(executable = ctx.executable._rattle, **action)
    return output

def _in_package(file):
    """A file's path from its package, which may be a workspace's top, or in another repository."""
    repository = "../%s/" % file.owner.repo_name if file.owner.repo_name else ""
    package = file.owner.package + "/" if file.owner.package else ""
    return file.short_path.removeprefix(repository + package)

def read_by_contracts(ctx):
    """The rule's specs, and the proofs that give its impls' members."""
