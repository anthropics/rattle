











                below.append(it[_GraphInfo].actions)
            if type(it) == "Target" and _GraphInfo in it:
        "_logic": attr.label(default = "//bazel:checked_logic", allow_single_file = True, cfg = "exec"),
        "proves": attr.label_list(providers = [ProofInfo], cfg = "exec"),
        "target": attr.label(aspects = [_graph], cfg = "exec"),
        errors.append("runs a proof")
        for it in value if type(value) == "list" else [value]:
        found = set(depset(transitive = pending).to_list()) - needed
        needed |= found
        pending = [makers[file].inputs for file in found if file in makers]
        value = getattr(ctx.rule.attr, name)
    """Checks that building `target` proves the crates in `proves`, or with none, that it runs no proof."""
    """Every file that Bazel needs to build the target."""
    # Bazel doesn't run a tool's validations.
    # Every step of proving reads the checked logic.
    _proves_test(**dict(kwargs, size = "small"))
    attrs = {
    below = []
    ctx.actions.write(script, "#!/bin/sh\n%sexit %d\n" % ("".join(lines), 1 if errors else 0), is_executable = True)
    errors = ["doesn't prove %s" % crate.label for crate in ctx.attr.proves if crate[ProofInfo].theorem not in needed]
    for _ in range(len(makers) + 1):
    for name in dir(ctx.rule.attr):
    if not ctx.attr.proves and ctx.file._logic in needed:
    implementation = _proves_test_impl,
    lines = ['echo "Building %s %s."\n' % (ctx.attr.target.label, error) for error in errors]
    makers = {file: action for action in target[_GraphInfo].actions.to_list() for file in action.outputs.to_list()}
    needed = _needed_files(ctx.attr.target)
    needed = set()
    pending = [target[DefaultInfo].files, target[DefaultInfo].default_runfiles.files, validations]
    return [_GraphInfo(actions = depset(target.actions, transitive = below))]
    return [DefaultInfo(executable = script)]
    return needed
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    test = True,
    validations = getattr(target[OutputGroupInfo], "_validation", depset())
    },
"""A test of which proofs a build would run. It reads the action graph, and builds nothing."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
_graph = aspect(implementation = _graph_impl, attr_aspects = ["*"])
_GraphInfo = provider(fields = {"actions": "A depset of a target's actions, and those of all the targets below it."})
_proves_test = rule(
def _graph_impl(target, ctx):
def _needed_files(target):
def _proves_test_impl(ctx):
def proves_test(**kwargs):
load("//bazel:proofs.bzl", "ProofInfo")
