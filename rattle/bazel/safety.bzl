








        cmd = "cp -RL %s/src $(RULEDIR)/safe && patch -s -p1 -d $(RULEDIR)/safe < $(location %s)" % (native.package_name(), patches[0]),
        name = name + "_source",
        outs = copies,
        return {}
        srcs = srcs + patches,
        tags = ["manual"],
    """If the proof needs ghost code, this copies the source with that added, and returns the attributes for it."""
    )
    _with_proof(rattle_binary, name, **kwargs)
    _with_proof(rattle_library, name, **kwargs)
    copies = ["safe/" + file for file in srcs]
    if not patches:
    kwargs |= _with_ghosts(name + ".safe")
    label = Label(dep)
    native.genrule(
    patches = native.glob(["ghost.patch"], allow_empty = True)
    return label.same_package_label(label.name + ".safe") if dep.startswith("//compiler/") else dep
    return {"root": "safe/src/lib.rt", "srcs": copies}
    rule(name = name + ".safe", tags = ["manual"], threads = _THREADS, deps = [_safe(dep) for dep in deps], **kwargs)
    rule(name = name, proved = False, deps = deps, **kwargs)
    srcs = native.glob(["src/**"])
"""Rules for the crates of //compiler/cli/bootstrap. Each also declares NAME.safe, which proves the crate safe."""
# Copyright 2026 Anthropic PBC
# One crate's proof can take most of 32 GiB. Asking for this many cores makes it run alone on such a machine.
# SPDX-License-Identifier: Apache-2.0
_THREADS = 12
def _safe(dep):
def _with_ghosts(name):
def _with_proof(rule, name, deps = [], **kwargs):
def provable_binary(name, **kwargs):
def provable_library(name, **kwargs):
load("//bazel:rules.bzl", "rattle_binary", "rattle_library")
