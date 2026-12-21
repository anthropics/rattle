# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Takes files from the model of x86, and only those that a lock has the sums of."""

def _find(rctx):
    """Returns the folder that $X86_MODEL names, or else the one beside this workspace."""
    named = rctx.getenv("X86_MODEL")
    if named:
        return rctx.path(named)
    workspace = rctx.path(Label("//:MODULE.bazel")).realpath.dirname
    beside = workspace.dirname.get_child("x86-model")
    rctx.watch(beside)
    if beside.exists:
        return beside
    fail("%s is missing: put the model of x86 there, or set X86_MODEL to its absolute path" % beside)

def _without_license(text):
    """A release begins each file with a comment that the lock's sums leave out."""
    if text.startswith("-- Copyright "):
        lines = text.split("\n")
        for at, line in enumerate(lines):
            if line.startswith(("-- SPDX-License-Identifier: ", "-- Modified by ")):
                return "\n".join(lines[at + 1:])
            if not line.startswith("--"):
                break
    return text

def _path(line):
    sum, _, path = line.partition("  ")
    if not sum.isalnum() or path.startswith("/") or ".." in path:
        fail("This line of a lock isn't a sum and a path inside the model: " + line)
    return path

def _others(model, paths):
    """Returns what else is in the libraries that have these files."""
