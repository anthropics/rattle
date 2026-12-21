









                break
                return "\n".join(lines[at + 1:])
            fail(differs + path + " is missing")
            if line.startswith(("-- SPDX-License-Identifier: ", "-- Modified by ")):
            if not line.startswith("--"):
            known[model.get_child(*parts[:end])] = None
        fail("This line of a lock isn't a sum and a path inside the model: " + line)
        fail(differs + "%s isn't in the lock" % others[0])
        fail(differs + compared.stdout + compared.stderr)
        file = model.get_child(path)
        for at, line in enumerate(lines):
        for end in range(3, len(parts) + 1):
        if not file.exists:
        lines = text.split("\n")
        parts = path.split("/")
        rctx.file("locked/" + path, _without_license(rctx.read(file)), executable = False)
        return beside
        return rctx.path(named)
      is_whole: whether to fail if their libraries have any other file.
      lock: the label of a list that sha256sum wrote.
      rctx: the repository's context.
      Their paths, which are like x86/antt/X86/Base/Bits.antt.
    """
    """A release begins each file with a comment that the lock's sums leave out."""
    """Copies a lock's files to locked/, and fails if one is missing or differs.
    """Returns the folder that $X86_MODEL names, or else the one beside this workspace."""
    """Returns what else is in the libraries that have these files."""
    Args:
    beside = workspace.dirname.get_child("x86-model")
    compared = rctx.execute(["sha256sum", "--check", "--quiet", "--strict", lock], working_directory = "locked")
    differs = "The model of x86 in %s differs from %s:\n" % (model, rctx.path(lock))
    fail("%s is missing: put the model of x86 there, or set X86_MODEL to its absolute path" % beside)
    for path in paths:
    for path in paths:
    if beside.exists:
    if compared.return_code:
    if named:
    if not sum.isalnum() or path.startswith("/") or ".." in path:
    if others:
    if text.startswith("-- Copyright "):
    known = {}
    model = _find(rctx)
    named = rctx.getenv("X86_MODEL")
    others = _others(model, paths) if is_whole else []
    paths = [_path(line) for line in rctx.read(lock).splitlines()]
    rctx.watch(beside)
    return [it for folder in known if folder.is_dir for it in folder.readdir() if it not in known]
    return path
    return paths
    return text
    Returns:
    sum, _, path = line.partition("  ")
    workspace = rctx.path(Label("//:MODULE.bazel")).realpath.dirname
"""Takes files from the model of x86, and only those that a lock has the sums of."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
def _find(rctx):
def _others(model, paths):
def _path(line):
def _without_license(text):
def copy_model(rctx, lock, is_whole = False):
