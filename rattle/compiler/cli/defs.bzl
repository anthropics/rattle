# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Hashes the compiler's source, for the header of each file that it writes."""

_SourcesInfo = provider("The source of a crate and of those below it.", fields = ["files"])

def _below(deps):
    return [dep[_SourcesInfo].files for dep in deps]

def _collect_impl(_target, ctx):
    # The bootstrap hashes only these, and a crate's folder can also hold licenses.
    files = [file for file in getattr(ctx.rule.files, "srcs", []) if file.extension == "rt"]
    return [_SourcesInfo(files = depset(files, transitive = _below(getattr(ctx.rule.attr, "deps", []))))]

_collect = aspect(implementation = _collect_impl, attr_aspects = ["deps"])

def _sources_impl(ctx):
    return [DefaultInfo(files = depset(ctx.files.srcs, transitive = _below(ctx.attr.deps)))]

