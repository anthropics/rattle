# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The model's table of system calls and all that it imports, as one antt library.

Adapted from the earlier Rattle's rule x86_src.
"""

load(":model.bzl", "copy_model")

_NAME = "RattleCallTable"

def _renamed(text):
    for theirs in ["X86", "X86User"]:
        parts = text.split(theirs + ".")
        out = [parts[0]]
        for before, after in zip(parts, parts[1:]):
            is_path = after[:1].isupper() and not (before[-1:].isalnum() or before.endswith("_"))
            out.append((_NAME if is_path else theirs) + "." + after)
        text = "".join(out)
    return text

def _call_table_impl(rctx):
