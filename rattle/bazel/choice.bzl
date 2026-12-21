# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""A `--define` that takes only the listed values, so that a misspelled one doesn't build the default."""

def _choice_impl(ctx):
    value = ctx.var.get(ctx.label.name, ctx.attr.values[0])
    if value not in ctx.attr.values:
