


        fail("--define=%s=%s is unknown. The values are: %s" % (ctx.label.name, value, ", ".join(ctx.attr.values)))
    attrs = {"values": attr.string_list(mandatory = True, allow_empty = False)},
    doc = "Reads `--define=NAME=VALUE`, for a `config_setting`'s `flag_values`. The first value is the default.",
    if value not in ctx.attr.values:
    implementation = _choice_impl,
    return config_common.FeatureFlagInfo(value = value)
    value = ctx.var.get(ctx.label.name, ctx.attr.values[0])
"""A `--define` that takes only the listed values, so that a misspelled one doesn't build the default."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
choice = rule(
def _choice_impl(ctx):
