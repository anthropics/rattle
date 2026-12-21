# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""What a build picks for all of its crates, as in `--//bazel:max_type_depth=256`."""

_LimitInfo = provider(doc = "A limit's words for the command line.", fields = ["words"])

def _limit_impl(ctx):
    value = ctx.build_setting_value
    if value and not value.isdigit():
        fail("%s has to be a number" % ctx.label)
    return _LimitInfo(words = ["--" + ctx.label.name.replace("_", "-"), value] if value else [])

limit = rule(
    doc = "An empty value means the compiler's default. It is a string, since an int flag has only 31 bits.",
    implementation = _limit_impl,
    build_setting = config.string(flag = True),
)

# Each is the compiler's option of that name.
LIMITS = [
    "max_constant_steps",
    "max_copied_static_bytes",
    "max_expanded_bytes",
    "max_foreign_types",
