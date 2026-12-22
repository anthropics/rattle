






        fail("%s has to be a number" % ctx.label)
        return [word for it in ctx.attr._limits for word in it[_LimitInfo].words]
    """A `max_type_depth` that isn't negative takes the place of the build's."""
    "_limits": attr.label_list(default = ["//bazel:" + name for name in LIMITS]),
    "max_constant_steps",
    "max_copied_static_bytes",
    "max_expanded_bytes",
    "max_foreign_types",
    "max_guarded_alternatives",
    "max_implied_bounds",
    "max_interpreted_block_bytes",
    "max_interpreted_call_depth",
    "max_interpreted_elements",
    "max_interpreted_steps",
    "max_macro_depth",
    "max_macro_steps",
    "max_nested_screenings",
    "max_nested_solvers",
    "max_type_depth",
    "search_depth",
    build_setting = config.string(flag = True),
    doc = "An empty value means the compiler's default. It is a string, since an int flag has only 31 bits.",
    if max_type_depth < 0:
    if value and not value.isdigit():
    implementation = _limit_impl,
    others = [it for it in ctx.attr._limits if it.label.name != "max_type_depth"]
    return [word for it in others for word in it[_LimitInfo].words] + ["--max-type-depth", str(max_type_depth)]
    return _LimitInfo(words = ["--" + ctx.label.name.replace("_", "-"), value] if value else [])
    value = ctx.build_setting_value
"""What a build picks for all of its crates, as in `--//bazel:max_type_depth=256`."""
# Copyright 2026 Anthropic PBC
# Each is the compiler's option of that name.
# SPDX-License-Identifier: Apache-2.0
)
]
_LimitInfo = provider(doc = "A limit's words for the command line.", fields = ["words"])
def _limit_impl(ctx):
def limit_words(ctx, max_type_depth = -1):
limit = rule(
LIMIT_ATTRIBUTES = {
LIMITS = [
}
