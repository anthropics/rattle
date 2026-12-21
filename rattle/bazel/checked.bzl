# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Takes the logic's and the library's proof results from a release, in place of checking them.

With `--define checked=take`, each of their steps copies its outputs from build/checked, which is
trusted. With `--define checked=record`, each runs as usual and also packs them. Otherwise this does nothing.
"""

CHECKED_ATTRIBUTES = {
    "_checked": attr.label(default = "//:checked"),
    "_checked_by": attr.label(default = "//:bootstrapped", allow_single_file = True),
    "_checked_script": attr.label(default = "//bazel:checked.sh", allow_single_file = True),
}

def _is_released(label):
    # Building a program also proves NAME.tests of each crate below it.
    is_library = label == Label("//library/%s:%s" % (label.name.removesuffix(".tests"), label.name))
    return is_library or label in [Label("//bazel:checked_logic"), Label("//bazel:checked_linux_logic")]

def _as_file(ctx, files, **kwargs):
    return ctx.actions.args().add_all(files, **kwargs).use_param_file("%s", use_always = True).set_param_file_format("multiline")

def actions_for(ctx):
    """Gives `ctx.actions`, or a stand-in whose `run` and `run_shell` go through checked.sh."""
    mode = ctx.var.get("checked", "off")
    if mode not in ["off", "record", "take"]:
        fail("--define checked has to be off, record or take")
    if mode == "off" or not _is_released(ctx.label):
        return ctx.actions

