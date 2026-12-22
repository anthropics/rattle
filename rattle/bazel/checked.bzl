










            **kwargs
            arguments = words + [folder] + arguments,
            command = 'exec bash %s "$@"' % ctx.file._checked_script.path,
            ctx.actions.run_shell(command = command, tools = tools, arguments = arguments, inputs = inputs, outputs = outputs, progress_message = progress_message, **kwargs)
            folder, others = (ctx.label.workspace_root or ".") + "/build/checked", ctx.files._checked
            folder, others, outputs = record.path, [], outputs + [record]
            inputs = depset([ctx.file._checked_by, ctx.file._checked_script] + others, transitive = [inputs]),
            kwargs = {"mnemonic": "RattleTake", "progress_message": progress_message.replace("Checking", "Taking")}
            kwargs["execution_requirements"] = kwargs["execution_requirements"] | {"no-cache": ""}
            kwargs["progress_message"] = progress_message
            outputs = outputs,
            record = ctx.actions.declare_directory(outputs[0].basename + ".record")
            return
            tools = tools,
        # A release has only the theorem of NAME.tests, and not the steps that running its tests adds.
        # No other step reads antt's cache beside an output.
        )
        ctx.actions.run_shell(
        else:
        fail("--define checked has to be off, record or take")
        if ctx.label.name.endswith(".tests") and outputs[0].extension != "theorem":
        if mode == "take":
        results = _as_file(ctx, [file for file in outputs if file.extension != "cache"], expand_directories = False)
        return ctx.actions
        run_shell('exec %s "$@"' % executable.path, [executable], **kwargs)
        words = [mode, ctx.bin_dir.path, ctx.label.repo_name, ctx.file._checked_by.path, _as_file(ctx, inputs), results, command]
    """Gives `ctx.actions`, or a stand-in whose `run` and `run_shell` go through checked.sh."""
    "_checked": attr.label(default = "//:checked"),
    "_checked_by": attr.label(default = "//:bootstrapped", allow_single_file = True),
    "_checked_script": attr.label(default = "//bazel:checked.sh", allow_single_file = True),
    # Building a program also proves NAME.tests of each crate below it.
    def run(executable, **kwargs):
    def run_shell(command, tools, arguments, inputs, outputs, progress_message, **kwargs):
    if mode == "off" or not _is_released(ctx.label):
    if mode not in ["off", "record", "take"]:
    is_library = label == Label("//library/%s:%s" % (label.name.removesuffix(".tests"), label.name))
    mode = ctx.var.get("checked", "off")
    return ctx.actions.args().add_all(files, **kwargs).use_param_file("%s", use_always = True).set_param_file_format("multiline")
    return is_library or label in [Label("//bazel:checked_logic"), Label("//bazel:checked_linux_logic")]
    return struct(run = run, run_shell = run_shell)
"""
"""Takes the logic's and the library's proof results from a release, in place of checking them.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
CHECKED_ATTRIBUTES = {
def _as_file(ctx, files, **kwargs):
def _is_released(label):
def actions_for(ctx):
trusted. With `--define checked=record`, each runs as usual and also packs them. Otherwise this does nothing.
With `--define checked=take`, each of their steps copies its outputs from build/checked, which is
}
