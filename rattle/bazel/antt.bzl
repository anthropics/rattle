# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Libraries that are written in antt alone."""

AnttLibraryInfo = provider(
    doc = "An antt library.",
    fields = {
        "checked": "A depset of the folders of checked modules, its own and those of all the libraries below it.",
        "folder": "Where its project file is, from the top of this workspace.",
        "layout": "A depset of words for lay_out.sh, which place it and all the libraries below it.",
        "sources": "A depset of the Files that those words name.",
        "srcs": "The Files of its own src/.",
    },
)

def _library_impl(ctx):
    deps = [dep[AnttLibraryInfo] for dep in ctx.attr.deps]
    folder = ctx.attr.folder
    layout = depset(["%s=%s" % (folder, ctx.file.project.path)], transitive = [dep.layout for dep in deps])
    sources = depset([ctx.file.project] + ctx.files.srcs, transitive = [dep.sources for dep in deps])
    below = depset(transitive = [dep.checked for dep in deps])

    checked = ctx.actions.declare_directory(ctx.label.name + ".checked")
    arguments = ctx.actions.args()
    arguments.add_all([ctx.executable._antt, str(ctx.attr.jobs), folder, checked.path, ",".join(ctx.attr.axioms)])
    arguments.add_all(layout)
    arguments.add("--")
    arguments.add_all(below, expand_directories = False)
    ctx.actions.run(
        executable = ctx.executable._check,
        arguments = [arguments],
        inputs = depset(transitive = [sources, below]),
        tools = [ctx.executable._antt, ctx.file._lay_out],
        outputs = [checked],
        execution_requirements = {"cpu:%d" % ctx.attr.jobs: ""},
        use_default_shell_env = True,
        mnemonic = "AnttCheck",
        progress_message = "Checking the antt library %{label}",
    )

    info = AnttLibraryInfo(checked = depset([checked], transitive = [below]), folder = folder, layout = layout, sources = sources, srcs = ctx.files.srcs)
    return [DefaultInfo(files = depset([checked])), info]

_library = rule(
    implementation = _library_impl,
    attrs = {
        "axioms": attr.string_list(),
        "deps": attr.label_list(providers = [AnttLibraryInfo]),
        "folder": attr.string(mandatory = True),
        "jobs": attr.int(default = 1),
        "project": attr.label(allow_single_file = [".json"], mandatory = True),
        "srcs": attr.label_list(allow_files = [".antt"], mandatory = True),
        # With cfg = "exec", Bazel would build antt's crates a second time.
        "_antt": attr.label(default = "@antt_src//:antt", executable = True, cfg = "target"),
        "_check": attr.label(default = "//bazel:check_antt.sh", allow_single_file = True, executable = True, cfg = "exec"),
