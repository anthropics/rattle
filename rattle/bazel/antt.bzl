











        "_antt": attr.label(default = "@antt_src//:antt", executable = True, cfg = "target"),
        "_check": attr.label(default = "//bazel:check_antt.sh", allow_single_file = True, executable = True, cfg = "exec"),
        "_lay_out": attr.label(default = "//bazel:lay_out.sh", allow_single_file = True),
        "axioms": attr.string_list(),
        "checked": "A depset of the folders of checked modules, its own and those of all the libraries below it.",
        "deps": attr.label_list(providers = [AnttLibraryInfo]),
        "folder": "Where its project file is, from the top of this workspace.",
        "folder": attr.string(mandatory = True),
        "jobs": attr.int(default = 1),
        "layout": "A depset of words for lay_out.sh, which place it and all the libraries below it.",
        "project": attr.label(allow_single_file = [".json"], mandatory = True),
        "sources": "A depset of the Files that those words name.",
        "srcs": "The Files of its own src/.",
        "srcs": attr.label_list(allow_files = [".antt"], mandatory = True),
        # With cfg = "exec", Bazel would build antt's crates a second time.
        arguments = [arguments],
        axioms = axioms,
        deps = _ALWAYS + deps,
        deps = deps,
        executable = ctx.executable._check,
        execution_requirements = {"cpu:%d" % ctx.attr.jobs: ""},
        folder = "%s/%s" % (native.package_name(), folder),
        folder = folder or native.package_name(),
        inputs = depset(transitive = [sources, below]),
        jobs = 8,
        jobs = jobs,
        mnemonic = "AnttCheck",
        name = name,
        name = name,
        outputs = [checked],
        progress_message = "Checking the antt library %{label}",
        project = folder + "/antt-project.json",
        project = project,
        srcs = native.glob(["src/**/*.antt"]),
        srcs = native.glob([folder + "/src/**/*.antt"]),
        tags = tags,
        tags = tags,
        tools = [ctx.executable._antt, ctx.file._lay_out],
        use_default_shell_env = True,
        visibility = ["//visibility:public"],
        visibility = visibility,
      axioms: those that its project file or one below it lists, but for excluded middle and choice.
      deps: the libraries that the project file mounts, but for antt's std, native, text, collections and seplogic.
      folder: where other projects mount it, if it's in another repository.
      jobs: how many modules antt checks at a time.
      name: the target's name, which need not be the library's.
      project: the project file.
      tags: Bazel's tags.
      visibility: Bazel's visibility.
    """
    """One of the libraries that come with antt, in `folder` below this package."""
    """The package's project file and src/. Building it checks every module, and NAME_test passes if that does.
    )
    )
    )
    _checked_test(name = name + "_test", size = "small", library = name, tags = tags)
    _library(
    _library(
    Args:
    arguments = ctx.actions.args()
    arguments.add("--")
    arguments.add_all([ctx.executable._antt, str(ctx.attr.jobs), folder, checked.path, ",".join(ctx.attr.axioms)])
    arguments.add_all(below, expand_directories = False)
    arguments.add_all(layout)
    attrs = {
    attrs = {"library": attr.label()},
    below = depset(transitive = [dep.checked for dep in deps])
    checked = ctx.actions.declare_directory(ctx.label.name + ".checked")
    ctx.actions.run(
    ctx.actions.write(script, "#!/bin/sh\n", is_executable = True)
    deps = [dep[AnttLibraryInfo] for dep in ctx.attr.deps]
    doc = "An antt library.",
    doc = "Passes if the library builds, which is to say that antt accepts it.",
    fields = {
    folder = ctx.attr.folder
    implementation = _checked_test_impl,
    implementation = _library_impl,
    info = AnttLibraryInfo(checked = depset([checked], transitive = [below]), folder = folder, layout = layout, sources = sources, srcs = ctx.files.srcs)
    layout = depset(["%s=%s" % (folder, ctx.file.project.path)], transitive = [dep.layout for dep in deps])
    return [DefaultInfo(executable = script, runfiles = ctx.runfiles(ctx.files.library))]
    return [DefaultInfo(files = depset([checked])), info]
    script = ctx.actions.declare_file(ctx.label.name + ".sh")
    sources = depset([ctx.file.project] + ctx.files.srcs, transitive = [dep.sources for dep in deps])
    test = True,
    },
    },
"""Libraries that are written in antt alone."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
)
)
_ALWAYS = [Label("//antt:" + it) for it in ["collections", "native", "seplogic", "std", "text"]]
_checked_test = rule(
_library = rule(
AnttLibraryInfo = provider(
def _checked_test_impl(ctx):
def _library_impl(ctx):
def antt_library(name, deps = [], axioms = [], jobs = 1, folder = None, project = "antt-project.json", tags = [], visibility = ["//visibility:public"]):
def antt_own_library(name, folder, deps = [], tags = []):
