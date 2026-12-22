








            deps = ["//" + it for it in _FOLDERS[:index]],
            folder = file.package + "/" + name,
            name = name,
            rules = Label("//bazel:antt.bzl"),
        # Under its usual name, antt would prefer it to the file that an editor reads.
        ), executable = False)
        file = Label(":%s/antt-project.json" % name)
        project = json.decode(rctx.read(file))
        project.pop("src")
        rctx.file(name + "/BUILD.bazel", _BUILD.format(
        rctx.file(name + "/project.json", json.encode(project), executable = False)
        rctx.rename("locked/%s/antt/%s" % (name, project["name"]), name + "/src")
    copy_model(rctx, Label(":model.lock"), is_whole = True)
    for index, name in enumerate(_FOLDERS):
    rctx.delete("locked")
"""
"""The model of x86-64 and Linux, as the antt libraries X86 and X86User."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
_BUILD = """load("{rules}", "antt_library")
_FOLDERS = ["x86", "x86-user"]
antt_library(name = "{name}", deps = {deps}, folder = "{folder}", jobs = 8, project = "project.json")
def _x86_model_impl(rctx):
load("//logic/linux/table:model.bzl", "copy_model")
x86_model = repository_rule(implementation = _x86_model_impl)
