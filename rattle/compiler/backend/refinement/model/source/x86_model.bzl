# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The model of x86-64 and Linux, as the antt libraries X86 and X86User."""

load("//logic/linux/table:model.bzl", "copy_model")

_FOLDERS = ["x86", "x86-user"]

_BUILD = """load("{rules}", "antt_library")

antt_library(name = "{name}", deps = {deps}, folder = "{folder}", jobs = 8, project = "project.json")
"""

def _x86_model_impl(rctx):
    copy_model(rctx, Label(":model.lock"), is_whole = True)

