




        **kwargs
        args = ["$(rootpath %s)" % name, "$(rootpath stdout)", "in-source" if in_source else "here"] + arguments,
        args = ["$(rootpath %s_main)" % name],
        cc_deps = cc_deps,
        data = [name + "_main"],
        data = [name, "stdout"],
        deps = deps + [name, "//compiler/test-harness:test_harness"],
        name = name + "_main",
        name = name + "_test",
        name = name + "_test",
        size = "large",
        srcs = ["//compiler/test-harness:compare.sh"],
        srcs = ["//compiler/test-harness:run.sh"],
        tags = ["runs_program"] + (["external"] if in_source else []),
        tags = ["runs_program"],
    """
    """Builds the library NAME, whose tests src/main.rt lists. NAME_test runs them."""
    """Builds the program NAME. NAME_test checks that, given `arguments`, it prints the package's file stdout.
    )
    )
    )
    rattle_binary(
    rattle_binary(name = name, **kwargs)
    rattle_library(name = name, deps = deps, **kwargs)
    sh_test(
    sh_test(
    With in_source it runs in the package's folder, and may read any source. So its result isn't cached.
"""Tests of the compiler's crates."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
def printing_test(name, arguments = [], in_source = False, **kwargs):
def unit_tests(name, deps, cc_deps = None, **kwargs):
load("//bazel:rules.bzl", "rattle_binary", "rattle_library")
load("@rules_shell//shell:sh_test.bzl", "sh_test")
