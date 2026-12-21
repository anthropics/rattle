# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Tests of the compiler's crates."""

load("@rules_shell//shell:sh_test.bzl", "sh_test")
load("//bazel:rules.bzl", "rattle_binary", "rattle_library")

def unit_tests(name, deps, cc_deps = None, **kwargs):
    """Builds the library NAME, whose tests src/main.rt lists. NAME_test runs them."""
    rattle_library(name = name, deps = deps, **kwargs)
    rattle_binary(
        name = name + "_main",
        cc_deps = cc_deps,
        deps = deps + [name, "//compiler/test-harness:test_harness"],
        **kwargs
    )
    sh_test(
        name = name + "_test",
        srcs = ["//compiler/test-harness:run.sh"],
