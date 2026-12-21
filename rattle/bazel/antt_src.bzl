# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""antt's crates as a repository, with the third-party crates at the versions in antt's Cargo.lock.

Adapted from the earlier Rattle's rule of the same name.
"""

load(":rust.bzl", "RUSTC_FLAGS")

def _crate(edition, features = [], deps = [], build_deps = None, **script):
    return struct(edition = edition, features = features, deps = deps, build_deps = build_deps, script = script)

# What Cargo resolves for the crates in antt.BUILD.bazel. A crate with build_deps has a build script.
_THIRD_PARTY = {
    "autocfg": _crate("2015"),
    "cc": _crate("2021", deps = ["find-msvc-tools", "shlex"]),
    "find-msvc-tools": _crate("2021"),
    "itoa": _crate("2021"),
    "libc": _crate("2021", ["std"], build_deps = []),
    # The script compiles C. These are the values that Cargo's release profile gives it.
    "libmimalloc-sys": _crate("2018", ["no_thp"], build_deps = ["cc"], links = "mimalloc", build_script_env = {"DEBUG": "false", "OPT_LEVEL": "3"}),
    "memchr": _crate("2021", ["alloc", "std"]),
    "mimalloc": _crate("2018", ["no_thp"], ["libmimalloc-sys"]),
    "num-bigint": _crate("2021", ["std"], ["num-integer", "num-traits"]),
    "num-integer": _crate("2018", ["i128", "std"], ["num-traits"]),
    "num-traits": _crate("2021", ["i128", "std"], build_deps = ["autocfg"]),
    "serde_core": _crate("2021", ["result", "std"], build_deps = []),
    "serde_json": _crate("2021", ["std"], ["itoa", "memchr", "serde_core", "zmij"], build_deps = []),
    "shlex": _crate("2018", ["std"]),
    "zmij": _crate("2021", build_deps = []),
}

_LOADS = """load("@rules_rust//cargo:defs.bzl", "cargo_build_script")
load("@rules_rust//rust:defs.bzl", "rust_library")
"""

def _call(rule, data, **attributes):
    common = 'srcs = glob(["**/*.rs"]), %s = glob(["**"]), rustc_flags = %r' % (data, RUSTC_FLAGS + ["--cap-lints=allow", "-Copt-level=3"])
    return "%s(%s, %s)\n" % (rule, common, ", ".join(["%s = %r" % it for it in attributes.items()]))

def _build_file(name, version):
    crate = _THIRD_PARTY[name]
    shared = dict(crate_features = crate.features, edition = crate.edition, version = version)
    deps = ["//third_party/" + it for it in crate.deps]
    text = _LOADS
    if crate.build_deps != None:
        below = ["//third_party/" + it for it in crate.build_deps]
        text += _call("cargo_build_script", "data", name = "build_script", crate_root = "build.rs", pkg_name = name, deps = below, **(shared | crate.script))
