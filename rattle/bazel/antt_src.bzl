














                rctx.symlink(part, place)
            if part.basename != "BUILD.bazel" and place not in folders:
            output = "third_party/" + name,
            place = folder + "/" + part.basename
            sha256 = locked[name]["checksum"],
            strip_prefix = "%s-%s" % (name, version),
            type = "tar.gz",
            url = "https://static.crates.io/crates/{0}/{0}-{1}.crate".format(name, version),
        )
        below = ["//third_party/" + it for it in crate.build_deps]
        deps.append(":build_script")
        for package in lock.split("[[package]]")[1:]
        for part in antt.get_child(*folder.split("/")).readdir():
        rctx.download_and_extract(
        rctx.file("third_party/%s/BUILD.bazel" % name, _build_file(name, version), executable = False)
        rctx.symlink(antt.get_child(name), name)
        text += _call("cargo_build_script", "data", name = "build_script", crate_root = "build.rs", pkg_name = name, deps = below, **(shared | crate.script))
        version = locked[name]["version"]
        {line.partition(" = ")[0]: line.partition(" = ")[2].strip('"') for line in package.splitlines()}
    """Returns the fields of each package in a Cargo.lock that have one line, by the package's name."""
    "autocfg": _crate("2015"),
    "cc": _crate("2021", deps = ["find-msvc-tools", "shlex"]),
    "find-msvc-tools": _crate("2021"),
    "itoa": _crate("2021"),
    "kernels/judge",
    "kernels/proved",
    "kernels/proved/kernel",
    "kernels/proved/store",
    "kernels/proved/wide",
    "libc": _crate("2021", ["std"], build_deps = []),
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
    # A crate's own build file would end the package that holds them all.
    # The script compiles C. These are the values that Cargo's release profile gives it.
    # This workspace's name depends on which module is the root.
    ]
    antt = rctx.path(Label("//antt:BUILD.bazel")).dirname.get_child("lib").realpath.dirname
    common = 'srcs = glob(["**/*.rs"]), %s = glob(["**"]), rustc_flags = %r' % (data, RUSTC_FLAGS + ["--cap-lints=allow", "-Copt-level=3"])
    crate = _THIRD_PARTY[name]
    deps = ["//third_party/" + it for it in crate.deps]
    folders = ["crates/" + it.basename for it in antt.get_child("crates").readdir() if it.is_dir] + _KERNELS
    for folder in folders:
    for name in ["Cargo.lock", "Cargo.toml"]:
    for name in _THIRD_PARTY:
    if crate.build_deps != None:
    locked = _locked(rctx.read(antt.get_child("Cargo.lock")))
    packages = [
    rctx.template("BUILD.bazel", Label("//bazel:antt.BUILD.bazel"), {"%{rust.bzl}": str(Label("//bazel:rust.bzl"))}, executable = False)
    return "%s(%s, %s)\n" % (rule, common, ", ".join(["%s = %r" % it for it in attributes.items()]))
    return struct(edition = edition, features = features, deps = deps, build_deps = build_deps, script = script)
    return text + _call("rust_library", "compile_data", name = name, crate_root = "src/lib.rs", visibility = ["//:__subpackages__"], deps = deps, **shared)
    return {it["name"]: it for it in packages}
    shared = dict(crate_features = crate.features, edition = crate.edition, version = version)
    text = _LOADS
"""
"""
"""antt's crates as a repository, with the third-party crates at the versions in antt's Cargo.lock.
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
# The crates that lie outside `crates`.
# What Cargo resolves for the crates in antt.BUILD.bazel. A crate with build_deps has a build script.
]
_KERNELS = [
_LOADS = """load("@rules_rust//cargo:defs.bzl", "cargo_build_script")
_THIRD_PARTY = {
Adapted from the earlier Rattle's rule of the same name.
antt_src = repository_rule(implementation = _antt_src_impl, local = True)
def _antt_src_impl(rctx):
def _build_file(name, version):
def _call(rule, data, **attributes):
def _crate(edition, features = [], deps = [], build_deps = None, **script):
def _locked(lock):
load(":rust.bzl", "RUSTC_FLAGS")
load("@rules_rust//rust:defs.bzl", "rust_library")
}
