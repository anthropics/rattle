















        "crate": attr.label(providers = [ForeignInfo]),
        "crates": "A depset with the name of each that has any.",
        "imports": attr.label(allow_single_file = True),
        "shims": "A depset with a Rust crate for each of those, as rules_rust's DepVariantInfo.",
        # A thread runs our code as it ends, so a shared object has to stay loaded.
        **_GENERATED
        **_GENERATED
        **kwargs
        alwayslink = True,
        compile_data = [imports],
        crates = depset([crate_name(ctx)] if own else [], transitive = [it.crates for it in below]),
        deps = [name + "_foreign_code", name + "_libc"],
        deps = [name + "_root"],
        deps = rust_deps,
        link_deps = cc_deps,
        linkopts = ["-Wl,-z,nodelete"],
        linkstatic = True,
        name = name + "_crate",
        name = name,
        name = name,
        rustc_flags = ["-Lnative=$(BINDIR)/%s/%s" % (workspace, native.package_name())],
        rustc_flags = RUSTC_FLAGS,
        shims = depset(transitive = own + [it.shims for it in below]),
        srcs = [imports],
        srcs = [name + "_root"],
        srcs = [source],
    """Makes a C library of a crate's imports and its foreign code, for an image that other rules link."""
    """Makes one foreign crate of a Rattle crate's shims, which also brings its C libraries."""
    """Runs the system's linker on a program's imports and its foreign code."""
    "shims": attr.label(doc = "The result of `compile_shims`.", providers = [rust_common.crate_group_info]),
    # Only the crates that are named are linked.
    # The imports have `main`. Naming them here puts them before the archives that they refer to.
    # The toolchain lists this library after libc, which has some functions only in an archive.
    )
    )
    )
    )
    _image_root(name = name + "_root", crate = crate, imports = imports, tags = ["manual"])
    _image_root(name = name + "_root", crate = crate, tags = ["manual"])
    attrs = {
    below = [dep[ForeignInfo] for dep in ctx.attr.deps]
    cc_library(
    cc_library(name = name + "_libc", linkopts = ["-lc"], tags = ["manual"])
    ctx.actions.write(root, "\n".join(lines) + "\n")
    doc = "The foreign code of a crate and of all the crates below it.",
    fields = {
    implementation = _image_root_impl,
    lines += ["extern crate %s;" % it.crate_info.name for it in shims.to_list()]
    lines = ["#![no_main]", _LINK_OBJECT % ctx.file.imports.basename] if ctx.file.imports else []
    own = [ctx.attr.shims[rust_common.crate_group_info].dep_variant_infos] if ctx.attr.shims else []
    return [DefaultInfo(files = depset([root])), rust_common.crate_group_info(dep_variant_infos = shims)]
    return ForeignInfo(
    root = ctx.actions.declare_file(ctx.label.name + ".rs")
    rust_binary(
    rust_library(
    rust_library_group(name = name, deps = [name + "_crate"], tags = ["manual"])
    rust_static_library(name = name + "_foreign_code", srcs = [name + "_root"], deps = [name + "_root"], **_GENERATED)
    shims = ctx.attr.crate[ForeignInfo].shims
    workspace = native.package_relative_label(imports).workspace_root
    },
    },
"""The image of a program that calls foreign code, which has all of that code and libc."""
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
)
)
_GENERATED = {"edition": "2024", "tags": ["manual", "no-clippy", "no-rustfmt"]}
_image_root = rule(
_LINK_OBJECT = '#[link(name = "%s", kind = "static", modifiers = "+verbatim")] unsafe extern "C" {}'
def _image_root_impl(ctx):
def compile_shims(name, source, cc_deps, rust_deps):
def foreign_info(ctx):
def image_library(name, crate, imports, **kwargs):
def link_image(name, crate, imports):
FOREIGN_ATTRIBUTES = {
ForeignInfo = provider(
load(":proofs.bzl", "crate_name")
load(":rust.bzl", "RUSTC_FLAGS")
load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("@rules_rust//rust:defs.bzl", "rust_binary", "rust_common", "rust_library", "rust_library_group", "rust_static_library")
}
