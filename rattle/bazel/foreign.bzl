# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""The image of a program that calls foreign code, which has all of that code and libc."""

load("@rules_cc//cc:cc_library.bzl", "cc_library")
load("@rules_rust//rust:defs.bzl", "rust_binary", "rust_common", "rust_library", "rust_library_group", "rust_static_library")
load(":proofs.bzl", "crate_name")
load(":rust.bzl", "RUSTC_FLAGS")

ForeignInfo = provider(
    doc = "The foreign code of a crate and of all the crates below it.",
    fields = {
        "crates": "A depset with the name of each that has any.",
        "shims": "A depset with a Rust crate for each of those, as rules_rust's DepVariantInfo.",
    },
)

FOREIGN_ATTRIBUTES = {
    "shims": attr.label(doc = "The result of `compile_shims`.", providers = [rust_common.crate_group_info]),
}

_GENERATED = {"edition": "2024", "tags": ["manual", "no-clippy", "no-rustfmt"]}

_LINK_OBJECT = '#[link(name = "%s", kind = "static", modifiers = "+verbatim")] unsafe extern "C" {}'

def foreign_info(ctx):
    own = [ctx.attr.shims[rust_common.crate_group_info].dep_variant_infos] if ctx.attr.shims else []
    below = [dep[ForeignInfo] for dep in ctx.attr.deps]
    return ForeignInfo(
        crates = depset([crate_name(ctx)] if own else [], transitive = [it.crates for it in below]),
        shims = depset(transitive = own + [it.shims for it in below]),
    )

def compile_shims(name, source, cc_deps, rust_deps):
    """Makes one foreign crate of a Rattle crate's shims, which also brings its C libraries."""
    rust_library(
        name = name + "_crate",
        srcs = [source],
        link_deps = cc_deps,
        rustc_flags = RUSTC_FLAGS,
        deps = rust_deps,
        **_GENERATED
    )
    rust_library_group(name = name, deps = [name + "_crate"], tags = ["manual"])

def _image_root_impl(ctx):
    shims = ctx.attr.crate[ForeignInfo].shims

