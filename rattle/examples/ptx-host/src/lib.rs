// Copyright 2026 Open Rattle contributors
// SPDX-License-Identifier: Apache-2.0

//! Zero-dependency PTX emitter and cross-platform CUDA Driver API host runner
//! for issues #22 and #297 of the branch this fork merged.

pub mod cublas;
pub mod cuda_driver;
pub mod cudnn;
pub mod launch;
pub mod ptx;

#[cfg(test)]
mod tests;
