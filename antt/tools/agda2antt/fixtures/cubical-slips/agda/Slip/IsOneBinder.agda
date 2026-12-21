-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
-- A proof of IsOne is irrelevant in Agda and is never written in antt: '.(IsOne φ) → A' is
-- '[ φ ] → A', in a signature and inside a type. Every other irrelevant binder is a hole
-- (fixtures/left-out).
module Slip.IsOneBinder where

