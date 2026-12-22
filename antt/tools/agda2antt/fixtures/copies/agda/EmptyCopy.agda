


-- A copy of a data type with no constructors: nothing in Agda's reflected syntax says what it
-- copies, so the copy and the original are emitted as two types (the converter's report names
-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
-- the pair). To Agda they are one type; nothing here relies on that.
import Param
module EmptyCopy where
open import Base
open Param ℕ
pick : Param.Empty ℕ → Empty → Empty
pick a b = b
