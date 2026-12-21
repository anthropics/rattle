-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

{-# OPTIONS --cubical --guardedness #-}
-- A data type's parameter that is not the same wherever the type occurs in its constructors' types is
-- printed as an index, and so are the parameters after it (fixtures/slips, VariedParameter). Levels
-- are another matter: antt writes them in front of the binders, and no level argument is printed
-- inside the declaration. (A level that varies is a hole: fixtures/left-out.)
module Slip.VariedLevel where

