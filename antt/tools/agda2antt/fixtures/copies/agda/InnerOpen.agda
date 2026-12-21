











  got : A
  got = get
  open Box b public
  open Box b public
  open Cell c public
  open Cell c public
  open Cell c public
  open Pack c public
  open Tag t public
  same : A
  same = item
  twin : A
  twin = lab
-- A := ℕ its type is a named type, in the original a variable
-- a is itself a box, of functions from b's type to b's field's type
-- c's type is Pack at exactly the parameters before c, so Agda treats 'same' like a field too
-- clause leaves out the parameters before it.
-- Copyright 2026 Anthropic PBC
-- each, a field is the record's field at that parameter, and Agda keeps it a projection whose
-- Inner modules that open, publicly, the fields of one parameter (the LAST, but for Twin): inside
-- SPDX-License-Identifier: Apache-2.0
-- the parameter before the record argument has the type parameter A as its type: in a copy at
-- the parameter before the record argument is hidden, and the record's type determines it
-- the record argument c has another name than the r of Cell's own 'get'
-- two parameters of the record's own type, the opened one first (Twin) or last (TwinL): under
-- UseInnerOpen's Re, Twin's copies name Twin's own 'get' and 'inner' as originals, TwinL's Cell's
module Celled {x : A} (c : Cell A x) where
module Inner (a : Box (Box A → A)) (b : Box A) where
module InnerOpen (A : Set) where
module Packed (a : Box (Box A → A)) (c : Pack A a) where
module Sized {X : Set} (b : Box X) where
module Tagged (x : A) (t : Tag A x) where
module Twin {x : A} (c c′ : Cell A x) where
module TwinL {x : A} (c′ c : Cell A x) where
open import Boxes
