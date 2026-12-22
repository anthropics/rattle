











-- Clauses that match mk or hold, whose hidden field Agda names the variable for after the
-- Copyright 2026 Anthropic PBC
-- field's binder (item), where the constructor item is in scope: the variable must not be
-- no clause names item: the converter prints the catch-all clause once for each constructor
-- printed under the constructor's name.
-- SPDX-License-Identifier: Apache-2.0
-- the field stays hidden: the variable is printed beside its label
-- variables called like constructors of antt's built-in module
catch (mk b) empty = zero
catch (mk b) s     = suc zero
catch : Tagged → Shelf → ℕ
catch-it : catch (mk {zero} true) (item zero) ≡ suc zero
catch-it = refl
held (hold s) (item n) = n
held (hold s) empty    = zero
held : Holder → Shelf → ℕ
held-it : held (hold (same (suc zero))) (item zero) ≡ zero
held-it = refl
hidden (mk {k} b) (item n) = k
hidden (mk {k} b) empty    = k
hidden : Tagged → Shelf → ℕ
hidden-it : hidden (mk {suc zero} true) (item zero) ≡ suc zero
hidden-it = refl
module Clash where
open import Base
open import Shelf
open import Tagged
pick : ℕ → ℕ → Bool → ℕ
pick yes no false = no
pick yes no true  = yes
pick-it : pick zero (suc zero) false ≡ suc zero
pick-it = refl
weigh (mk b) (item n) = n
weigh (mk b) empty    = zero
weigh : Tagged → Shelf → ℕ
weigh-it : weigh (mk {suc zero} true) (item zero) ≡ zero
weigh-it = refl
