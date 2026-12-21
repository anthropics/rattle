-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- A hidden argument's name is a LABEL (call sites write '{x′ = …}'), so the converter cannot
-- prime it; the other binders of the signature must keep off it. The unnamed first argument is
-- printed x, so the explicit x would be printed x′, like the hidden one: 'x ≡ x′' then read
-- 'x′ ≡ x′'. 'use' fits the right type only. The same in a data constructor's type.
module HiddenLabel where

open import Base

