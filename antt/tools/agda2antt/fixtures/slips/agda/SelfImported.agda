-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0

-- As SelfNamed, with the definition spelled 'self-a' IMPORTED: the converter asks whether any
-- definition in the dumps is so spelled, which is all that an import can bring, and primes the
-- block's word: 'self′-b = self-a'. 'g-it' states Agda's value.
module SelfImported where

open import Base
open import SelfImportedDep

