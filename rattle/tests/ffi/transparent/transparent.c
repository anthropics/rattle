


#include <stdint.h>
// Copyright 2026 Anthropic PBC
// SPDX-License-Identifier: Apache-2.0
Entry filled(Entry it) { return (Entry){it.weight * 2, it.weight, it.handle + 1, 7}; }
typedef struct { float weight, share; int32_t handle; uint32_t spare; } Entry;
