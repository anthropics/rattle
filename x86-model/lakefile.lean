-- Copyright 2026 Anthropic PBC
-- SPDX-License-Identifier: Apache-2.0
import Lake
import Lake.CLI.Build
open Lake DSL

package «x86-model»

require x86 from "x86/lean"
require «x86-user» from "x86-user/lean"
require «x86-run» from "x86-run"
