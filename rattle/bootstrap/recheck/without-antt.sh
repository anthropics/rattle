#!/bin/bash
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

# without-antt.sh FOLDER: copies compiler/antt's source, with each import as a function that never returns.
# The reference has no foreign functions, and compiler/cli/listing calls none of these.

