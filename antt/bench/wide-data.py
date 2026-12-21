#!/usr/bin/env python3
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Print a program with one N-constructor data type, one ℕ field per constructor: the shape a
generated opcode table has. Admission time and memory against N are what it measures
(bench/README.md). Usage: bench/wide-data.py N > WideN.core.antt"""

import sys

