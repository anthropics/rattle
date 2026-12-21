# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0

"""Lets scripts outside antt import `OPAQUE` and `unbroken` from tools/antt_lines.py; --cases runs its cases."""

import os
import sys

sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
# (importing must leave no __pycache__ in the source tree)
