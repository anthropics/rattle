




    cases()
    from ..antt_lines import OPAQUE, cases, unbroken
    from antt_lines import OPAQUE, cases, unbroken
"""Lets scripts outside antt import `OPAQUE` and `unbroken` from tools/antt_lines.py; --cases runs its cases."""
# (importing must leave no __pycache__ in the source tree)
# Copyright 2026 Anthropic PBC
# SPDX-License-Identifier: Apache-2.0
__all__ = ["OPAQUE", "unbroken"]
except ImportError:  # run by its path
if __name__ == "__main__" and sys.argv[1:] == ["--cases"]:
import os
import sys
sys.dont_write_bytecode = True
sys.path.insert(0, os.path.dirname(os.path.dirname(os.path.abspath(__file__))))
try:
