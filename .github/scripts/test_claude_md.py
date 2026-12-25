"""CLAUDE.md is the license, verbatim, and nothing else.

The owner put the MITNC-1.0 text here so a reader of this file sees the terms
(owner, 22 Dec 2026). Guidance lives in AGENTS.md, and this check is what keeps
it that way: the file must be byte-for-byte LICENSE, so a line of guidance
added here fails, and the copy cannot drift from the license it repeats.
"""
import unittest
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


class ClaudeMdTest(unittest.TestCase):
    def test_claude_md_is_the_license_verbatim(self):
        claude = (ROOT / "CLAUDE.md").read_bytes()
        license_ = (ROOT / "LICENSE").read_bytes()
        self.assertEqual(
            claude,
            license_,
            "CLAUDE.md must be LICENSE verbatim; guidance is written in AGENTS.md",
        )

    def test_claude_md_carries_no_guidance(self):
        # Equality above already implies this while LICENSE holds no heading.
        # It stays as its own assertion so that relaxing the first test cannot
        # quietly let guidance back in.
        for line in (ROOT / "CLAUDE.md").read_text(encoding="utf-8").splitlines():
            self.assertFalse(
                line.startswith("#"),
                f"guidance belongs in AGENTS.md, not in CLAUDE.md: {line!r}",
            )


if __name__ == "__main__":
    unittest.main()
