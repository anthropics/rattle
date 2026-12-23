# Copyright 2026 Rattle CN contributors
# SPDX-License-Identifier: Apache-2.0
import unittest

import commit_message


def check(message, allow=commit_message.NO_WHY_AREAS):
    subject, body, trailers = commit_message.split(message)
    return commit_message.problems(subject, body, allow), subject, body, trailers


class CommitMessage(unittest.TestCase):
    def test_a_full_message_passes(self):
        found, subject, body, _ = check(
            "rattle/compiler: 让 repr(packed) 的字段不再取整\n"
            "\n"
            "Why: place 按字段自己的 align 取整，packed 结构体的 offset 因此不对。\n"
            "What: place 多一个 packed 参数，struct_layout 的 align 跟着变成 1。\n"
            "\n"
            "Fixes #12\n"
            "Assisted-by: Codex\n"
        )
        self.assertEqual(found, [])
        self.assertEqual(subject, "rattle/compiler: 让 repr(packed) 的字段不再取整")

    def test_a_mechanical_area_may_leave_why_out(self):
        found, _, _, _ = check("docs: 修 README 里的 clone 命令\n")
        self.assertEqual(found, [])

    def test_a_code_commit_without_a_body_fails(self):
        found, _, _, _ = check("rattle/compiler: 让 repr(packed) 的字段不再取整\n")
        self.assertEqual(len(found), 1)
        self.assertIn("Why:", found[0])

    def test_the_body_must_start_with_why(self):
        found, _, _, _ = check(
            "rattle/compiler: 让 repr(packed) 的字段不再取整\n\n这次把 place 改了。\n"
        )
        self.assertTrue(any("Why:" in line for line in found))

    def test_the_subject_needs_an_area(self):
        found, _, _, _ = check("让 repr(packed) 的字段不再取整\n\nWhy: 因为不对。\n")
        self.assertTrue(any("area" in line for line in found))

    def test_an_empty_summary_fails(self):
        for subject in ("docs: update", "ci: fix", "rattle/compiler: 更新", "docs: misc"):
            found, _, _, _ = check(subject + "\n")
            self.assertTrue(any("says nothing" in line for line in found), subject)

    def test_a_long_subject_fails(self):
        found, _, _, _ = check("docs: " + "x" * 90 + "\n")
        self.assertTrue(any("characters" in line for line in found))

    def test_a_long_line_fails(self):
        found, _, _, _ = check("docs: 修 README\n\nWhy: " + "y" * 120 + "\n")
        self.assertTrue(any("wrap" in line for line in found))

    def test_trailers_are_recognised(self):
        _, _, body, trailers = check(
            "docs: 修 README\n\nWhy: 命令是错的。\n\nReported-by: A <a@example.com>\nTested-by: B <b@example.com>\n"
        )
        self.assertEqual(len(trailers), 2)
        self.assertEqual(body, ["Why: 命令是错的。"])

    def test_no_workflow_runs_the_commit_message_check(self):
        """A commit-message gate in CI blocked the maintainer's own merge-style commit.

        The checker is a recommendation and a local hook; CI must not run it, because main's
        history contains commits it would refuse (MISTAKES.yaml commit-message-gate-blocked-main).
        """
        root = commit_message.ROOT
        for path in (root / ".github" / "workflows").glob("*.yml"):
            text = path.read_text(encoding="utf-8")
            self.assertNotIn(
                "commit_message.py",
                text,
                f"{path.name} runs the commit-message check in CI",
            )

    def test_the_repository_history_is_not_checked_here(self):
        # The checker reads a range, so an empty range is not a failure.
        self.assertEqual(commit_message.split("")[0], "")


if __name__ == "__main__":
    unittest.main()