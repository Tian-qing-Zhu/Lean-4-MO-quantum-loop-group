"""Unit and adversarial tamper tests for the v2 verification harness of MOQuantumLoopGroup."""

from __future__ import annotations

import json
import shutil
import tempfile
import unittest
from pathlib import Path

from harness.audit import (
    apply_amendment,
    audit_static,
    render_signoff_sheet,
    strip_lean_comments_and_strings,
)
from harness.dag import load_dag, save_dag, validate_dag
from harness.freeze import create_freeze_lock, verify_freeze_lock

ROOT = Path(__file__).resolve().parents[1]


class TestMOQuantumLoopGroupHarness(unittest.TestCase):
    def test_dag_valid_bijective_and_complete(self) -> None:
        report = validate_dag(ROOT)
        self.assertTrue(report.ok, msg=f"DAG errors: {report.errors}")
        self.assertEqual(len(report.warnings), 0, msg=f"DAG warnings: {report.warnings}")
        dag = json.loads((ROOT / "blueprint" / "dag.json").read_text(encoding="utf-8"))
        nodes = dag["nodes"]
        self.assertEqual(len(nodes), 81)

        proved = [
            n
            for n in nodes
            if n["kind"] in {"theorem", "proposition", "lemma", "corollary", "example"}
        ]
        self.assertEqual(len(proved), 61)
        self.assertTrue(all(n["status"] in {"proved", "verified"} for n in proved))

        defs = [n for n in nodes if n["kind"] == "definition"]
        self.assertEqual(len(defs), 13)

        conjs = [n for n in nodes if n["kind"] == "conjecture"]
        self.assertEqual(len(conjs), 1)
        self.assertEqual(conjs[0]["id"], "conj:1_4")

        exts = [n for n in nodes if n["kind"] == "external_hypothesis"]
        self.assertEqual(len(exts), 6)

    def test_freeze_lock_intact(self) -> None:
        res = verify_freeze_lock(ROOT)
        self.assertTrue(res.ok, msg=f"Freeze lock violations: {res.violations}")
        self.assertEqual(res.checked_files, 8)

    def test_static_hygiene_and_strict_pda(self) -> None:
        report = audit_static(ROOT, strict_pda=True)
        self.assertTrue(report.ok, msg=f"Static audit errors: {report.errors}")
        self.assertEqual(len(report.warnings), 0, msg=f"Static audit warnings: {report.warnings}")

    def test_comment_stripper_handles_nested_comments_and_strings(self) -> None:
        src = (
            "/- outer /- nested sorry axiom SimpleGraph -/ still comment sorry -/\n"
            "-- line comment with sorry and admit and SimpleGraph\n"
            'def s := "sorry axiom SimpleGraph"\n'
            "theorem real : True := by sorry\n"
        )
        cleaned = strip_lean_comments_and_strings(src)
        lines = cleaned.splitlines()
        self.assertNotIn("sorry", lines[0])
        self.assertNotIn("SimpleGraph", lines[0])
        self.assertNotIn("sorry", lines[1])
        self.assertNotIn("sorry", lines[2])
        self.assertIn("sorry", lines[3])

    def test_adversarial_tamper_and_hygiene_detection_in_temp_copy(self) -> None:
        with tempfile.TemporaryDirectory() as tmpdir:
            repo = Path(tmpdir) / "repo"
            shutil.copytree(
                ROOT,
                repo,
                ignore=shutil.ignore_patterns(".git", ".lake", "__pycache__", "*.pyc"),
            )
            for p in repo.rglob("*.lean"):
                p.chmod(0o644)
            create_freeze_lock(repo, note="Temp test freeze")

            # 1. Unauthorized frozen statement tampering is caught
            sec3 = repo / "Paper" / "Statements" / "Sec3.lean"
            orig_sec3 = sec3.read_text(encoding="utf-8")
            sec3.write_text(orig_sec3 + "\n-- unauthorized edit\n", encoding="utf-8")
            frz = verify_freeze_lock(repo)
            self.assertFalse(frz.ok)
            self.assertTrue(any("Sec3.lean" in v for v in frz.violations))
            sec3.write_text(orig_sec3, encoding="utf-8")
            self.assertTrue(verify_freeze_lock(repo).ok)

            # 2. Cycle injection is caught
            dag = load_dag(repo)
            for n in dag["nodes"]:
                if n["id"] == "thm:3_4":
                    n["uses"].append("thm:1_1")
            save_dag(repo, dag)
            dag_rep = validate_dag(repo)
            self.assertFalse(dag_rep.ok)
            self.assertTrue(any("Cycle detected" in e for e in dag_rep.errors))

            # Restore dag and test SimpleGraph + sorry + bare axiom static bans
            shutil.copy2(ROOT / "blueprint" / "dag.json", repo / "blueprint" / "dag.json")
            create_freeze_lock(repo, note="Restored temp freeze")

            ext_file = repo / "Paper" / "ExternalHypotheses.lean"
            ext_file.write_text(
                ext_file.read_text(encoding="utf-8")
                + "\naxiom forbidden_magic : True\n-- SimpleGraph in comment is ok\ndef badG := SimpleGraph\n",
                encoding="utf-8",
            )
            sanity_file = repo / "Paper" / "Sanity" / "NonVacuity.lean"
            sanity_file.write_text(
                sanity_file.read_text(encoding="utf-8") + "\ntheorem cheat : True := by sorry\n",
                encoding="utf-8",
            )
            stat = audit_static(repo)
            self.assertFalse(stat.ok)
            self.assertTrue(any("bare_axiom" in e for e in stat.errors))
            self.assertTrue(any("simple_graph_ban" in e for e in stat.errors))
            self.assertTrue(any("sorry" in e for e in stat.errors))

            # 3. RFC amendment workflow logs to deviations.md and updates freeze version
            info = apply_amendment(
                repo,
                node_id="thm:7_2",
                reason="Unit test RFC check",
                diff_summary="No-op unit test diff",
                approver="unit-test",
                refreeze=True,
            )
            self.assertIn("thm:7_1", info["impacted"])
            self.assertIn("thm:1_1", info["impacted"])
            self.assertTrue((repo / "audit" / "deviations.md").exists())
            self.assertTrue(render_signoff_sheet(repo).exists())


if __name__ == "__main__":
    unittest.main()
