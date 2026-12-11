#!/usr/bin/env python3
"""Integration tests using newly created source text, no cached graph snapshot."""
from collections import Counter
import json
import subprocess
import sys
import tempfile
import unittest
from pathlib import Path

HERE = Path(__file__).resolve().parent


class Integration(unittest.TestCase):
    def test_source_driven_roundtrip(self):
        with tempfile.TemporaryDirectory(prefix="fracture-3d-test-") as temp:
            root = Path(temp)
            repo = root/"repo"
            files = {
                "LatticeFracture.lean": "import LatticeFracture.Range.Interval\nimport LatticeFracture.Analytic.Extra\n",
                "LatticeFracture/Atomistic/Potential.lean": "/- theorem fake -/\ntheorem forceLaw : True := by trivial\n",
                "LatticeFracture/Range/Interval.lean": "import LatticeFracture.Atomistic.Potential\ntheorem supersonic_result : True := by trivial\n",
                "LatticeFracture/Analytic/Extra.lean": "import LatticeFracture.Atomistic.Potential\nlemma extra_result : True := by trivial\n",
                "Unimported.lean": "theorem unrelated : True := by trivial\n",
            }
            for name, body in files.items():
                path = repo/name
                path.parent.mkdir(parents=True, exist_ok=True)
                path.write_text(body)
            def git(*args):
                return subprocess.run(["git", "-C", str(repo), *args], check=True,
                                      capture_output=True, text=True).stdout.strip()
            git("init", "-q")
            git("add", ".")
            git("-c", "user.name=Atlas test", "-c", "user.email=atlas-test@example.invalid",
                "commit", "-qm", "source fixture")
            expected_commit = git("rev-parse","HEAD")
            out = root/"out"
            cmd = [sys.executable,str(HERE/"rebuild_3d.py"),"--repo",str(repo),"--out",str(out)]
            subprocess.run([*cmd,"--require-clean"],check=True)
            names = ("dendrite","protein-fibers")
            datasets = [json.loads((out/(n+"-noctilux.json")).read_text()) for n in names]
            imports = {
                ("LatticeFracture.Range.Interval","LatticeFracture"),
                ("LatticeFracture.Analytic.Extra","LatticeFracture"),
                ("LatticeFracture.Atomistic.Potential","LatticeFracture.Range.Interval"),
                ("LatticeFracture.Atomistic.Potential","LatticeFracture.Analytic.Extra"),
            }
            declarations = Counter({
                ("LatticeFracture.Atomistic.Potential","forceLaw"):1,
                ("LatticeFracture.Range.Interval","supersonic_result"):1,
                ("LatticeFracture.Analytic.Extra","extra_result"):1,
            })
            for d in datasets:
                self.assertEqual(d["source_commit"],expected_commit)
                self.assertFalse(d["source_tree_dirty"])
                self.assertEqual({(e["dependency"],e["dependent"]) for e in d["imports"]},imports)
                self.assertEqual(Counter((x["module"],x["name"]) for x in d["memberships"]),declarations)
                m = {n["id"]:n for n in d["modules"]}
                self.assertEqual(len(m),4)
                self.assertNotIn("Unimported",m)
                self.assertEqual(d["spine"][0],d["potential"])
                self.assertEqual(d["spine"][-1],d["target"])
                self.assertGreater(m[d["target"]]["pos"][1],m[d["potential"]]["pos"][1])
                self.assertEqual(m["LatticeFracture.Range.Interval"]["label"],"Macroscopic scale")
                self.assertNotIn("label",m["LatticeFracture"])
                for e in d["imports"]:
                    self.assertEqual(e["points"][0],m[e["dependency"]]["pos"])
                    self.assertEqual(e["points"][-1],m[e["dependent"]]["pos"])
                    self.assertLess(m[e["dependency"]]["stage"],m[e["dependent"]]["stage"])
                for b in d["memberships"]:
                    self.assertEqual(b["points"][0],m[b["module"]]["pos"])
                self.assertEqual(d["audit"]["modules"],4)
            self.assertEqual(datasets[0]["source_content_sha256"],datasets[1]["source_content_sha256"])
            p = repo/"LatticeFracture/Analytic/Extra.lean"
            p.write_text(p.read_text()+"\nlemma added : True := by trivial\n")
            dirty = subprocess.run([*cmd,"--require-clean","--layout","dendrite"],capture_output=True,text=True)
            self.assertNotEqual(dirty.returncode,0)
            self.assertIn("not clean",dirty.stderr)
            subprocess.run([*cmd,"--layout","dendrite"],check=True)
            changed = json.loads((out/"dendrite-noctilux.json").read_text())
            self.assertTrue(changed["source_tree_dirty"])
            self.assertNotEqual(changed["source_content_sha256"],datasets[0]["source_content_sha256"])
            self.assertEqual(changed["audit"]["memberships"],4)


if __name__ == "__main__":
    unittest.main()
