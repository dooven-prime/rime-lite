"""Test documented receipt routing with mocked Lean subprocesses."""

from contextlib import chdir, redirect_stdout
import importlib.util
import io
import json
from pathlib import Path
import shlex
import sys
from tempfile import TemporaryDirectory
import unittest
from unittest.mock import patch


ROOT = Path(__file__).resolve().parents[1]
SCRIPT = ROOT / "experiments/paper49/validation/replay_lean.py"
DOC = ROOT / "tools/release/paper49_lean/README.md"
VERSION = (
    "Lean (version 4.33.0, x86_64-unknown-linux-gnu, "
    "commit d8b18978322de05a8f3dba51ef03cf5461676c17, Release)"
)


class ReproductionReceipts(unittest.TestCase):
    def setUp(self):
        spec = importlib.util.spec_from_file_location("paper49_frozen_replay", SCRIPT)
        self.replay = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(self.replay)
        directory = self.enterContext(TemporaryDirectory())
        self.root = Path(directory)
        package = self.root / "experiments/paper49"
        lean = package / "lean"
        lean.mkdir(parents=True)
        self.retained = package / "results/lean-replay.v1.json"
        self.retained.parent.mkdir()
        self.baseline = (ROOT / "experiments/paper49/results/lean-replay.v1.json").read_bytes()
        self.retained.write_bytes(self.baseline)
        (package / "source-provenance.v1.json").write_text('{"files": []}', encoding="utf-8")
        script = package / "validation/replay_lean.py"
        script.parent.mkdir()
        script.write_bytes(SCRIPT.read_bytes())
        self.enterContext(patch.multiple(self.replay, ROOT=self.root, PACKAGE=package,
                                        LEAN=lean, UPSTREAM=lean / "upstream/paper48",
                                        __file__=str(script)))
        self.enterContext(patch.object(self.replay, "inspect_dependencies", return_value=[]))
        self.enterContext(patch.object(self.replay.subprocess, "run"))
        self.enterContext(patch.object(self.replay, "capture", side_effect=self.compiler_output))
        self.enterContext(patch.object(self.replay, "check_audits", side_effect=self.audit_output))
        self.enterContext(chdir(self.root))
        self.enterContext(redirect_stdout(io.StringIO()))

    def compiler_output(self, command, cwd, env=None):
        if command[-1] == "--version":
            return VERSION
        if command[-1] == "env":
            return f"LEAN_SYSROOT={self.root / 'compiler'}\nLEAN_PATH=fixture\n"
        return ""

    @staticmethod
    def audit_output(source, stdout, count, prefix=""):
        return [{"declaration": f"{source.stem}.fixture{i}", "axioms": []} for i in range(count)]

    def documented_arguments(self):
        commands = [shlex.split(line) for line in DOC.read_text(encoding="utf-8").splitlines()
                    if line.startswith("python -O -B experiments/paper49/validation/replay_lean.py ")]
        self.assertEqual(len(commands), 1)
        command = commands[0]
        self.assertIn("--receipt", command)
        self.assertEqual(command[command.index("--receipt") + 1], "output/paper49-lean-replay.run.json")
        return command[3:]

    def test_documented_command_keeps_platform_specific_receipt_separate(self):
        with patch.object(sys, "argv", self.documented_arguments()):
            self.replay.main()
        fresh = json.loads((self.root / "output/paper49-lean-replay.run.json").read_text(encoding="utf-8"))
        self.assertEqual(fresh["lean_version"], VERSION)
        self.assertNotEqual(fresh["lean_version"], json.loads(self.baseline)["lean_version"])
        self.assertEqual(self.retained.read_bytes(), self.baseline)

    def test_failed_documented_replay_removes_only_its_runtime_receipt(self):
        fresh = self.root / "output/paper49-lean-replay.run.json"
        fresh.parent.mkdir()
        fresh.write_text('{"status": "old run"}', encoding="utf-8")
        with patch.object(sys, "argv", self.documented_arguments()), \
                patch.object(self.replay, "capture", side_effect=OSError("fixture compiler failure")):
            with self.assertRaisesRegex(OSError, "fixture compiler failure"):
                self.replay.main()
        self.assertFalse(fresh.exists())
        self.assertEqual(self.retained.read_bytes(), self.baseline)

    def test_archive_instructions_use_the_existing_safe_wrapper(self):
        text = DOC.read_text(encoding="utf-8")
        self.assertIn("python -O -B replay.py --verify-inputs-only", text)
        self.assertIn("python -O -B replay.py --lake lake", text)
        self.assertIn("replay-output/", text)


if __name__ == "__main__":
    unittest.main()
