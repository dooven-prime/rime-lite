"""Recompute the fixed XLV v2 bounded control without replacing its baseline."""

import json
import os
from pathlib import Path
import subprocess
import sys
from tempfile import TemporaryDirectory

PACKAGE = Path(__file__).resolve().parents[1]
script = PACKAGE / "controls/joint_radius_control.py"
result = json.loads(subprocess.check_output([sys.executable, "-O", "-B", str(script)], text=True))
expected = json.loads((PACKAGE / "results/finite-controls.v2.json").read_text(encoding="utf-8"))
if result != expected:
    raise SystemExit("FAIL Paper XLV v2 bounded control differs from the retained result")

inherited = PACKAGE / "controls"
environment = {**os.environ, "PYTHONOPTIMIZE": "0", "PYTHONDONTWRITEBYTECODE": "1"}
with TemporaryDirectory(prefix="paper45-v2-controls-") as directory:
    for name, saved, arguments in (
        ("fusion_log_arbitrary_start_control.py", "arbitrary-start.v1.json", ["--max-n", "6"]),
        ("audit_math.py", "mathematical-controls.v1.json", []),
    ):
        output = Path(directory) / saved
        subprocess.run([sys.executable, "-B", str(inherited / name), *arguments, "--output", str(output)],
                       env=environment, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        if json.loads(output.read_text(encoding="utf-8")) != json.loads(
                (PACKAGE / "results" / saved).read_text(encoding="utf-8")):
            raise SystemExit(f"FAIL inherited Paper XLV control differs: {name}")
print("PASS Paper XLV v2: complete n=3..6 joint graphs, independent atom updates and all retained distance checks")
print("PASS inherited Paper XLV controls: 65,992 arbitrary-start joint objects and bounded mathematical checks")
