"""`injective C` checks under `--unique-names`, which prints `C` with its
unique suffix (#1498)."""
import subprocess
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def test_injective_under_unique_names() -> None:
    result = subprocess.run(
        [sys.executable, "deduce.py", "--no-stdlib", "--unique-names",
         "test/should-validate/injective-tlet.pf"],
        cwd=ROOT, capture_output=True, text=True, timeout=300)
    assert result.returncode == 0, result.stdout + result.stderr
