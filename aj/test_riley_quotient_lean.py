"""Check acceptance and corruption rejection for quotient Rabin certificates.

Run ``sage -python aj/test_riley_quotient_lean.py`` after building the Lean
dependencies. The negative cases must fail on the arithmetic proof itself.
"""
import json
from pathlib import Path
import re
import subprocess
import sys
import tempfile

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT / "lean/gen"))
from riley_quotient_factors import emit
from check_character import unexpected_axioms


def main():
    rows = json.loads((ROOT / "aj/data/riley_census.json").read_text())["two_bridge"]
    _, good = emit(next(row for row in rows if row["knot"] == "7_4"), 0)
    variants = [("good", good)]
    for name, declaration in [("wrong_remainder", "t0_2"), ("wrong_modulus", "fZ")]:
        source, count = re.subn(
            rf"^(noncomputable def {declaration} : ℤ\[X\] := .*)$",
            r"\1 + 1", good, count=1, flags=re.MULTILINE)
        assert count == 1
        variants.append((name, source))
    source, count = re.subn(
        r"(multiplication_identity \d+ (?:\[[^\]]*\] ){5})\[[^\]]*\]",
        r"\g<1>[1]", good, count=1)
    assert count == 1
    variants.append(("wrong_identity", source))
    with tempfile.TemporaryDirectory(prefix="riley-quotient-") as tmp:
        for name, source in variants:
            path = Path(tmp) / (name + ".lean")
            path.write_text(source)
            run = subprocess.run(
                ["lake", "env", "lean", "--root=" + tmp, "-j1", "-M8192",
                 "-DrelaxedAutoImplicit=false", "-DmaxSynthPendingDepth=3", str(path)],
                cwd=ROOT / "lean", capture_output=True, text=True, timeout=120)
            log = run.stdout + run.stderr
            accepted = run.returncode == 0 and not unexpected_axioms(log)
            if accepted != (name == "good"):
                raise AssertionError(name + "\n" + log)
            rejection = ("error: unsolved goals", "error: Type mismatch",
                         "error: Tactic `decide` evaluated that the proposition",
                         "error: Tactic `decide` proved that the proposition")
            if name != "good" and not any(marker in log for marker in rejection):
                raise AssertionError("No arithmetic rejection for " + name + "\n" + log)
            print(name + ": kernel " + ("accepted" if accepted else "rejected"), flush=True)


if __name__ == "__main__":
    main()
