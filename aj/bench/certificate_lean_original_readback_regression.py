#!/usr/bin/env python3
"""Reject original-source mutations even when the manifest hash is updated."""
import hashlib
import json
from pathlib import Path
import tempfile

from certificate_lean_original_readback import audit_at_one, decode

ROOT = Path(__file__).resolve().parents[2]


def must_reject(action):
    try:
        action()
    except ValueError:
        return
    raise AssertionError("Corrupted original source was accepted")


def main():
    assert decode("p1", 1, {"p0": "(.var 0)", "p1": "(.add p0 (.int (-1)))"}) == {
        (1,): 1, (0,): -1,
    }
    for expression, definitions in (
        ("p0", {}),
        ("p0", {"p0": "p1", "p1": "p0"}),
        ("(.pow (.var 0) (-1))", {}),
        ("(.var 1)", {}),
    ):
        must_reject(lambda: decode(expression, 1, definitions))
    source = ROOT / "aj/bench/fixtures/8_11_born23_original_scalar_source.json"
    manifest = ROOT / "lean/JonesRec/Ore/Check/Ann/A811Born23Scalar/manifest.json"
    good = audit_at_one(source, manifest)
    assert good["source_indices"] == [61, 63, 85, 87, 97, 99]
    entries = json.loads(manifest.read_text())
    entry = next(item for item in entries if item["source_index"] == 87)
    text = (ROOT / entry["path"]).read_text()
    with tempfile.TemporaryDirectory(prefix="jonesrec-literal-readback-") as temporary:
        temporary = Path(temporary)
        for name, corrupted in (
            ("coefficient", text.replace("(.int (-1))", "(.int (-2))", 1)),
            ("substitution", text.replace(".var 2, .int 1]", ".var 2, .int 2]", 1)),
            ("common_reference", text.replace(
                "def originalCommon : Expr 4 := p0", "def originalCommon : Expr 4 := missing")),
        ):
            assert text != corrupted, "Mutation did not exercise the certificate"
            path = temporary / (name + ".lean")
            path.write_text(corrupted)
            item = dict(entry, path=str(path),
                        module_sha256=hashlib.sha256(corrupted.encode()).hexdigest())
            changed = temporary / (name + ".json")
            changed.write_text(json.dumps([item]))
            must_reject(lambda: audit_at_one(source, changed))
    print(json.dumps({
        "original_polynomials_matched": good["original_polynomials_independently_decoded"],
        "named_subcircuits_checked": True,
        "invalid_and_cyclic_references_rejected": True,
        "coefficient_substitution_and_common_reference_mutations_rejected": True,
        "ann_all_proved": False,
    }))


if __name__ == "__main__":
    main()
