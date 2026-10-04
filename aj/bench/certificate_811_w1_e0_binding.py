"""Bind the retained W1 row to the already proved complete E0 literal row.

Run with Sage through memory_guard. This checks all 1319 coefficients over
QQ(v,N); it computes no new physical row and assumes no source transition.
The all-index semantics are supplied by K811E0WholeLiteralActual811, not by
this external check. No Jones colors are evaluated.
"""
import hashlib
import json
import sys
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
sys.path[:0] = [str(ROOT / "aj"), str(ROOT / "aj/bench")]


def pinned(path, expected):
    digest = hashlib.sha256(path.read_bytes()).hexdigest()
    if digest != expected:
        raise ValueError("immutable input changed: " + str(path))
    return dict(path=str(path.relative_to(ROOT)), sha256=digest,
                bytes=path.stat().st_size)


def main():
    from sage.all import QQ
    from streaming_sage_pickle import load
    packet_path = OUT / "actual_physical_e0_pullback_char0_recipe.json"
    row_path = OUT / "actual_raw9_physical_pullback_char0_offset1.sobj"
    inputs = [
        pinned(packet_path, "2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff"),
        pinned(row_path, "f6d33c930374edc3c02e45a78c8b12c03221aa7b5d99c2b0dff289cc08430165"),
    ]
    packet = json.loads(packet_path.read_text())
    row = load(str(row_path))["row"]
    if len(row) != 1319 or packet["variables"] != ["v", "N", "T"]:
        raise ValueError("source dimension or packet variable order changed")
    field = row.base_ring()
    if tuple(map(str, field.gens())) != ("v", "N") or field.ring().base_ring() != QQ:
        raise ValueError("W1 is not in the retained QQ(v,N) field")
    v, N = field.gens()

    def polynomial(terms):
        result = field(0)
        seen = set()
        for exponents, numerator, denominator in terms:
            if (len(exponents) != 3 or exponents[2] != 0
                    or any(type(e) is not int or e < 0 for e in exponents)
                    or tuple(exponents) in seen):
                raise ValueError("invalid scalar coefficient polynomial")
            seen.add(tuple(exponents))
            result += QQ(numerator) / QQ(denominator) * v**exponents[0] * N**exponents[1]
        return result

    literal = [field(0)] * 1319
    catalog = packet["literal_fraction_catalog"]
    for name, start, size in [
        ("generic_old_main_moment1068", 0, 1068),
        ("generic_old_born_moment55", 1242, 55),
        ("generic_created_born_diagonal11", 1308, 11),
    ]:
        seen = set()
        for index, fraction_id in packet["vectors"][name]:
            if type(index) is not int or not 0 <= index < size or index in seen:
                raise ValueError("invalid or repeated source address")
            seen.add(index)
            fraction = catalog[fraction_id]
            denominator = polynomial(fraction["denominator"])
            if not denominator:
                raise ValueError("zero generic denominator")
            literal[start + index] = polynomial(fraction["numerator"]) / denominator
    mismatches = [i for i in range(1319) if row[i] != literal[i]]
    if mismatches:
        raise ArithmeticError("W1 differs from proved E0 literal row at " + str(mismatches))
    report = dict(
        schema="811.w1.saved.e0.literal.binding.v1", inputs=inputs,
        coefficient_field="QQ(v,N)", coordinates_checked=1319,
        nonzero=sum(bool(f) for f in literal), exact_coefficient_binding=True,
        semantic_endpoint="JonesRec.Skein.K811E0WholeLiteralActual811.actual_next_jones_saved_e0",
        producer_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
        new_physical_row_computed=False, jones_colors_evaluated=False,
        kernel_coefficient_replay=False, ann_all_proved=False,
    )
    destination = OUT / "actual_w1_saved_e0_literal_binding.json"
    if destination.exists():
        if json.loads(destination.read_text()) != report:
            raise ValueError("preserve previous binding report")
    else:
        destination.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report), flush=True)


if __name__ == "__main__":
    main()
