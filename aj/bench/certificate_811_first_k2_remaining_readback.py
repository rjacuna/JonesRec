#!/usr/bin/env python3
"""Read literal original M2 rows independently of their producer and Lean.

This checks literal provenance. It does not replace kernel compilation or
the independently proved action on the actual source.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

from certificate_lean_original_readback import decode

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
PIN = "171a3f059a7f9171aea8e3654fcec69477f858adcd9b0578a478f6ae91170339"


def original_polynomial(rows):
    result = {}
    for powers, numerator, denominator in rows:
        if len(powers) != 5 or powers[2] != 0:
            raise ValueError("Unexpected first-index dependence in original M2 row")
        key = tuple(powers[i] for i in (0, 1, 3, 4))
        result[key] = result.get(key, Fraction()) + Fraction(int(numerator), int(denominator))
    return {key: value for key, value in result.items() if value}


def require_literal_pair(numerator, denominator, original):
    if numerator != original_polynomial(original["numerator"]):
        raise ValueError("Original M2 numerator changed")
    if denominator != original_polynomial(original["denominator"]):
        raise ValueError("Original M2 denominator changed")


def main():
    source = OUT / "actual_integrated_first_k2_lower_rank4_child_recipe.json"
    raw = source.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PIN:
        raise ValueError("Original M2 row ledger changed")
    original = json.loads(raw)
    definitions_path = ROOT / "lean/JonesRec/Holonomic/FirstK2RemainingRows811/Definitions.lean"
    text = definitions_path.read_text()
    literals = dict(re.findall(r"^def (original(?:Numerator|Denominator)\d+) : Expr 4 := ([^\n]+)$", text, re.M))
    if len(literals) != 80:
        raise ValueError("Incomplete original polynomial literal inventory")
    pairs = [(decode(literals[f"originalNumerator{i}"], 4), decode(literals[f"originalDenominator{i}"], 4))
             for i in range(40)]
    if pairs[0] != ({}, {(0, 0, 0, 0): Fraction(1)}):
        raise ValueError("Original zero coordinate is not literal zero")
    ids = {name: [int(value) for value in values.split(",")]
           for name, values in re.findall(r"^def (rowIds[01][0-3]) : Fin 44 → Fin 40 := !\[([^\]]+)\]$", text, re.M)}
    if len(ids) != 8 or any(len(values) != 44 for values in ids.values()):
        raise ValueError("Incomplete original sparse coordinate map")
    selector = re.search(r"def originalRowIds[^\n]+\n([^\n]+)", text)[1]
    if re.sub(r"\s+", "", selector) != "(![![rowIds00,rowIds01,rowIds02,rowIds03],![rowIds10,rowIds11,rowIds12,rowIds13]]r)t":
        raise ValueError("Original incident/tail selector changed")
    pointers = components = mutations = zero_coordinates = 0
    used = {0}
    zero = {"numerator": [], "denominator": [[[0, 0, 0, 0, 0], "1", "1"]]}
    for r, incident in enumerate(original["incident_records"]):
        if incident["original_incident_basis_index"] != (0, 5)[r]:
            raise ValueError("Wrong original incident")
        for t, row in enumerate(incident["original_M2_rows"]):
            if row["actual_source44_row"] != (0, 16)[r] + t:
                raise ValueError("Wrong actual source44 row")
            sparse = {entry["column"]: entry["original_fraction"] for entry in row["original_M2_source44_sparse"]}
            leaf = ROOT / f"lean/JonesRec/Holonomic/FirstK2RemainingRows811/R{r}T{t}.lean"
            changes = re.findall(r"change originalValue v N Y Z (\d+)=FirstK2RankFour811.reducedCoefficients v N Y (\d+) (\d+)\*", leaf.read_text())
            if len(changes) != 44:
                raise ValueError("Original remaining-row proof pointer inventory differs")
            for column, index in enumerate(ids[f"rowIds{r}{t}"]):
                if not 0 <= index < 40:
                    raise ValueError("Literal pair outside retained inventory")
                original_pair = sparse.get(column, zero)
                numerator, denominator = pairs[index]
                require_literal_pair(numerator, denominator, original_pair)
                if changes[column] != (str(index), str(r), str(column // 4)):
                    raise ValueError("Original remaining-row proof pointer changed")
                used.add(index)
                pointers += 1
                components += 2
                if column in sparse:
                    changed = numerator.copy()
                    changed[(0, 0, 0, 0)] = changed.get((0, 0, 0, 0), Fraction()) + 1
                    try:
                        require_literal_pair(changed, denominator, original_pair)
                    except ValueError:
                        mutations += 1
                    else:
                        raise ValueError("Altered original numerator escaped readback")
                else:
                    zero_coordinates += 1
    if pointers != 352 or mutations != 90 or zero_coordinates != 262 or used != set(range(40)):
        raise ValueError("Incomplete original remaining-row readback")
    report = {"schema": "first_k2_remaining_original_rows_independent_readback_v1", "source_sha256": PIN,
              "definitions_sha256": hashlib.sha256(definitions_path.read_bytes()).hexdigest(),
              "original_sparse_coordinate_pointers_checked": pointers,
              "original_fraction_components_checked": components, "literal_zero_coordinates_checked": zero_coordinates,
              "original_unique_fraction_pairs_checked": 39, "numerator_coefficient_mutations_rejected": mutations,
              "all_original_literals_and_selectors_match": True, "actual_source_transport_kernel_bound": False,
              "ann_all_proved": False}
    target = OUT / "first_k2_remaining_original_rows_readback.json"
    temporary = target.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(target)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
