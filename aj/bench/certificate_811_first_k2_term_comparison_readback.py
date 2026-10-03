#!/usr/bin/env python3
"""Independently read retained term products and their original source pointers.

No producer is imported. This literal export audit neither establishes an
actual source shift nor asserts an all-index annihilation theorem.
"""
import hashlib
import json
from pathlib import Path
import re

from certificate_lean_original_readback import add, mul, decode, source_polynomial

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
MODULE = ROOT / "lean/JonesRec/Holonomic/FirstK2TermComparisons811.lean"
ORDER = [0, 1, 3, 2]
PINS = {
    "fullincident_boundary13_quotient_portable.json": "3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22",
    "actual_integrated_first_k2_two_incident_flux_factors.json": "a34a216b9449668df89ad7ed6236008cb0f983a9b76b1ead97a2231a140391b7",
    "actual_integrated_first_k2_two_incident_recipe.json": "8e2d19463e56c84cb7a4aa00b662050a220f70dfa496216bf86107667f58f8e1",
    "fullincident_boundary13_source_bindings.json": "d4cb0df9683e3408480be5ce255ac262ae81341eaa83d87d7b04e6890001c80d",
}


def definitions(text):
    pairs = re.findall(r"^def (\w+) : Expr 4 := (.*)$", text, re.M)
    if len({name for name, _ in pairs}) != len(pairs):
        raise ValueError("Duplicate literal circuit definition")
    return dict(pairs)


def main():
    sources = {}
    for name, pin in PINS.items():
        raw = (OUT / name).read_bytes()
        if hashlib.sha256(raw).hexdigest() != pin:
            raise ValueError("Immutable source changed: " + name)
        sources[name] = json.loads(raw)
    ledger = sources["fullincident_boundary13_quotient_portable.json"]
    flux = sources["actual_integrated_first_k2_two_incident_flux_factors.json"]
    bindings = sources["fullincident_boundary13_source_bindings.json"]
    manifest = json.loads((OUT / "first_k2_term_comparison_preflight.json").read_text())
    module_hash = hashlib.sha256(MODULE.read_bytes()).hexdigest()
    if module_hash != manifest["lean_sha256"]:
        raise ValueError("Term module digest differs")
    if [manifest["source_sha256"], manifest["flux_source_sha256"], manifest["source_recipe_sha256"]] != list(PINS.values())[:3]:
        raise ValueError("Retained term source pins differ")
    text = MODULE.read_text()
    globals_ = definitions(text.split("namespace R0C0T0\n", 1)[0])
    cache, original_components = {}, 0

    def original(name, raw):
        nonlocal original_components
        if decode(name, 4, globals_, _cache=cache) != source_polynomial(raw, ORDER):
            raise ValueError("Original fraction component differs: " + name)
        original_components += 1

    for i, item in enumerate(flux["incident_flux_records"][0]["supported_original_flux_components"]):
        for prefix, key in [("b", "original_b"), ("c", "canceled_c")]:
            fraction = item[key]["original_fraction"]
            original(prefix + "Num" + str(i), fraction["numerator"])
            original(prefix + "Den" + str(i), fraction["denominator"])
    locations = []
    for ri, record in enumerate(flux["incident_flux_records"]):
        for item in record["original_coefficient13_nonzero"]:
            j = len(locations)
            fraction = item["value"]["original_fraction"]
            original("aNum" + str(j), fraction["numerator"])
            original("aDen" + str(j), fraction["denominator"])
            locations.append([ri, item["incident_basis_column"]])
    if manifest["coefficient_locations"] != locations or len(locations) != 15:
        raise ValueError("Original incident coefficient locations differ")
    physical = []
    for i, row in enumerate(bindings["incident_basis13x4"]):
        nonzero = [(j, entry) for j, entry in enumerate(row) if entry["numerator"]]
        if len(nonzero) != 1:
            raise ValueError("Original sparse source basis changed")
        j, fraction = nonzero[0]
        physical.append(j)
        original("shapeNum" + str(i), fraction["numerator"])
        original("shapeDen" + str(i), fraction["denominator"])
    if physical != [0, 0, 1, 1, 1, 2, 2, 2, 3, 3, 3, 3, 3] or original_components != 64:
        raise ValueError("Original source selectors/component coverage differs")

    pointers, mutations = set(), 0
    blocks = re.findall(r"^namespace (R\dC\dT\d+)\n(.*?)^end \1$", text, re.M | re.S)
    expected_blocks = {f"R{r['row']}C{r['physical_column']}T{r['term_index']}" for r in manifest["term_cross_checks"]}
    if len(blocks) != 30 or {n for n, _ in blocks} != expected_blocks:
        raise ValueError("Incomplete original term-product inventory")
    for name, block in blocks:
        ri, col, term = map(int, re.fullmatch(r"R(\d)C(\d)T(\d+)", name).groups())
        index = col if ri == 0 else {2: 22, 3: 23}[col]
        if f"def nx : Expr 4 := originalNumerator {ri} {col} {term}" not in block or f"def dx : Expr 4 := originalDenominator {ri} {col} {term}" not in block:
            raise ValueError("Original numerator/denominator pointer differs")
        local = {**globals_, **definitions(block)}
        num, den = [decode(key, 4, local) for key in ["numerator", "denominator"]]
        item = ledger["identities"][index]["original_rational_terms"][term]
        np, dp = [source_polynomial(item[key], ORDER) for key in ["numerator", "denominator"]]
        difference = add(mul(np, den), {e: -a for e, a in mul(num, dp).items()})
        if difference or not np or not den:
            raise ValueError("Original term cross product differs: " + name)
        changed = decode("(.add numerator (.int 1))", 4, local)
        if not add(mul(np, den), {e: -a for e, a in mul(changed, dp).items()}):
            raise AssertionError("Numerator coefficient mutation accepted")
        pointers.add((index, term))
        mutations += 1
    expected_pointers = {(i, j) for i in [0, 1, 2, 3, 22, 23] for j, item in
                         enumerate(ledger["identities"][i]["original_rational_terms"]) if item["numerator"]}
    if pointers != expected_pointers:
        raise ValueError("Changed original nonzero term coverage")
    report = {
        "schema": "first_k2_original_term_literal_readback_v1", "source_pins": PINS,
        "term_module_sha256": module_hash, "original_fraction_components_decoded": 64,
        "original_source_basis_selectors": physical, "original_nonzero_term_products_checked": 30,
        "original_nonzero_term_pointers_checked": 30, "numerator_coefficient_mutations_rejected": mutations,
        "all_literal_source_coefficients_and_signed_units_match": True,
        "source_shift_law_kernel_bound": False, "ann_all_proved": False,
    }
    target = OUT / "first_k2_term_comparison_original_readback.json"
    temporary = target.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(target)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
