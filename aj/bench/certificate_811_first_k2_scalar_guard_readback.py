#!/usr/bin/env python3
"""Read the original first-k2 guard products without importing their producer.

Decode literal Lean circuits, retain signed units and all 120 common/term
references, and compare them with the unchanged unspecialized source ledger.
This export audit supplies no source transport or annihilation theorem.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path
import re

from certificate_lean_original_readback import add, mul, decode, source_polynomial

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
SOURCE = OUT / "fullincident_boundary13_quotient_portable.json"
MODULE = ROOT / "lean/JonesRec/Holonomic/FirstK2ScalarGuards811.lean"
SOURCE_SHA = "3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22"
INDICES = [0, 1, 2, 3, 22, 23]
ORDER = [0, 1, 3, 2]
ONE = {(0, 0, 0, 0): Fraction(1)}


def power(poly, exponent):
    result = ONE
    for _ in range(exponent):
        result = mul(result, poly)
    return result


def primitives():
    v, n, y, x = [
        {tuple(int(i == j) for i in range(4)): Fraction(1)}
        for j in range(4)
    ]
    negative_one = {(0, 0, 0, 0): Fraction(-1)}
    return {
        "v": v, "N": n, "Y": y, "X": x,
        "S": add(power(v, 2), negative_one),
        "C": add(mul(power(v, 6), power(n, 4)), negative_one),
        "R1": add(mul(power(v, 2), x), negative_one),
        "H1": add(mul(mul(power(v, 4), power(n, 2)), x), negative_one),
        "R2": add(mul(power(v, 2), y), negative_one),
        "H2": add(mul(mul(power(v, 4), power(n, 2)), y), negative_one),
        "I2": add(power(n, 2), {e: -c for e, c in y.items()}),
    }


def definitions(text):
    pairs = re.findall(r"^def (\w+) : Expr 4 := (.*)$", text, re.M)
    if len({name for name, _ in pairs}) != len(pairs):
        raise ValueError("Duplicate literal circuit declaration")
    return dict(pairs)


def require_equal(actual, expected, description):
    if actual != expected:
        raise ValueError("Original guard differs: " + description)


def main():
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA:
        raise ValueError("Original scalar ledger changed")
    source = json.loads(raw)
    manifest = json.loads((OUT / "first_k2_scalar_guard_export.json").read_text())
    module_hash = hashlib.sha256(MODULE.read_bytes()).hexdigest()
    if manifest["source_sha256"] != SOURCE_SHA or manifest["module_sha256"] != module_hash:
        raise ValueError("Original source/module digest differs")
    if manifest["original_variables"] != ["v", "N", "X2", "X1"]:
        raise ValueError("Unspecialized variable order changed")
    if manifest["first_endpoint_I1_premise_required"] or manifest["raw_preproduct_guards_asserted_nonzero"]:
        raise ValueError("Unjustified first-endpoint or preproduct premise")
    if [r["source_index"] for r in manifest["records"]] != INDICES:
        raise ValueError("Retained identity set/order changed")
    text = MODULE.read_text()
    global_defs = definitions(text.split("namespace N0\n", 1)[0])
    expected_primitives = primitives()
    if set(global_defs) != {"guard" + name for name in expected_primitives}:
        raise ValueError("Primitive guard inventory differs")
    for name, expected in expected_primitives.items():
        require_equal(decode("guard" + name, 4, global_defs), expected, name)

    leaf_manifest = json.loads((ROOT / "lean/JonesRec/Ore/Check/Ann/A811FirstK2Scalar/manifest.json").read_text())
    if [row["source_index"] for row in leaf_manifest] != INDICES:
        raise ValueError("Original scalar leaf selection differs")
    hashes, groups_checked, references_checked, mutations_rejected = [], 0, 0, 0
    for row, record in zip(leaf_manifest, manifest["records"]):
        index = record["source_index"]
        item = source["identities"][index]
        path = ROOT / row["path"]
        leaf_hash = hashlib.sha256(path.read_bytes()).hexdigest()
        if leaf_hash != row["module_sha256"] or row["source_sha256"] != SOURCE_SHA:
            raise ValueError("Original scalar leaf digest differs")
        leaf_defs = definitions(path.read_text())
        expected = [item["denominator"], *[t["denominator"] for t in item["original_rational_terms"]]]
        original_array = re.search(r"^def originalDenominatorCircuits : Fin 19 → Expr 4 := !\[(.*)\]$", path.read_text(), re.M)
        if original_array is None:
            raise ValueError("Original nineteen denominators missing")
        leaf_refs = ["originalCommon", *[r.strip() for r in original_array[1].split(",")]]
        if len(leaf_refs) != 20:
            raise ValueError("Original denominator array resized")
        block = re.search(r"^namespace N" + str(index) + r"\n(.*?)^end N" + str(index) + r"$", text, re.M | re.S)
        if block is None:
            raise ValueError("Original guard namespace missing")
        local_defs = definitions(block[1])
        if set(local_defs) != {"g" + str(i) for i in range(len(record["groups"]))}:
            raise ValueError("Local literal product inventory differs")
        all_defs = {**global_defs, **local_defs}
        literal_array = re.search(r"^def factoredGuards : Fin 20 → Expr 4 := !\[(.*)\]$", block[1], re.M)
        if literal_array is None or "def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits" not in block[1]:
            raise ValueError("Original common/term reference map changed")
        refs = [r.strip() for r in literal_array[1].split(",")]
        if refs != ["g" + str(r) for r in record["original_reference_indices"]] or len(refs) != 20:
            raise ValueError("Literal guard references differ")
        for j, group in enumerate(record["groups"]):
            actual = decode("g" + str(j), 4, all_defs)
            original = source_polynomial(group["original_polynomial"], ORDER)
            require_equal(actual, original, f"N{index}/g{j}")
            if group["unit"] not in (-1, 1):
                raise ValueError("Original signed unit changed")
            metadata_product = {(0, 0, 0, 0): Fraction(group["unit"])}
            for name, exponent in group["factors"]:
                if name not in expected_primitives or type(exponent) is not int or exponent < 1:
                    raise ValueError("Unknown original primitive/exponent")
                metadata_product = mul(metadata_product, power(expected_primitives[name], exponent))
            require_equal(metadata_product, original, f"N{index}/signed metadata {j}")
            # A mutation of the literal product must fail the same comparison.
            altered = {**all_defs, "g" + str(j): "(.mul (.int (-1)) " + local_defs["g" + str(j)] + ")"}
            try:
                require_equal(decode("g" + str(j), 4, altered), original, "mutated signed unit")
            except ValueError:
                mutations_rejected += 1
            else:
                raise AssertionError("Signed-unit mutation was accepted")
            groups_checked += 1
        cache = {}
        for pos, (reference, leaf_ref, raw_guard) in enumerate(zip(refs, leaf_refs, expected)):
            original = source_polynomial(raw_guard, ORDER)
            require_equal(decode(reference, 4, all_defs, _cache=cache), original, f"N{index}/reference{pos}")
            require_equal(decode(leaf_ref, 4, leaf_defs), original, f"N{index}/original leaf{pos}")
            references_checked += 1
        hashes.append({"path": row["path"], "sha256": leaf_hash})
    if groups_checked != 34 or references_checked != 120 or mutations_rejected != 34:
        raise ValueError("Incomplete unchanged guard coverage")
    report = {
        "source_sha256": SOURCE_SHA, "guard_module_sha256": module_hash,
        "scalar_leaf_modules": hashes, "primitive_guards_independently_decoded": 11,
        "original_signed_products_independently_decoded": groups_checked,
        "original_common_and_term_references_checked": references_checked,
        "signed_unit_mutations_rejected": mutations_rejected,
        "all_original_coefficients_exponents_and_signed_units_match": True,
        "no_source_specialization": True, "first_endpoint_I1_premise_required": False,
        "raw_preproduct_guards_asserted_nonzero": False, "ann_all_proved": False,
    }
    target = OUT / "first_k2_scalar_guard_original_readback.json"
    temporary = target.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(target)
    print(json.dumps(report))


if __name__ == "__main__":
    main()
