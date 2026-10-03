#!/usr/bin/env python3
"""Read the original projection denominators back from literal Lean circuits.

This audit imports neither the exporter nor Lean source as Python.  The source
matrix identities and the final annihilation theorem are separate obligations.
"""
from fractions import Fraction
from pathlib import Path
import hashlib
import json
import re

from certificate_lean_original_readback import decode

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
SOURCE = OUT / "actual_integrated_third_denominator_products_char0.json"
MODULE = ROOT / "lean/JonesRec/Holonomic/ThirdProjectionDenominators811.lean"


def literal_terms(terms):
    result = {}
    for exponent, numerator, denominator in terms:
        key = tuple(exponent)
        if len(key) != 3 or any(type(x) is not int or x < 0 for x in key):
            raise ValueError("Invalid source exponent")
        coefficient = Fraction(int(numerator), int(denominator))
        if not coefficient or key in result:
            raise ValueError("Invalid or repeated source coefficient")
        result[key] = coefficient
    return result


def audit(text, group):
    factors = re.findall(r"^def P(\d+) : Expr 3 := ([^\n]+)$", text, re.M)
    if [int(i) for i, _ in factors] != list(range(9)):
        raise ValueError("Incomplete primitive factor inventory")
    definitions = {f"P{i}": expression for i, expression in factors}
    for i, expression in factors:
        record = group["primitive_integer_factors"][int(i)]
        if record["index"] != int(i) or decode(expression, 3) != literal_terms(record["literal_terms"]):
            raise ValueError("Primitive factor coefficient mismatch")

    blocks = re.findall(
        r"^namespace D(\d+)\ndef original : Expr 3 := ([^\n]+)\n"
        r"def factored : Expr 3 := ([^\n]+)$", text, re.M)
    if [int(i) for i, _, _ in blocks] != list(range(29)):
        raise ValueError("Incomplete original denominator inventory")
    originals = group["unique_original_denominators"]
    if len(originals) != 29:
        raise ValueError("Wrong original denominator count")
    for i, original, factored in blocks:
        expected = literal_terms(originals[int(i)]["literal_original_denominator_terms"])
        if decode(original, 3) != expected:
            raise ValueError("Original denominator coefficient mismatch")
        if decode(factored, 3, definitions) != expected:
            raise ValueError("Factor product changes an original denominator")

    match = re.search(
        r"^def coordinateDenominators : List \(\(ℕ × ℕ\) × ℕ\) := \[([^\n]*)\]$",
        text, re.M)
    if match is None:
        raise ValueError("Missing original coordinate references")
    triples = [(int(r), int(c), int(d)) for r, c, d in
               re.findall(r"\(\((\d+),(\d+)\),(\d+)\)", match[1])]
    if ",".join(f"(({r},{c}),{d})" for r, c, d in triples) != match[1]:
        raise ValueError("Unsupported coordinate reference syntax")
    expected = list(map(tuple, group["nonzero_matrix_coordinate_denominator_indices"]))
    if triples != expected or len(triples) != 244:
        raise ValueError("Original coordinate reference mismatch")
    if len({(r, c) for r, c, _ in triples}) != 244:
        raise ValueError("Repeated source coordinate")
    if any(not (0 <= r < 176 and 0 <= c < 130 and 0 <= d < 29) for r, c, d in triples):
        raise ValueError("Original coordinate reference outside its matrix")


def main():
    raw = SOURCE.read_bytes()
    source = json.loads(raw)
    if source["variables"] != ["v", "N", "X3"]:
        raise ValueError("Wrong source variable order")
    group = source["second_projection"]
    if group["scope"] != "0<=k3<=n":
        raise ValueError("Wrong source scope")
    text = MODULE.read_text()
    audit(text, group)
    mutations = [
        ("primitive_coefficient", text.replace("def P0 : Expr 3 := (.mul (.int (1))",
                                               "def P0 : Expr 3 := (.mul (.int (2))", 1)),
        ("original_denominator", text.replace("def original : Expr 3 := (.int (1))",
                                              "def original : Expr 3 := (.int (2))", 1)),
        ("factor_unit_sign", text.replace("def factored : Expr 3 := (.int (1))",
                                          "def factored : Expr 3 := (.int (-1))", 1)),
    ]
    coordinate = re.search(r"def coordinateDenominators .*? := \[([^\n]*)\]", text)
    first = re.match(r"\(\((\d+),(\d+)\),(\d+)\)", coordinate[1])
    changed = f"(({first[1]},{first[2]}),{(int(first[3])+1)%29})"
    mutations.append(("coordinate_denominator_index",
                      text[:coordinate.start(1)] + coordinate[1].replace(first[0], changed, 1)
                      + text[coordinate.end(1):]))
    rejected = []
    for name, mutation in mutations:
        if mutation == text:
            raise AssertionError(f"Mutation did not change input: {name}")
        try:
            audit(mutation, group)
        except ValueError:
            rejected.append(name)
        else:
            raise AssertionError(f"Mutation was accepted: {name}")
    report = {
        "source_sha256": hashlib.sha256(raw).hexdigest(),
        "module_sha256": hashlib.sha256(MODULE.read_bytes()).hexdigest(),
        "primitive_factors_checked": 9,
        "literal_original_denominators_checked": 29,
        "factor_product_equalities_checked": 29,
        "original_coordinate_references_checked": 244,
        "mutations_rejected": rejected,
        "source_transport_identity_kernel_bound": False,
        "ann_all_proved": False,
    }
    (OUT / "projection_denominator_readback.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    main()
