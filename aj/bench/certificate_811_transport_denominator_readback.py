#!/usr/bin/env python3
"""Independently read a bounded original transport denominator batch.

Only literal polynomial syntax is accepted.  No exporter is imported, and
neither Python nor Lean source is evaluated as code.
"""
import argparse
from pathlib import Path
import hashlib
import json
import re

from certificate_811_projection_denominator_readback import literal_terms
from certificate_lean_original_readback import decode

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
SOURCE = OUT / "actual_integrated_third_denominator_products_char0.json"
COUNTS = {"third_index174": (14, 784, 2913, "0<=k3<n"),
          "color174": (21, 2873, 5655, "0<=k3<=n")}


def audit(factor_text, batch_text, source, manifest):
    group_name = manifest["group"]
    if group_name not in COUNTS:
        raise ValueError("Unknown original transport group")
    nf, nd, nc, scope = COUNTS[group_name]
    group = source[group_name]
    if (len(group["primitive_integer_factors"]), len(group["unique_original_denominators"]),
        len(group["nonzero_matrix_coordinate_denominator_indices"]), group["scope"]) != (nf, nd, nc, scope):
        raise ValueError("Incomplete original inventory")
    first, last = manifest["original_denominator_indices"]
    if any(type(i) is not int for i in (first, last)) or not 0 <= first < last <= nd:
        raise ValueError("Invalid retained denominator range")
    factors = re.findall(r"^def P(\d+) : Expr 3 := ([^\n]+)$", factor_text, re.M)
    if [int(i) for i, _ in factors] != list(range(nf)):
        raise ValueError("Incomplete literal primitive factors")
    definitions = {f"P{i}": e for i, e in factors}
    for i, expression in factors:
        expected = group["primitive_integer_factors"][int(i)]
        if expected["index"] != int(i) or decode(expression, 3) != literal_terms(expected["literal_terms"]):
            raise ValueError("Primitive factor coefficient mismatch")
    blocks = re.findall(r"^namespace D(\d+)\ndef original : Expr 3 := ([^\n]+)\n"
                        r"def factored : Expr 3 := ([^\n]+)$", batch_text, re.M)
    if [int(i) for i, _, _ in blocks] != list(range(first, last)):
        raise ValueError("Original denominator index omitted or changed")
    for i, original, factored in blocks:
        expected = literal_terms(group["unique_original_denominators"][int(i)]["literal_original_denominator_terms"])
        if decode(original, 3) != expected:
            raise ValueError("Original denominator changed")
        if decode(factored, 3, definitions) != expected:
            raise ValueError("Original factor product changed")
    match = re.search(r"^def coordinateDenominators : List \(\(ℕ × ℕ\) × ℕ\) := \[([^\n]*)\]$",
                      batch_text, re.M)
    if match is None:
        raise ValueError("Missing original matrix reference list")
    actual = [(int(r), int(c), int(d)) for r, c, d in
              re.findall(r"\(\((\d+),(\d+)\),(\d+)\)", match[1])]
    if ",".join(f"(({r},{c}),{d})" for r, c, d in actual) != match[1]:
        raise ValueError("Unknown matrix reference syntax")
    expected = [(r, c, d) for r, c, d in group["nonzero_matrix_coordinate_denominator_indices"]
                if first <= d < last]
    if actual != expected:
        raise ValueError("Original matrix denominator assignment changed")
    return len(actual)


def main(manifest_path):
    manifest = json.loads(manifest_path.read_text())
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != manifest["source_sha256"]:
        raise ValueError("Manifest does not describe the current retained source")
    source = json.loads(raw)
    if source["variables"] != ["v", "N", "X3"]:
        raise ValueError("Wrong original variable order")
    factor_path = ROOT / manifest["factor_path"]
    batch_path = ROOT / manifest["module_path"]
    factor_text, batch_text = factor_path.read_text(), batch_path.read_text()
    count = audit(factor_text, batch_text, source, manifest)
    first = manifest["original_denominator_indices"][0]
    marker = re.search(rf"namespace D{first}\ndef original : Expr 3 := ", batch_text)
    # Negating an original denominator must be detected even when all indices
    # and factor-product fields remain exactly as exported.
    start = marker.end()
    end = batch_text.index("\n", start)
    mutation = batch_text[:start] + "(.mul (.int (-1)) " + batch_text[start:end] + ")" + batch_text[end:]
    try:
        audit(factor_text, mutation, source, manifest)
    except ValueError:
        pass
    else:
        raise AssertionError("Original denominator sign mutation was accepted")
    report = {"source_sha256": hashlib.sha256(raw).hexdigest(), "group": manifest["group"],
              "factor_module_sha256": hashlib.sha256(factor_path.read_bytes()).hexdigest(),
              "module_sha256": hashlib.sha256(batch_path.read_bytes()).hexdigest(),
              "original_denominator_indices": manifest["original_denominator_indices"],
              "primitive_factors_checked": len(source[manifest["group"]]["primitive_integer_factors"]),
              "original_denominators_and_products_checked": manifest["original_denominator_indices"][1]-first,
              "original_coordinate_references_checked": count,
              "original_sign_mutation_detected": True,
              "actual_matrix_transport_kernel_bound": False, "ann_all_proved": False}
    target = manifest_path.with_name(manifest_path.stem.replace("_export", "_readback") + ".json")
    target.write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", required=True, type=Path)
    main(parser.parse_args().manifest)
