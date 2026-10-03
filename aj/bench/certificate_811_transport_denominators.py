#!/usr/bin/env python3
"""Export bounded kernel checks of original third index/color denominators.

Each batch keeps the original denominator indices and matrix references.
It proves only factor products and their natural-domain nonvanishing; the
actual matrix transport identities and annihilation remain separate work.
"""
import argparse
import hashlib
import json
from pathlib import Path

from certificate_811_third_guard_factors import canonical, emit
from certificate_811_third_guard_readback import polynomial
from certificate_lean_original_readback import decode

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
SOURCE = OUT / "actual_integrated_third_denominator_products_char0.json"
SOURCE_SHA256 = "06369159567084fe53947536bd8e95fa206c4c0eb08dd9482de775f49c8989ce"
CONFIG = {
    "index": ("third_index174", "ThirdIndex", 14, 784, 2913, "0<=k3<n",
              "ThirdSourceGuard811.TransportRegular", "ThirdSourceGuard811.transport_regular_at", "<"),
    "color": ("color174", "ThirdColor", 21, 2873, 5655, "0<=k3<=n",
              "ThirdColorGuard811.Regular", "ThirdColorGuard811.regular_at", "≤"),
}


def guard_forms(mode):
    forms = {"N_ne": "N", "v_ne": "v", "frame": "2*X-1",
             "colorPlus": "v*N+1", "colorMinus": "v*N-1",
             "color2Plus": "v^2*N+1", "color2Minus": "v^2*N-1",
             "oddPlus": "v^3*N^2+1", "oddMinus": "v^3*N^2-1",
             "mixed": "v^4*N^2*X-1", "extra": "v^4*N^2-v^2+1",
             "extra2": "v^4*N^4-v^2*N^2-N^2+1"}
    if mode == "index":
        forms.update(endpoint="X-N^2", self="v^2*X-1")
    else:
        forms.update(X_ne="X", quantumPlus="v+1", quantumMinus="v-1",
                     color3Plus="v^3*N+1", color3Minus="v^3*N-1",
                     evenPlus="v^4*N^2+1", odd5Plus="v^5*N^2+1",
                     odd5Minus="v^5*N^2-1", forward="X-v^4*N^2")
    result = {}
    for field, expression in forms.items():
        terms = polynomial(expression)
        for sign in (1, -1):
            key = tuple(sorted((e, int(c)*sign) for e, c in terms.items()))
            if key in result:
                raise ValueError("Ambiguous primitive factor guard")
            result[key] = (field, sign)
    return result


def write_stable(path, text):
    if not path.exists() or path.read_text() != text:
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(text)


def profile(mode):
    """Estimate the bit lengths of the bounded separating evaluations.

    This does not evaluate a packed circuit or claim a kernel result.  It
    selects a representative expensive batch before launching a full sweep.
    """
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("Original denominator source changed; do not overwrite checked proof files")
    document = json.loads(raw)
    key = CONFIG[mode][0]
    group = document[key]
    factors = [canonical(x["literal_terms"]) for x in group["primitive_integer_factors"]]
    masses = [sum(abs(c) for _, c in terms) for terms in factors]
    degrees = [[max(e[j] for e, _ in terms) for j in range(3)] for terms in factors]
    costs = []
    for i, record in enumerate(group["unique_original_denominators"]):
        terms = canonical(record["literal_original_denominator_terms"])
        unit, divisor = map(int, record["rational_unit"])
        if divisor != 1 or abs(unit) != 1:
            raise ValueError("Nonunit original denominator scale")
        degree, mass = [0, 0, 0], 1
        for factor, exponent in record["primitive_integer_factor_multiplicities"]:
            degree = [a+exponent*b for a, b in zip(degree, degrees[factor])]
            mass *= masses[factor]**exponent
        limit = max(degree + [max(e[j] for e, _ in terms) for j in range(3)]) + 1
        base_bits = max(1, (mass+sum(abs(c) for _, c in terms)).bit_length()) + 1
        costs.append({"original_denominator_index": i, "terms": len(terms),
                      "degree_guard": limit, "base_bits": base_bits,
                      "estimated_packed_bits": base_bits*sum(d*(limit+1)**j for j, d in enumerate(degree))})
    report = {"source_sha256": hashlib.sha256(raw).hexdigest(), "group": key,
              "denominator_count": len(costs), "literal_terms": sum(c["terms"] for c in costs),
              "largest_estimates": sorted(costs, key=lambda c: c["estimated_packed_bits"], reverse=True)[:10],
              "kernel_build_passed": False, "ann_all_proved": False}
    (OUT / f"{mode}_denominator_profile.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps(report))


def export(mode, batch, batch_size):
    if batch < 0 or batch_size < 1:
        raise ValueError("Nonnegative batch and positive batch size required")
    raw = SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest() != SOURCE_SHA256:
        raise ValueError("Original denominator source changed; do not overwrite checked proof files")
    document = json.loads(raw)
    if document["variables"] != ["v", "N", "X3"]:
        raise ValueError("Wrong retained variable order")
    key, prefix, factor_count, denominator_count, coordinate_count, scope, regular, actual, relation = CONFIG[mode]
    group = document[key]
    factors = group["primitive_integer_factors"]
    denominators = group["unique_original_denominators"]
    coordinates = group["nonzero_matrix_coordinate_denominator_indices"]
    if (len(factors), len(denominators), len(coordinates), group["scope"]) != (
            factor_count, denominator_count, coordinate_count, scope):
        raise ValueError("Incomplete original transport inventory or wrong domain")
    seen_coordinates = set()
    for row, col, den in coordinates:
        if any(type(x) is not int for x in (row, col, den)) or not (
                0 <= row < 174 and 0 <= col < 174 and 0 <= den < denominator_count):
            raise ValueError("Invalid original matrix coordinate reference")
        if (row, col) in seen_coordinates:
            raise ValueError("Repeated original matrix coordinate")
        seen_coordinates.add((row, col))

    guard_map = guard_forms(mode)
    namespace = f"JonesRec.Holonomic.{prefix}DenominatorFactors811"
    factor_file = ROOT / f"lean/JonesRec/Holonomic/{prefix}DenominatorFactors811.lean"
    imports = ["import JonesRec.Holonomic.ThirdColorGuard811",
               "import JonesRec.Recon.PackedModularCircuit"]
    options = ["set_option maxRecDepth 100000", "set_option maxHeartbeats 2000000",
               "set_option exponentiation.threshold 100000000"]
    lines = imports + [f"/-! Original{factor_count} primitive factors from {key}.",
                      f"Source SHA256: {hashlib.sha256(raw).hexdigest()} -/",
                      f"namespace {namespace}", "open Recon.PolynomialCircuit",
                      "noncomputable section", "variable {K : Type*} [Field K]"] + options
    definitions, masses, degrees = {}, {}, {}
    for i, factor in enumerate(factors):
        if factor["index"] != i:
            raise ValueError("Unordered original primitive factors")
        terms = canonical(factor["literal_terms"])
        if terms not in guard_map:
            raise ValueError("Primitive factor has no exact domain guard")
        field, sign = guard_map[terms]
        definitions[f"P{i}"] = emit(terms)
        masses[i] = sum(abs(c) for _, c in terms)
        degrees[i] = [max(e[j] for e, _ in terms) for j in range(3)]
        proof = f"h.{field}" if sign == 1 else f"neg_ne_zero.mpr h.{field}"
        lines += [f"def P{i} : Expr 3 := {definitions[f'P{i}']}",
                  f"theorem P{i}_ne (v N X : K) (h : {regular} v N X) :",
                  f"    eval ![v,N,X] P{i} ≠ 0 := by",
                  f"  convert {proof} using 1", f"  all_goals simp [P{i},eval]",
                  "  all_goals ring", f"#print axioms P{i}_ne"]
    lines += ["end", f"end {namespace}"]
    write_stable(factor_file, "\n".join(lines) + "\n")

    first = batch*batch_size
    if first >= denominator_count:
        raise ValueError("Batch outside the retained denominator inventory")
    last = min(first+batch_size, denominator_count)
    selected = set(range(first, last))
    batch_namespace = f"JonesRec.Holonomic.{prefix}Denominators811.B{batch}"
    batch_file = ROOT / f"lean/JonesRec/Holonomic/{prefix}Denominators811/B{batch}.lean"
    lines = [f"import {namespace}", f"/-! Original denominators {first}..{last-1}, before any cancellation.",
             f"Source SHA256: {hashlib.sha256(raw).hexdigest()} -/", f"namespace {batch_namespace}",
             f"open Recon.PolynomialCircuit {prefix}DenominatorFactors811",
             "noncomputable section", "variable {K : Type*} [Field K]"] + options
    checks = []
    for i in range(first, last):
        record = denominators[i]
        terms = canonical(record["literal_original_denominator_terms"])
        unit, divisor = map(int, record["rational_unit"])
        if divisor != 1 or abs(unit) != 1:
            raise ValueError("Only signed unit-one transport batches supported; unit was not discarded")
        product = f"(.int ({unit}))"
        field_product = f"({unit} : K)"
        proof = "one_ne_zero" if unit == 1 else "(neg_ne_zero.mpr one_ne_zero)"
        degree, mass, seen = [0, 0, 0], 1, set()
        for factor, exponent in record["primitive_integer_factor_multiplicities"]:
            if type(factor) is not int or type(exponent) is not int or not (
                    0 <= factor < factor_count and exponent > 0) or factor in seen:
                raise ValueError("Invalid primitive factor multiplicity")
            seen.add(factor)
            product = f"(.mul {product} (.pow P{factor} {exponent}))"
            field_product = f"({field_product}*(eval ![v,N,X] P{factor})^{exponent})"
            proof = f"(mul_ne_zero {proof} (pow_ne_zero {exponent} (P{factor}_ne v N X h)))"
            degree = [a+exponent*b for a, b in zip(degree, degrees[factor])]
            mass *= masses[factor]**exponent
        original = emit(terms)
        if decode(original, 3) != decode(product, 3, definitions):
            raise ArithmeticError("Original denominator factor product mismatch")
        limit = max(degree + [max(e[j] for e, _ in terms) for j in range(3)]) + 1
        total_mass = mass + sum(abs(c) for _, c in terms)
        base = 1 << max(1, total_mass.bit_length())
        lines += [f"namespace D{i}", f"def original : Expr 3 := {original}",
                  f"def factored : Expr 3 := {product}",
                  "def crossCircuit : Expr 3 := .add original (.mul (.int (-1)) factored)",
                  "theorem factor_binding (v N X : K) :",
                  "    eval ![v,N,X] original=eval ![v,N,X] factored := by",
                  "  apply sub_eq_zero.mp",
                  f"  have hc := check_sound crossCircuit {limit} {base} [{base}] 0 (by decide) ![v,N,X]",
                  "  simpa only [crossCircuit,eval,Int.cast_neg,Int.cast_one,neg_one_mul,sub_eq_add_neg] using hc",
                  f"theorem denominator_ne (v N X : K) (h : {regular} v N X) :",
                  "    eval ![v,N,X] original ≠ 0 := by", "  rw [factor_binding]",
                  f"  have hn : {field_product} ≠ 0 := {proof}",
                  "  simpa only [factored,eval,Int.cast_neg,Int.cast_one] using hn",
                  "theorem actual_denominator_ne [Algebra ℚ K] (v : K) (hv : Transcendental ℚ v)",
                  f"    (n k : ℕ) (hk : k {relation} n) :",
                  "    eval ![v,v^n,v^(2*k)] original ≠ 0 :=",
                  f"  denominator_ne _ _ _ ({actual} v hv n k hk)",
                  "#print axioms factor_binding", "#print axioms denominator_ne",
                  "#print axioms actual_denominator_ne", f"end D{i}"]
        packed_degree = sum(d*(limit+1)**j for j, d in enumerate(degree))
        checks.append({"original_denominator_index": i, "degree_guard": limit, "base": base,
                       "estimated_packed_bits": base.bit_length()*packed_degree})
    refs = [(r, c, d) for r, c, d in coordinates if d in selected]
    literal = ",".join(f"(({r},{c}),{d})" for r, c, d in refs)
    lines += [f"def coordinateDenominators : List ((ℕ × ℕ) × ℕ) := [{literal}]",
              "theorem coordinate_checks : coordinateDenominators.all (fun x =>",
              f"    decide (x.1.1<174 ∧ x.1.2<174 ∧ {first}≤x.2 ∧ x.2<{last}))=true := by decide",
              "#print axioms coordinate_checks", "end", f"end {batch_namespace}"]
    write_stable(batch_file, "\n".join(lines) + "\n")
    report = {"source_sha256": hashlib.sha256(raw).hexdigest(), "group": key, "scope": scope,
              "factor_module": namespace, "factor_path": str(factor_file.relative_to(ROOT)),
              "factor_module_sha256": hashlib.sha256(factor_file.read_bytes()).hexdigest(),
              "module": batch_namespace, "module_path": str(batch_file.relative_to(ROOT)),
              "module_sha256": hashlib.sha256(batch_file.read_bytes()).hexdigest(),
              "batch": batch, "batch_size": batch_size, "original_denominator_indices": [first, last],
              "coordinate_references": len(refs), "checks": checks,
              "kernel_build_passed": False, "actual_matrix_transport_kernel_bound": False,
              "ann_all_proved": False}
    (OUT / f"{mode}_denominator_batch{batch}_export.json").write_text(json.dumps(report, indent=2) + "\n")
    print(json.dumps({k: v for k, v in report.items() if k != "checks"}))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--group", choices=CONFIG, required=True)
    parser.add_argument("--batch", type=int, default=0)
    parser.add_argument("--batch-size", type=int, default=16)
    parser.add_argument("--profile-only", action="store_true")
    args = parser.parse_args()
    if args.profile_only:
        profile(args.group)
    else:
        export(args.group, args.batch, args.batch_size)
