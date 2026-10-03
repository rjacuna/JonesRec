#!/usr/bin/env python3
"""Export original first-axis scalar laws with the source-required X2=1.

Every retained polynomial is a literal four-variable circuit. Only the proved
substitution is used for the three-variable packed kernel check. No source
fraction is cancelled, and the original preproduct guards are retained.
"""
import argparse
import hashlib
import json
from pathlib import Path

from certificate_811_lean_quotient import (
    chunk_circuit_declarations, degree, polynomial,
)

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "aj/bench/fixtures/8_11_born23_original_scalar_source.json"
OUTPUT = ROOT / "lean/JonesRec/Ore/Check/Ann/A811Born23Scalar"
NAMESPACE = "JonesRec.Ore.Check.A811Born23Scalar"


def mass(encoded):
    if any(int(d) != 1 for _, _, d in encoded):
        raise ValueError("Nonintegral circuit coefficient")
    return sum(abs(int(a)) for _, a, _ in encoded)


def budget(encoded):
    return max(degree(encoded, 5)[:3], default=0) + 1


def export(source, index, output, chunk_nodes=32):
    if source["schema"] != "JonesRec.born23.scalar.original.snapshot.v1":
        raise ValueError("Unsupported immutable source subset")
    if source["variables"] != ["v", "N", "X1", "X2", "X3"]:
        raise ValueError("Unexpected original variable order")
    item = source["identities"][str(index)]
    if item["component"] not in (1, 3) or item["direction"] not in (
            "FULLINCIDENT_N_2", "FULLINCIDENT_N_8", "FULLINCIDENT_N_11"):
        raise ValueError("Only selected actual joint-born color laws are allowed")
    original = item["original_rational_terms"]
    if len(original) != 19 or original != item["terms"]:
        raise ValueError("Original terms must be the unscaled nineteen fractions")
    if int(item["integer_clearing_scale"]) != 1 or any(
            int(n) != 1 for n in item["term_integer_scales"]):
        raise ValueError("This export requires original integral unit scales")
    guards = item["source_factor_denominator_original_guards"]
    encoded = [item["denominator"], *item["cleared_integer_polynomials"], *guards]
    encoded += [p for term in original for p in (term["numerator"], term["denominator"])]
    for p in encoded:
        for exponent, _, denominator in p:
            if len(exponent) != 5 or exponent[4] or any(int(e) < 0 for e in exponent):
                raise ValueError("Unexpected source variables or Laurent exponents")
            if int(denominator) != 1:
                raise ValueError("Nonintegral source coefficient")

    declarations, names = [], {}

    def intern(p):
        literal = polynomial(p, [0, 1, 2, 3])
        if literal not in names:
            name = f"p{len(names)}"
            names[literal] = name
            declarations.append(f"def {name} : Expr 4 := {literal}")
        return names[literal]

    common = intern(item["denominator"])
    nums = [intern(t["numerator"]) for t in original]
    dens = [intern(t["denominator"]) for t in original]
    cleared = [intern(p) for p in item["cleared_integer_polynomials"]]
    guard_names = [intern(p) for p in guards]
    cross_proofs, cross_budgets = [], []
    cd = degree(item["denominator"], 5)
    cm = mass(item["denominator"])
    for term, c in zip(original, item["cleared_integer_polynomials"]):
        # The guard bounds the expression before any coefficient cancellation.
        nd = degree(term["numerator"], 5)
        dd = degree(term["denominator"], 5)
        cdegree = degree(c, 5)
        limit = max(max(nd[j] + cd[j], cdegree[j] + dd[j]) for j in range(3)) + 1
        height = mass(term["numerator"]) * cm + mass(c) * mass(term["denominator"])
        base = 1 << max(1, height.bit_length())
        cross_proofs.append(f"  · exact check_sound _ {limit} {base} [{base}] 0 (by decide) xs")
        cross_budgets.append({"degree_guard": limit, "base": base})
    sum_limit = max(budget(p) for p in item["cleared_integer_polynomials"])
    sum_mass = sum(mass(p) for p in item["cleared_integer_polynomials"])
    sum_base = 1 << max(1, sum_mass.bit_length())
    zero = "(.int 0)"
    for p in reversed(cleared):
        zero = f"(.add (substitute sigma {p}) {zero})"
    name = item["direction"] + "_C" + str(item["component"])
    raw = SOURCE.read_bytes()
    snapshot_digest = hashlib.sha256(raw).hexdigest()
    digest = source["original_source_sha256"]
    text = f"""import JonesRec.Recon.PolynomialCircuitSubstitution
import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.FinCases

/-! Original scalar law {index}, with the source identity X2=1.
Immutable portable source SHA256: {digest}
Original variable order: v, N, X1, X2; X3 is absent.
All nineteen original fractions and preproduct guards are retained.
This module proves scalar algebra, not sequence annihilation. -/
namespace {NAMESPACE}.{name}
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

{chr(10).join(declarations)}

def originalNumeratorCircuits : Fin 19 → Expr 4 := ![{', '.join(nums)}]
def originalDenominatorCircuits : Fin 19 → Expr 4 := ![{', '.join(dens)}]
def originalClearedCircuits : Fin 19 → Expr 4 := ![{', '.join(cleared)}]
def originalSourceFactorGuards : Fin {len(guards)} → Expr 4 := ![{', '.join(guard_names)}]
def originalCommon : Expr 4 := {common}
def sigma : Fin 4 → Expr 3 := ![.var 0, .var 1, .var 2, .int 1]
def atOne {{K : Type*}} [CommRing K] (xs : Fin 3 → K) : Fin 4 → K :=
  ![xs 0, xs 1, xs 2, 1]
def numerators : Fin 19 → Expr 3 := fun i => substitute sigma (originalNumeratorCircuits i)
def denominators : Fin 19 → Expr 3 := fun i => substitute sigma (originalDenominatorCircuits i)
def cleared : Fin 19 → Expr 3 := fun i => substitute sigma (originalClearedCircuits i)
def common : Expr 3 := substitute sigma originalCommon
def zeroCircuit : Expr 3 := {zero}

theorem substitution_binding {{K : Type*}} [CommRing K] (xs : Fin 3 → K) (e : Expr 4) :
    eval xs (substitute sigma e) = eval (atOne xs) e := by
  rw [eval_substitute]
  congr 1
  funext i
  fin_cases i <;> simp [sigma, atOne, eval]

theorem cross_zero {{K : Type*}} [CommRing K] (xs : Fin 3 → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
{chr(10).join(cross_proofs)}

theorem cleared_sum_zero {{K : Type*}} [CommRing K] (xs : Fin 3 → K) :
    ∑ i, eval xs (cleared i) = 0 := by
  have h := check_sound zeroCircuit {sum_limit} {sum_base} [{sum_base}] 0 (by decide) xs
  simpa [zeroCircuit, cleared, originalClearedCircuits,
    Fin.sum_univ_succ, eval] using h

theorem original_rational_algebra_at_one {{K : Type*}} [Field K] (xs : Fin 3 → K)
    (hden : ∀ i, eval (atOne xs) (originalDenominatorCircuits i) ≠ 0)
    (hcommon : eval (atOne xs) originalCommon ≠ 0) :
    ∑ i, eval (atOne xs) (originalNumeratorCircuits i) /
      eval (atOne xs) (originalDenominatorCircuits i) = 0 := by
  have hd (i : Fin 19) : eval xs (denominators i) ≠ 0 := by
    simpa only [denominators, substitution_binding] using hden i
  have hc : eval xs common ≠ 0 := by
    simpa only [common, substitution_binding] using hcommon
  have h := sum_eq_zero_of_cross xs numerators denominators cleared common hd hc
    (cross_zero xs) (cleared_sum_zero xs)
  simpa only [numerators, denominators, substitution_binding] using h

#print axioms substitution_binding
#print axioms cross_zero
#print axioms cleared_sum_zero
#print axioms original_rational_algebra_at_one
end {NAMESPACE}.{name}
"""
    text = chunk_circuit_declarations(text, chunk_nodes)
    output.mkdir(parents=True, exist_ok=True)
    target = output / f"{name}.lean"
    target.write_text(text)
    portable_path = str(target.relative_to(ROOT)) if target.is_relative_to(ROOT) else str(target)
    return {"source_sha256": digest, "snapshot_sha256": snapshot_digest,
            "source_index": index, "path": portable_path,
            "module_sha256": hashlib.sha256(text.encode()).hexdigest(),
            "namespace": f"{NAMESPACE}.{name}", "original_terms": 19,
            "source_factor_guards": len(guards), "cross_budgets": cross_budgets,
            "sum_budget": {"degree_guard": sum_limit, "base": sum_base},
            "kernel_build_passed": False, "ann_all_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index", type=int, choices=(61, 63, 85, 87, 97, 99), action="append")
    parser.add_argument("--output", type=Path, default=OUTPUT)
    args = parser.parse_args()
    artifact = json.loads(SOURCE.read_text())
    results = [export(artifact, i, args.output) for i in (args.index or [61, 63, 85, 87, 97, 99])]
    report = args.output / "manifest.json"
    report.write_text(json.dumps(results, indent=2) + "\n")
    print(report)


if __name__ == "__main__":
    main()
