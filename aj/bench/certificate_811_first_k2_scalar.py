#!/usr/bin/env python3
"""Bounded original first-k2 scalar leaves, with no source specialization.

Keep the six nonzero retained scalar identities, all nineteen original
fractions, their original common denominators and every preproduct guard.
The producer is untrusted; literal readback and Lean checking are separate.
"""
import argparse
import hashlib
import json
from pathlib import Path

from certificate_811_lean_quotient import chunk_circuit_declarations, degree, polynomial
from certificate_811_born23_scalar_specialization import mass

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "out/holonomic_source/parallel_811/fullincident_boundary13_quotient_portable.json"
SOURCE_SHA = "3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22"
RECIPE = ROOT / "out/holonomic_source/parallel_811/actual_integrated_first_k2_two_incident_recipe.json"
RECIPE_SHA = "8e2d19463e56c84cb7a4aa00b662050a220f70dfa496216bf86107667f58f8e1"
OUTPUT = ROOT / "lean/JonesRec/Ore/Check/Ann/A811FirstK2Scalar"
NAMESPACE = "JonesRec.Ore.Check.A811FirstK2Scalar"
INDICES = (0,1,2,3,22,23)
ORDER = (0,1,3,2)


def render(item, index, chunk_nodes=32):
    expected = ("FULLINCIDENT_K2_0", index) if index < 4 else ("FULLINCIDENT_K2_5", index-20)
    if (item["direction"], item["component"]) != expected:
        raise ValueError("Original first-k2 identity selection changed")
    original = item["original_rational_terms"]
    if len(original) != 19 or original != item["terms"]:
        raise ValueError("Original nineteen unscaled fractions required")
    if int(item["integer_clearing_scale"]) != 1 or any(int(x) != 1 for x in item["term_integer_scales"]):
        raise ValueError("Original integral unit scales required")
    guards = item["source_factor_denominator_original_guards"]
    all_polys = [item["denominator"], *item["cleared_integer_polynomials"], *guards]
    all_polys += [p for term in original for p in (term["numerator"],term["denominator"])]
    for p in all_polys:
        for exponent, _, denominator in p:
            if len(exponent) != 5 or exponent[4] or any(int(e) < 0 for e in exponent):
                raise ValueError("An original variable or exponent would be lost")
            if int(denominator) != 1:
                raise ValueError("Nonintegral original coefficient")
    declarations, names = [], {}
    def intern(p):
        literal = polynomial(p, ORDER)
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
    cd, cm = degree(item["denominator"],5), mass(item["denominator"])
    checks, budgets = [], []
    for t, c in zip(original,item["cleared_integer_polynomials"]):
        nd, dd, dc = degree(t["numerator"],5), degree(t["denominator"],5), degree(c,5)
        bound = max(max(nd[j]+cd[j],dc[j]+dd[j]) for j in ORDER)+1
        height = mass(t["numerator"])*cm+mass(c)*mass(t["denominator"])
        base = 1 << max(1,height.bit_length())
        checks.append(f"  · exact check_sound _ {bound} {base} [{base}] 0 (by decide) xs")
        budgets.append({"degree_guard":bound,"base":base})
    bound = max(max(degree(p,5)[j] for j in ORDER) for p in item["cleared_integer_polynomials"])+1
    base = 1 << max(1,sum(mass(p) for p in item["cleared_integer_polynomials"]).bit_length())
    zero = "(.int 0)"
    for p in reversed(cleared):
        zero = f"(.add {p} {zero})"
    name = item["direction"]+"_C"+str(item["component"])
    text = f"""import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.FinCases

/-! Original scalar law {index}, with every original variable retained.
Immutable portable source SHA256: {SOURCE_SHA}
Formal variable order: v, N, X2, X1; X3 is absent.
All nineteen original fractions, common and preproduct guards are literal.
No specialization, source transport or annihilation is asserted here. -/
namespace {NAMESPACE}.{name}
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000

{chr(10).join(declarations)}

def originalNumeratorCircuits : Fin 19 → Expr 4 := ![{', '.join(nums)}]
def originalDenominatorCircuits : Fin 19 → Expr 4 := ![{', '.join(dens)}]
def originalClearedCircuits : Fin 19 → Expr 4 := ![{', '.join(cleared)}]
def originalSourceFactorGuards : Fin {len(guards)} → Expr 4 := ![{', '.join(guard_names)}]
def originalCommon : Expr 4 := {common}
def zeroCircuit : Expr 4 := {zero}

theorem cross_zero {{K : Type*}} [CommRing K] (xs : Fin 4 → K) :
    ∀ i, eval xs (crossTerm (originalNumeratorCircuits i)
      (originalDenominatorCircuits i) originalCommon (originalClearedCircuits i)) = 0 := by
  intro i
  fin_cases i
{chr(10).join(checks)}

theorem cleared_sum_zero {{K : Type*}} [CommRing K] (xs : Fin 4 → K) :
    ∑ i, eval xs (originalClearedCircuits i) = 0 := by
  have h := check_sound zeroCircuit {bound} {base} [{base}] 0 (by decide) xs
  simpa [zeroCircuit,originalClearedCircuits,Fin.sum_univ_succ,eval] using h

theorem original_rational_algebra {{K : Type*}} [Field K] (xs : Fin 4 → K)
    (hden : ∀ i, eval xs (originalDenominatorCircuits i) ≠ 0)
    (hcommon : eval xs originalCommon ≠ 0) :
    ∑ i, eval xs (originalNumeratorCircuits i) / eval xs (originalDenominatorCircuits i) = 0 :=
  sum_eq_zero_of_cross xs originalNumeratorCircuits originalDenominatorCircuits
    originalClearedCircuits originalCommon hden hcommon (cross_zero xs) (cleared_sum_zero xs)

#print axioms cross_zero
#print axioms cleared_sum_zero
#print axioms original_rational_algebra
end {NAMESPACE}.{name}
"""
    text = chunk_circuit_declarations(text,chunk_nodes)
    return name, text, {"source_sha256":SOURCE_SHA,"recipe_sha256":RECIPE_SHA,"source_index":index,
        "namespace":NAMESPACE+"."+name,"formal_variable_order":["v","N","X2","X1"],
        "original_terms":19,"source_factor_guards":len(guards),"cross_budgets":budgets,
        "sum_budget":{"degree_guard":bound,"base":base},"kernel_build_passed":False,"ann_all_proved":False}


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--index",type=int,choices=INDICES,action="append")
    parser.add_argument("--output",type=Path,default=OUTPUT)
    args=parser.parse_args()
    raw=SOURCE.read_bytes()
    if hashlib.sha256(raw).hexdigest()!=SOURCE_SHA or hashlib.sha256(RECIPE.read_bytes()).hexdigest()!=RECIPE_SHA:
        raise ValueError("Immutable original source/recipe changed")
    source=json.loads(raw)
    if source["variables"] != ["v","N","X1","X2","X3"]:
        raise ValueError("Original variable order changed")
    records=[]
    args.output.mkdir(parents=True,exist_ok=True)
    for index in args.index or INDICES:
        name,text,record=render(source["identities"][index],index)
        path=args.output/(name+".lean")
        temporary=path.with_suffix(".lean.tmp")
        temporary.write_text(text)
        temporary.replace(path)
        record.update(path=str(path.relative_to(ROOT)),module_sha256=hashlib.sha256(text.encode()).hexdigest())
        records.append(record)
    manifest=args.output/"manifest.json"
    manifest.write_text(json.dumps(records,indent=2)+"\n")
    print(json.dumps({"manifest":str(manifest),"identities":len(records),"bytes":sum((ROOT/r['path']).stat().st_size for r in records)}))


if __name__=="__main__":
    main()
