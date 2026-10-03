#!/usr/bin/env python3
"""Retain the original eight M2 rows and bind them to the actual reduced recipe.

Exports bounded Lean row modules. This producer supplies literals, never an
annihilation or independent-source premise; kernel compilation is separate.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from certificate_lean_original_readback import mul

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
SOURCE = OUT / "actual_integrated_first_k2_lower_rank4_child_recipe.json"
SOURCE_SHA = "171a3f059a7f9171aea8e3654fcec69477f858adcd9b0578a478f6ae91170339"
NS = "JonesRec.Holonomic.FirstK2RemainingRows811"
MODULE_DIR = ROOT / "lean/JonesRec/Holonomic/FirstK2RemainingRows811"


def write_if_changed(path, text):
    if not path.exists() or path.read_text() != text:
        path.write_text(text)


def balanced(values, combine, zero):
    if not values:
        return zero
    if len(values) == 1:
        return values[0]
    middle = len(values) // 2
    return combine(balanced(values[:middle], combine, zero),
                   balanced(values[middle:], combine, zero))


def retained_polynomial(polynomial):
    result = {}
    for powers, numerator, denominator in polynomial:
        if len(powers) != 5 or powers[2] != 0:
            raise ValueError("Original M2 row still depends on the first index")
        coefficient = Fraction(int(numerator), int(denominator))
        if coefficient.denominator != 1:
            raise ValueError("Nonintegral original polynomial literal")
        key = tuple(powers[i] for i in (0, 1, 3, 4))
        result[key] = result.get(key, Fraction()) + coefficient
    return {key: value for key, value in result.items() if value}


def circuit(polynomial):
    terms = []
    for powers, numerator, denominator in polynomial:
        retained_polynomial([[powers, numerator, denominator]])
        factors = [f"(.int ({numerator}))"]
        factors += [f"(.pow (.var {i}) {powers[j]})"
                    for i, j in enumerate((0, 1, 3, 4)) if powers[j]]
        terms.append(balanced(factors, lambda a, b: f"(.mul {a} {b})", "(.int 1)"))
    return balanced(terms, lambda a, b: f"(.add {a} {b})", "(.int 0)")


def factor_expression(polynomial):
    primitive = retained_polynomial(polynomial)
    known = [({(0, 0, 0, 1): Fraction(1)}, "Z"),
             ({(0, 0, 1, 0): Fraction(1), (0, 2, 0, 0): Fraction(-1)}, "Y-N^2"),
             ({(0, 0, 0, 0): Fraction(-1), (2, 0, 1, 0): Fraction(1)}, "v^2*Y-1"),
             ({(0, 0, 0, 0): Fraction(-1), (4, 2, 1, 0): Fraction(1)}, "v^4*N^2*Y-1"),
             ({(0, 1, 0, 0): Fraction(1)}, "N"),
             ({(0, 0, 0, 0): Fraction(-1), (3, 2, 0, 0): Fraction(1)}, "v^3*N^2-1"),
             ({(0, 0, 0, 0): Fraction(1), (3, 2, 0, 0): Fraction(1)}, "v^3*N^2+1"),
             ({(1, 0, 0, 0): Fraction(1)}, "v")]
    for expected, expression in known:
        if primitive == expected:
            return expression
    raise ValueError("Unrecognized original denominator primitive")


def main():
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA:
        raise ValueError("The original M2 source recipe has changed")
    source = json.loads(data)
    entries = [{"numerator": [], "denominator": [[[0, 0, 0, 0, 0], "1", "1"]]}]
    factors = ["(1 : K)"]
    identities = {json.dumps(entries[0], sort_keys=True): 0}
    row_ids = []
    locations = []
    original_nonzero = 0
    for r, incident in enumerate(source["incident_records"]):
        if incident["original_incident_basis_index"] != (0, 5)[r]:
            raise ValueError("The original incident selector has changed")
        for t, row in enumerate(incident["original_M2_rows"]):
            if row["actual_source44_row"] != (0, 16)[r] + t:
                raise ValueError("The actual source44 row selector has changed")
            indices = [0] * 44
            for entry in row["original_M2_source44_sparse"]:
                column = entry["column"]
                if not 0 <= column < 44 or indices[column] != 0:
                    raise ValueError("Invalid original sparse column")
                fraction = entry["original_fraction"]
                key = json.dumps(fraction, sort_keys=True)
                recipe = entry["denominator_factors"]
                unit = Fraction(int(recipe["unit_numerator"]), int(recipe["unit_denominator"]))
                if unit not in (1, -1):
                    raise ValueError("Unexpected original denominator unit")
                product = {(0, 0, 0, 0): unit}
                expression = f"({int(unit)} : K)"
                for factor in recipe["factors"]:
                    primitive = retained_polynomial(factor["polynomial"])
                    expression += f"*({factor_expression(factor['polynomial'])})^{factor['multiplicity']}"
                    for _ in range(factor["multiplicity"]):
                        product = mul(product, primitive)
                if product != retained_polynomial(fraction["denominator"]):
                    raise ValueError("Original signed denominator factor recipe differs")
                if key not in identities:
                    identities[key] = len(entries)
                    entries.append(fraction)
                    factors.append(expression)
                indices[column] = identities[key]
                locations.append({"incident": r, "tail": t, "original_lifted52_row": row["original_lifted52_row"],
                                  "actual_source44_row": row["actual_source44_row"],
                                  "column": column, "literal_pair": identities[key]})
                original_nonzero += 1
            row_ids.append(indices)
    if len(row_ids) != 8 or original_nonzero != 90 or len(entries) != 40:
        raise ValueError("Incomplete original remaining-row inventory")
    MODULE_DIR.mkdir(parents=True, exist_ok=True)
    lines = ["import JonesRec.Recon.PolynomialCircuit", "import JonesRec.Holonomic.FirstK2RankFour811",
             "import JonesRec.Holonomic.SecondSourceDirectVolume811", "",
             f"namespace {NS}", "open Recon.PolynomialCircuit",
             "open scoped Matrix BigOperators", "noncomputable section",
             "variable {K : Type*} [Field K]", "set_option maxHeartbeats 3000000",
             "set_option maxRecDepth 100000"]
    for i, fraction in enumerate(entries):
        lines += [f"def originalNumerator{i} : Expr 4 := {circuit(fraction['numerator'])}",
                  f"def originalDenominator{i} : Expr 4 := {circuit(fraction['denominator'])}"]
    for name in ("Numerator", "Denominator"):
        lines += [f"def original{name} (i : Fin 40) : Expr 4 :=",
                  "  ![" + ",".join(f"original{name}{i}" for i in range(40)) + "] i"]
    lines += ["def factorDenominator (v N Y Z : K) (i : Fin 40) : K :=",
              "  ![" + ",\n    ".join(factors) + "] i",
              "theorem denominator_binding (v N Y Z : K) (i : Fin 40) :",
              "    eval ![v,N,Y,Z] (originalDenominator i)=factorDenominator v N Y Z i := by",
              "  fin_cases i <;>",
              "    simp [originalDenominator,factorDenominator,eval," +
              ",".join(f"originalDenominator{i}" for i in range(40)) + "] <;> ring",
              "#print axioms denominator_binding",
              "def originalValue (v N Y Z : K) (i : Fin 40) : K :=",
              "  eval ![v,N,Y,Z] (originalNumerator i)/eval ![v,N,Y,Z] (originalDenominator i)"]
    for r in range(2):
        for t in range(4):
            lines += [f"def rowIds{r}{t} : Fin 44 → Fin 40 := ![" + ",".join(map(str, row_ids[4*r+t])) + "]"]
    lines += ["def originalRowIds (r : Fin 2) (t : Fin 4) : Fin 44 → Fin 40 :=",
              "  (![![rowIds00,rowIds01,rowIds02,rowIds03],![rowIds10,rowIds11,rowIds12,rowIds13]] r) t",
              "def originalRemaining (v N Y Z : K) (r : Fin 2) (t : Fin 4) (c : Fin 44) : K :=",
              "  originalValue v N Y Z (originalRowIds r t c)",
              "def targetEntry (v N Y Z : K) (r : Fin 2) (t : Fin 4) (c : Fin 44) : K :=",
              "  let jd : Fin 11 × Fin 4 := finProdFinEquiv.symm c",
              "  FirstK2RankFour811.reducedCoefficients v N Y r jd.1*",
              "    SecondSourceDirectVolume811.tailNodeMatrix (ThirdSourceIndex811.nodeFlat v N Z Y) t jd.2",
              "theorem split_color3 (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y) :",
              "    v^3*N^2-1 ≠ 0 ∧ v^3*N^2+1 ≠ 0 := by",
              "  apply mul_ne_zero_iff.mp",
              "  convert h.color3 using 1 <;> ring",
              "#print axioms split_color3", "end", f"end {NS}"]
    write_if_changed(MODULE_DIR / "Definitions.lean", "\n".join(lines) + "\n")
    modules = []
    for r in range(2):
        for t in range(4):
            name = f"R{r}T{t}"
            lines = [f"import {NS}.Definitions", "", f"namespace {NS}.{name}",
                     "open Recon.PolynomialCircuit", "open scoped Matrix BigOperators", "noncomputable section",
                     "variable {K : Type*} [Field K]", "set_option maxHeartbeats 3000000", "set_option maxRecDepth 100000",
                     "theorem original_binding (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y)",
                     "    (hZ : Z ≠ 0) (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 44) :",
                     f"    originalRemaining v N Y Z {r} {t} c=targetEntry v N Y Z {r} {t} c := by",
                     "  have hminus := (split_color3 v N Y h).1", "  have hplus := (split_color3 v N Y h).2",
                     "  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring", "  fin_cases c"]
            for column, index in enumerate(row_ids[4*r+t]):
                j, d = divmod(column, 4)
                a, b = divmod(t, 2)
                ca, cb = divmod(d, 2)
                if a > ca:
                    node = "0"
                elif a == ca == 0:
                    node = "(-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))"
                elif a == 0 and ca == 1:
                    node = "((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))"
                else:
                    node = "((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))"
                mask = int(b == cb)
                lines += [f"  · change originalValue v N Y Z {index}=FirstK2RankFour811.reducedCoefficients v N Y {r} {j}*({node}*{mask})",
                          "    unfold originalValue", f"    rw [denominator_binding v N Y Z {index}]",
                          "    simp [originalNumerator,factorDenominator,eval," + f"originalNumerator{index}," +
                          "FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]"]
                if index == 0:
                    continue
                needed = [j] if r == 0 and j < 10 else {4: [10], 6: [11], 7: [12, 14], 9: [13, 14], 10: [14]}.get(j, [])
                if not needed:
                    raise ValueError("Nonzero original entry lacks an actual reduced coefficient")
                definitions = [f"FirstK2CoefficientRecipes811.{kind}{i}" for i in needed
                               for kind in ("coefficient", "numerator", "denominator_binding", "factorDenominator")]
                lines += ["    all_goals simp only [" + ",".join(definitions) + "]"]
                if r == 0 and t < 2:
                    # Retain the two already checked, unchanged pilot leaves.
                    lines += ["    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,",
                              "      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])",
                              "    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]"]
                else:
                    if r == 1 and j in (7, 9, 10):
                        lines += ["    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,",
                                  "      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]"]
                    # field_simp's additive atoms can reorder products. Prove
                    # exactly those nonzero atoms by commutative normalization,
                    # retaining the original guards and signed denominator.
                    lines += ["    all_goals field_simp (discharger := first", "      | field_simp_discharge"]
                    lines += [f"      | exact {guard}" for guard in ("h.v_ne", "h.N_ne", "h.x3_ne", "hZ")]
                    lines += [f"      | simpa only [mul_comm,mul_left_comm,mul_assoc] using {guard}"
                              for guard in ("h.quantum", "h.color3", "h.self", "h.mixed", "h.interior", "hY", "hQ", "hT", "hminus", "hplus")]
                    lines[-1] += ")"
                lines += ["    all_goals ring"]
            lines += ["#print axioms original_binding", "end", f"end {NS}.{name}"]
            path = MODULE_DIR / f"{name}.lean"
            write_if_changed(path, "\n".join(lines) + "\n")
            modules.append({"module": f"{NS}.{name}", "path": str(path.relative_to(ROOT)),
                            "sha256": hashlib.sha256(path.read_bytes()).hexdigest()})
    lines = ["import " + module["module"] for module in modules]
    lines += ["", f"namespace {NS}", "noncomputable section", "variable {K : Type*} [Field K]",
              "theorem original_remaining_binding (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y)",
              "    (hZ : Z ≠ 0) (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0)",
              "    (r : Fin 2) (t : Fin 4) (c : Fin 44) :",
              "    originalRemaining v N Y Z r t c=targetEntry v N Y Z r t c := by", "  fin_cases r <;> fin_cases t"]
    for r in range(2):
        for t in range(4):
            lines += [f"  · exact R{r}T{t}.original_binding v N Y Z h hZ hQ hT c"]
    lines += ["#print axioms original_remaining_binding", "end", f"end {NS}"]
    aggregate = ROOT / "lean/JonesRec/Holonomic/FirstK2RemainingRows811.lean"
    write_if_changed(aggregate, "\n".join(lines) + "\n")
    report = {"schema": "first_k2_remaining_original_rows_export_v1", "source_sha256": SOURCE_SHA,
              "retained_variables": ["v", "N", "X2", "X3"], "original_nonzero_entries": original_nonzero,
              "original_coordinates": 352, "original_unique_fraction_pairs": len(entries)-1,
              "signed_denominator_recipes_exact": True, "original_locations": locations, "row_ids": row_ids,
              "definitions_sha256": hashlib.sha256((MODULE_DIR/'Definitions.lean').read_bytes()).hexdigest(),
              "modules": modules, "aggregate_sha256": hashlib.sha256(aggregate.read_bytes()).hexdigest(),
              "kernel_checked": False, "actual_source44_transport_complete": False, "ann_all_proved": False}
    target = OUT / "first_k2_remaining_original_rows_export.json"
    temporary = target.with_suffix(".json.tmp")
    temporary.write_text(json.dumps(report, indent=2) + "\n")
    temporary.replace(target)
    print(json.dumps({"bounded_row_modules": len(modules), "original_coordinates": 352,
                      "original_nonzero_entries": original_nonzero, "unique_original_fraction_pairs": len(entries)-1,
                      "kernel_checked": False}))


if __name__ == "__main__":
    main()
