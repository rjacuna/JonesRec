#!/usr/bin/env python3
"""Export original born3 K2 literals and bounded actual-source comparisons.

The original eleven-state matrix is compared with the independently proved
source44 endpoint law. No annihilation or independent-source law is assumed.
"""
from fractions import Fraction
import hashlib
import json
from pathlib import Path

from certificate_lean_original_readback import mul

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
SOURCE = OUT / "actual_integrated_born3_second_source_recipe.json"
SOURCE_SHA = "0245915ef425b6e13762a2ee9f0e4b8bc2bea3495f01d03ea052f450eb514f19"
MOMENT_SOURCE = OUT / "actual_integrated_born3_color55_char0_recipe.json"
MOMENT_SHA = "03564a1730675c26aec216eb710458bb78ec880d5e2cab0044305f34ff2651e3"
NS = "JonesRec.Holonomic.Born3SecondBinding811"
MODULE_DIR = ROOT / "lean/JonesRec/Holonomic/Born3SecondBinding811"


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
        if len(powers) != 4 or powers[3] != 0:
            raise ValueError("Original born3 matrix depends on its endpoint index")
        coefficient = Fraction(int(numerator), int(denominator))
        if coefficient.denominator != 1:
            raise ValueError("Nonintegral original polynomial literal")
        key = tuple(powers[:3])
        result[key] = result.get(key, Fraction()) + coefficient
    return {key: value for key, value in result.items() if value}


def circuit(polynomial):
    terms = []
    for powers, numerator, denominator in polynomial:
        retained_polynomial([[powers, numerator, denominator]])
        factors = [f"(.int ({numerator}))"]
        factors += [f"(.pow (.var {i}) {powers[i]})" for i in range(3) if powers[i]]
        terms.append(balanced(factors, lambda a, b: f"(.mul {a} {b})", "(.int 1)"))
    return balanced(terms, lambda a, b: f"(.add {a} {b})", "(.int 0)")


def factor_expression(polynomial):
    primitive = retained_polynomial(polynomial)
    known = [({(0, 1, 0): Fraction(1)}, "N"),
             ({(0, 0, 1): Fraction(1), (0, 2, 0): Fraction(-1)}, "Y-N^2"),
             ({(0, 0, 0): Fraction(-1), (2, 0, 1): Fraction(1)}, "v^2*Y-1"),
             ({(0, 0, 0): Fraction(-1), (3, 2, 0): Fraction(1)}, "v^3*N^2-1"),
             ({(0, 0, 0): Fraction(1), (3, 2, 0): Fraction(1)}, "v^3*N^2+1"),
             ({(1, 0, 0): Fraction(1)}, "v")]
    for expected, expression in known:
        if primitive == expected:
            return expression
    raise ValueError("Unrecognized original born3 denominator primitive")


def main():
    data = SOURCE.read_bytes()
    if hashlib.sha256(data).hexdigest() != SOURCE_SHA:
        raise ValueError("The original born3 strict-K2 source recipe changed")
    source = json.loads(data)
    if source["original_born3_affine16_to_invariant11"] != [0,1,2,4,5,6,7,8,10,11,15]:
        raise ValueError("The original born3 affine selector changed")
    zero = {"numerator": [], "denominator": [[[0,0,0,0],"1","1"]]}
    entries = [zero]
    factors = ["(1 : K)"]
    identities = {json.dumps(zero, sort_keys=True): 0}
    row_ids = [[0]*11 for _ in range(11)]
    pointers = []
    for entry in source["original_born3_strict_k2_connection11_sparse"]:
        row, column = entry["row"], entry["column"]
        if not 0 <= row < 11 or not 0 <= column < 11 or row_ids[row][column]:
            raise ValueError("Invalid original born3 sparse coordinate")
        fraction = entry["original_fraction"]
        key = json.dumps(fraction, sort_keys=True)
        recipe = entry["denominator_factor_recipe"]
        unit = Fraction(int(recipe["unit_numerator"]), int(recipe["unit_denominator"]))
        if unit not in (1,-1):
            raise ValueError("Unexpected original denominator unit")
        product = {(0,0,0): unit}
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
        row_ids[row][column] = identities[key]
        pointers.append({"row": row,"column": column,"literal_pair": identities[key]})
    if len(pointers) != 33 or len(entries) != 21:
        raise ValueError("Incomplete original born3 matrix inventory")
    moment_data = MOMENT_SOURCE.read_bytes()
    if hashlib.sha256(moment_data).hexdigest() != MOMENT_SHA:
        raise ValueError("The original born3 moment recipe changed")
    moment_source = json.loads(moment_data)
    moment_entries = {(entry['row'],entry['column']):entry for entry in
                      moment_source['source']['original_remaining_index11_sparse']}
    if set(moment_entries) != {(entry['row'],entry['column']) for entry in pointers}:
        raise ValueError("The original born3 moment matrix has a different support")
    moment_units = [[1]*11 for _ in range(11)]
    for pointer in pointers:
        r,c = pointer['row'],pointer['column']
        fraction = entries[pointer['literal_pair']]
        original_numerator = retained_polynomial(fraction['numerator'])
        original_denominator = retained_polynomial(fraction['denominator'])
        def moment_polynomial(polynomial):
            lifted = [[list(powers)+[0],numerator,denominator] for powers,numerator,denominator in polynomial]
            return retained_polynomial(lifted)
        alternate = moment_entries[r,c]
        numerator,denominator = (moment_polynomial(alternate[k]) for k in ('numerator','denominator'))
        if numerator == original_numerator and denominator == original_denominator:
            unit = 1
        elif numerator == {key:-value for key,value in original_numerator.items()} and denominator == {
                key:-value for key,value in original_denominator.items()}:
            unit = -1
        else:
            raise ValueError("Original born3 moment fraction is not the retained signed raw pair")
        moment_units[r][c] = unit
    MODULE_DIR.mkdir(parents=True,exist_ok=True)
    lines = ["import JonesRec.Recon.PolynomialCircuit", "import JonesRec.Holonomic.Born3SecondSource811",
             "import JonesRec.Holonomic.FirstK2RemainingRows811.Definitions", "",
             f"namespace {NS}", "open Recon.PolynomialCircuit",
             "open scoped Matrix BigOperators", "noncomputable section",
             "variable {K : Type*} [Field K]", "set_option maxHeartbeats 3000000",
             "set_option maxRecDepth 100000"]
    for i,fraction in enumerate(entries):
        lines += [f"def originalNumerator{i} : Expr 3 := {circuit(fraction['numerator'])}",
                  f"def originalDenominator{i} : Expr 3 := {circuit(fraction['denominator'])}"]
    for name in ("Numerator","Denominator"):
        lines += [f"def original{name} (i : Fin 21) : Expr 3 :=",
                  "  !["+",".join(f"original{name}{i}" for i in range(21))+"] i"]
    lines += ["def factorDenominator (v N Y : K) (i : Fin 21) : K :=",
              "  !["+",\n    ".join(factors)+"] i",
              "theorem denominator_binding (v N Y : K) (i : Fin 21) :",
              "    eval ![v,N,Y] (originalDenominator i)=factorDenominator v N Y i := by",
              "  fin_cases i <;>",
              "    simp [originalDenominator,factorDenominator,eval,"+
              ",".join(f"originalDenominator{i}" for i in range(21))+"] <;> ring",
              "#print axioms denominator_binding",
              "def originalValue (v N Y : K) (i : Fin 21) : K :=",
              "  eval ![v,N,Y] (originalNumerator i)/eval ![v,N,Y] (originalDenominator i)"]
    for i,row in enumerate(row_ids):
        lines += [f"def rowIds{i} : Fin 11 → Fin 21 := !["+",".join(map(str,row))+"]"]
    lines += ["def originalRowIds (r : Fin 11) : Fin 11 → Fin 21 :=",
              "  !["+",".join(f"rowIds{i}" for i in range(11))+"] r",
              "def originalK11 (v N Y : K) : Matrix (Fin 11) (Fin 11) K :=",
              "  fun r c => originalValue v N Y (originalRowIds r c)"]
    for i,row in enumerate(moment_units):
        lines += [f"def momentUnitRow{i} : Fin 11 → ℤ := !["+",".join(map(str,row))+"]"]
    lines += ["def momentUnit (r c : Fin 11) : ℤ :=",
              "  (!["+",".join(f"momentUnitRow{i}" for i in range(11))+"] r) c",
              "def originalMomentNumerator (r c : Fin 11) : Expr 3 :=",
              "  .mul (.int (momentUnit r c)) (originalNumerator (originalRowIds r c))",
              "def originalMomentDenominator (r c : Fin 11) : Expr 3 :=",
              "  .mul (.int (momentUnit r c)) (originalDenominator (originalRowIds r c))",
              "def originalMomentK11 (v N Y : K) : Matrix (Fin 11) (Fin 11) K :=",
              "  fun r c => eval ![v,N,Y] (originalMomentNumerator r c)/",
              "    eval ![v,N,Y] (originalMomentDenominator r c)",
              "theorem original_moment_matrix_binding (v N Y : K) : originalMomentK11 v N Y=originalK11 v N Y := by",
              "  ext r c",
              "  have hu : (momentUnit r c : K) ≠ 0 := by",
              "    fin_cases r <;> fin_cases c <;> norm_num [momentUnit,"+
              ",".join(f"momentUnitRow{i}" for i in range(11))+"]",
              "  simp only [originalMomentK11,originalMomentNumerator,originalMomentDenominator,eval,",
              "    originalK11,originalValue]",
              "  exact mul_div_mul_left _ _ hu",
              "#print axioms original_moment_matrix_binding",
              "def nodeD (v N Y : K) : K :=",
              "  (v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2)",
              "def directEntry (v N Y : K) (i : Fin 8) (j : Fin 11) : K :=",
              "  if h : j.val<10 then ThirdSourceIndex811.indexFactor v N Y*",
              "    SecondSourceDirectVolume811.incidentMatrix v N Y i ⟨j.val,h⟩ else 0",
              "def compactK11 (v N Y : K) : Matrix (Fin 11) (Fin 11) K :=",
              "  fun r j => ![FirstK2RankFour811.reducedCoefficients v N Y 0 j,",
              "    directEntry v N Y 0 j,directEntry v N Y 1 j,directEntry v N Y 2 j,",
              "    FirstK2RankFour811.reducedCoefficients v N Y 1 j,",
              "    directEntry v N Y 3 j,directEntry v N Y 4 j,directEntry v N Y 5 j,",
              "    directEntry v N Y 6 j,directEntry v N Y 7 j,",
              "    if j=10 then SecondSourceChild811.childScalar v N Y else 0] r*nodeD v N Y"]
    lines += ["end",f"end {NS}"]
    write_if_changed(MODULE_DIR/"Definitions.lean","\n".join(lines)+"\n")
    modules = []
    for r in range(11):
        name = f"R{r}"
        lines = [f"import {NS}.Definitions","",f"namespace {NS}.{name}",
                 "open Recon.PolynomialCircuit", "open scoped Matrix BigOperators", "noncomputable section",
                 "variable {K : Type*} [Field K]", "set_option maxHeartbeats 3000000", "set_option maxRecDepth 100000",
                 "theorem original_binding (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y)",
                 "    (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 11) :",
                 f"    originalK11 v N Y {r} c=compactK11 v N Y {r} c := by",
                 "  have hminus := (FirstK2RemainingRows811.split_color3 v N Y h).1",
                 "  have hplus := (FirstK2RemainingRows811.split_color3 v N Y h).2",
                 "  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring",
                 "  fin_cases c"]
        for column,index in enumerate(row_ids[r]):
            lines += ["  · simp only [originalK11,originalRowIds,rowIds"+str(r)+",Matrix.cons_val_zero,Matrix.cons_val_succ]",
                      f"    change originalValue v N Y {index}=compactK11 v N Y {r} {column}",
                      "    unfold originalValue", f"    rw [denominator_binding v N Y {index}]",
                      "    simp [originalNumerator,factorDenominator,eval,"+f"originalNumerator{index},compactK11,directEntry,nodeD,"+
                      "FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix,"+
                      "SecondSourceDirectVolume811.incidentMatrix]"]
            if not index:
                continue
            if r in (0,4):
                rr = int(r == 4)
                needed = [column] if rr==0 and column<10 else {4:[10],6:[11],7:[12,14],9:[13,14],10:[14]}.get(column,[])
                if not needed:
                    raise ValueError("Nonzero born3 entry lacks a reduced coefficient")
                definitions = [f"FirstK2CoefficientRecipes811.{kind}{i}" for i in needed
                               for kind in ("coefficient","numerator","denominator_binding","factorDenominator")]
                lines += ["    all_goals simp only ["+",".join(definitions)+"]"]
                if rr==1 and column in (7,9,10):
                    lines += ["    all_goals simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,",
                              "      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common]"]
            else:
                lines += ["    all_goals dsimp only [ThirdSourceIndex811.indexFactor,",
                          "      SecondSourceDirectVolume811.constantCoefficient,SecondSourceDirectVolume811.mixedCoefficient,",
                          "      SecondSourceDirectVolume811.selfCoefficient,SecondSourceDirectVolume811.topCoefficient,",
                          "      RankFourPrimitive811.topMultiplier,SecondSourceChild811.childScalar]"]
            lines += ["    all_goals field_simp (discharger := first","      | field_simp_discharge"]
            lines += [f"      | exact {guard}" for guard in ("h.v_ne","h.N_ne","h.x3_ne")]
            lines += [f"      | simpa only [mul_comm,mul_left_comm,mul_assoc] using {guard}"
                      for guard in ("h.quantum","h.color3","h.self","h.mixed","h.interior","hY","hQ","hT","hminus","hplus")]
            lines[-1] += ")"
            lines += ["    all_goals ring"]
        lines += ["#print axioms original_binding","end",f"end {NS}.{name}"]
        write_if_changed(MODULE_DIR/f"{name}.lean","\n".join(lines)+"\n")
        modules.append(f"{NS}.{name}")
    lines = [f"import {module}" for module in modules]
    lines += ["",f"namespace {NS}","noncomputable section","variable {K : Type*} [Field K]",
              "theorem original_k11_binding (v N Y : K) (h : ThirdSourceIndex811.Regular v N 1 Y)",
              "    (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) :",
              "    originalK11 v N Y=compactK11 v N Y := by",
              "  ext r c","  fin_cases r"]
    lines += [f"  · exact R{i}.original_binding v N Y h hQ hT c" for i in range(11)]
    lines += ["#print axioms original_k11_binding","end",f"end {NS}"]
    write_if_changed(MODULE_DIR.parent/"Born3SecondBinding811.lean","\n".join(lines)+"\n")
    report = {"schema":"born3_second_original_binding_export_v1","source_sha256":SOURCE_SHA,
              "born3_color55_source_sha256":MOMENT_SHA,"retained_original_moment_signed_units":13,
              "original_matrix_coordinates":121,"original_nonzero_entries":33,"original_zero_entries":88,
              "original_unique_nonzero_literal_pairs":20,"pointers":pointers,"bounded_row_modules":modules,
              "kernel_compilation_passed":False,"actual_source_kernel_binding_complete":False,"ann_all_proved":False}
    (OUT/"born3_second_original_binding_export.json").write_text(json.dumps(report,indent=2)+"\n")
    print(json.dumps({key:value for key,value in report.items() if key!="pointers"}))


if __name__ == "__main__":
    main()
