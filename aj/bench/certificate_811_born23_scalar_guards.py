#!/usr/bin/env python3
"""Kernel-bind original scalar denominator guards to the actual source domain.

The original preproduct guards are retained elsewhere; this certifies only
the common denominator and the nineteen retained rational denominators.
"""
import hashlib
import json
from pathlib import Path

from certificate_811_lean_quotient import balanced, degree

ROOT = Path(__file__).resolve().parents[2]
SOURCE = ROOT / "aj/bench/fixtures/8_11_born23_original_scalar_source.json"
FACTORS = ROOT / "out/holonomic_source/parallel_811/actual_integrated_born23_scalar_guard_factors.json"
OUTPUT = ROOT / "lean/JonesRec/Holonomic/Born23ScalarGuards811.lean"

EXPRESSIONS = {
    "S": "(.add (.pow (.var 0) 2) (.int (-1)))",
    "T": "(.add (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.int (-1)))",
    "C": "(.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)) (.int (-1)))",
    "J": "(.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 2)) (.int (-1)))",
    "R": "(.add (.mul (.pow (.var 0) 2) (.var 2)) (.int (-1)))",
    "B": "(.add (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)) (.mul (.int (-1)) (.var 2)))",
    "v": "(.var 0)", "N": "(.var 1)",
}
VALUES = {"S": "v^2-1", "T": "v^4*N^2-1", "C": "v^6*N^4-1",
          "J": "v^6*N^2-1", "R": "v^2*X-1", "B": "v^4*N^2-X", "v": "v", "N": "N"}
HYPOTHESES = {"S": "quantum", "T": "color2", "C": "odd", "J": "color3",
              "R": "self", "B": "forward", "v": "v_ne", "N": "N_ne"}
DEGREES = {"S": (2, 0, 0), "T": (4, 2, 0), "C": (6, 4, 0), "J": (6, 2, 0),
           "R": (2, 0, 1), "B": (4, 2, 1), "v": (1, 0, 0), "N": (0, 1, 0)}


def main():
    source_raw = SOURCE.read_bytes()
    source = json.loads(source_raw)
    factor_raw = FACTORS.read_bytes()
    factors = json.loads(factor_raw)
    if source["original_source_sha256"] != factors["original_portable_sha256"]:
        raise ValueError("Original source provenance differs")
    lines = ["import JonesRec.Holonomic.Born23FluxFactors811"]
    for i, component in ((2, 1), (2, 3), (8, 3), (11, 3)):
        lines.append(f"import JonesRec.Ore.Check.Ann.A811Born23Scalar.FULLINCIDENT_N_{i}_C{component}")
    lines += ["", "/-! Original scalar rational guards, including the actual terminal face.",
              "No nonvanishing assertion is made for the preproduct index guards.",
              f"Immutable original source SHA256: {source['original_source_sha256']}",
              f"Factor producer input SHA256: {hashlib.sha256(factor_raw).hexdigest()} -/",
              "namespace JonesRec.Holonomic.Born23ScalarGuards811",
              "open Recon.PolynomialCircuit Born23FluxFactors811",
              "open JonesRec.Ore.Check.A811Born23Scalar", "noncomputable section",
              "variable {K : Type*} [Field K]", "set_option maxRecDepth 100000",
              "set_option maxHeartbeats 0", "set_option exponentiation.threshold 100000000", ""]
    for name, expression in EXPRESSIONS.items():
        lines += [f"def guard{name} : Expr 3 := {expression}",
                  f"theorem guard{name}_ne (v N X : K) (h : Regular v N X) :",
                  f"    eval ![v,N,X] guard{name} ≠ 0 := by",
                  f"  simpa [guard{name}, eval, sub_eq_add_neg] using h.{HYPOTHESES[name]}", ""]
    audit_count = 8
    records = []
    for record in factors["records"]:
        index = record["original_scalar_index"]
        identity = source["identities"][str(index)]
        label = f"{identity['direction']}_C{identity['component']}"
        name = f"N{index}"
        lines += [f"namespace {name}", f"open {label}"]
        factored, circuit_budgets = [], []
        groups = record["unique_specialized_guard_polynomials"]
        for j, group in enumerate(groups):
            metadata = group["specialized_named_factorization"]
            unit = int(metadata["unit"])
            if unit not in (-1, 1):
                raise ValueError("Unexpected nonunit content")
            pieces = [f"(.int ({unit}))"]
            factor_mass, factor_degree = 1, [0, 0, 0]
            field_parts = [f"({unit} : K)"]
            for factor in metadata["factors"]:
                key, power = factor["name"], int(factor["multiplicity"])
                if key not in EXPRESSIONS or power < 1:
                    raise ValueError("Unexpected source-domain factor")
                pieces.append(f"(.pow guard{key} {power})")
                field_parts.append(f"(eval ![v,N,X] guard{key})^{power}")
                factor_mass *= (1 if key in ("v", "N") else 2) ** power
                for k in range(3):
                    factor_degree[k] += DEGREES[key][k] * power
            body = balanced("mul", pieces, "(.int 1)")
            def field_product(parts):
                if len(parts) == 1:
                    return parts[0]
                middle = len(parts) // 2
                return f"({field_product(parts[:middle])} * {field_product(parts[middle:])})"
            value = field_product(field_parts)
            lines += [f"def g{j} : Expr 3 := {body}",
                      f"theorem g{j}_ne (v N X : K) (h : Regular v N X) :",
                      f"    eval ![v,N,X] g{j} ≠ 0 := by",
                      f"  have hv : ({value}) ≠ 0 := by",
                      "    apply_rules [guardS_ne v N X h,guardT_ne v N X h,guardC_ne v N X h,",
                      "      guardJ_ne v N X h,guardR_ne v N X h,guardB_ne v N X h,",
                      "      guardv_ne v N X h,guardN_ne v N X h,mul_ne_zero,pow_ne_zero,",
                      "      neg_ne_zero.mpr,one_ne_zero]",
                      f"  simpa only [g{j}, eval, Int.cast_neg, Int.cast_one] using hv", ""]
            factored.append(f"g{j}")
            circuit_budgets.append((factor_mass, factor_degree))
        refs = record["original_denominator_circuit_polynomial_indices"]
        if len(refs) != 19:
            raise ValueError("Wrong original rational denominator count")
        all_refs = [record["original_common_polynomial_index"], *refs]
        circuits = ["originalCommon", *[f"originalDenominatorCircuits {i}" for i in range(19)]]
        encoded = [identity["denominator"], *[term["denominator"] for term in identity["original_rational_terms"]]]
        lines += ["def originalGuards : Fin 20 → Expr 4 := Fin.cases originalCommon originalDenominatorCircuits",
                  f"def factoredGuards : Fin 20 → Expr 3 := ![{', '.join(factored[r] for r in all_refs)}]",
                  "theorem factor_binding (v N X : K) : ∀ i,",
                  "    eval (atOne ![v,N,X]) (originalGuards i)=eval ![v,N,X] (factoredGuards i) := by",
                  "  intro i", "  have hsub := substitution_binding ![v,N,X] (originalGuards i)",
                  "  rw [← hsub]", "  apply sub_eq_zero.mp", "  fin_cases i"]
        for pos, (p, ref) in enumerate(zip(encoded, all_refs)):
            original_mass = sum(abs(int(a)) for _, a, d in p)
            if any(int(d) != 1 for _, _, d in p):
                raise ValueError("Nonintegral original source coefficient")
            mass, degrees = circuit_budgets[ref]
            limit = max(max(degree(p, 5)[:3]), max(degrees)) + 1
            base = 1 << max(1, (mass + original_mass).bit_length())
            lines += [f"  · have hc := check_sound (.add (substitute sigma (originalGuards ⟨{pos}, by decide⟩))",
                      f"      (.mul (.int (-1)) (factoredGuards ⟨{pos}, by decide⟩))) {limit} {base} [{base}] 0 (by decide) ![v,N,X]",
                      "    simpa only [eval, Int.cast_neg, Int.cast_one, neg_one_mul, sub_eq_add_neg] using hc"]
        lines += ["theorem factored_ne (v N X : K) (h : Regular v N X) :",
                  "    ∀ i, eval ![v,N,X] (factoredGuards i) ≠ 0 := by",
                  "  intro i", "  fin_cases i"]
        lines += [f"  · exact g{ref}_ne v N X h" for ref in all_refs]
        lines += ["theorem original_denominators_ne (v N X : K) (h : Regular v N X) :",
                  "    ∀ i, eval (atOne ![v,N,X]) (originalDenominatorCircuits i) ≠ 0 := by",
                  "  intro i", "  have hb := factor_binding v N X i.succ",
                  "  have hn := factored_ne v N X h i.succ",
                  "  rw [← hb] at hn",
                  "  simpa [originalGuards] using hn",
                  "theorem original_common_ne (v N X : K) (h : Regular v N X) :",
                  "    eval (atOne ![v,N,X]) originalCommon ≠ 0 := by",
                  "  have hb := factor_binding v N X 0",
                  "  have hn := factored_ne v N X h 0",
                  "  rw [← hb] at hn",
                  "  simpa [originalGuards] using hn",
                  "#print axioms factor_binding", "#print axioms original_denominators_ne",
                  "#print axioms original_common_ne", f"end {name}", ""]
        audit_count += 3
        records.append({"original_scalar_index": index, "guard_polynomials": len(groups)})
    lines += ["end", "end JonesRec.Holonomic.Born23ScalarGuards811"]
    OUTPUT.write_text("\n".join(lines) + "\n")
    print(json.dumps({"output": str(OUTPUT), "records": records,
                      "expected_axiom_audits": audit_count - 8,
                      "kernel_build_passed": False, "ann_all_proved": False}))


if __name__ == "__main__":
    main()
