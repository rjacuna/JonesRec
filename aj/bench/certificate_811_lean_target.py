"""Export actual scalar-target polynomial leaves with semantic kernel bindings.

The portable file is an untrusted oracle. Original signed coefficient lists
are retained. Horner packing and mass are independently proved in Lean;
generating a file does not claim that its kernel check has passed.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import json
import math
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_INPUT = ROOT / "out/holonomic_source/parallel_811/axis3_target_integer_circuits_portable.json.gz"
DEFAULT_OUTPUT = ROOT / "lean/JonesRec/Ore/Check/Ann/A811TargetLeaves"
CHECK_PRIME = 1000000007


def write_if_changed(target, text):
    """Preserve build caches for previously verified, unchanged inputs."""
    existing = target.read_text() if target.exists() else None
    if existing is not None and existing.startswith("-- Managed by certificate_811_lean_bundle.py;"):
        raise ValueError(f"Refusing to replace bundled input {target}; use --condition-only and --bundle-manifest")
    if existing != text:
        target.write_text(text)


def balanced_expr(operation, pieces, empty):
    if not pieces:
        return empty
    if len(pieces) == 1:
        return pieces[0]
    middle = len(pieces) // 2
    return f"(.{operation} {balanced_expr(operation, pieces[:middle], empty)} {balanced_expr(operation, pieces[middle:], empty)})"


def balanced_arithmetic(operation, pieces, empty):
    if not pieces:
        return empty
    if len(pieces) == 1:
        return pieces[0]
    middle = len(pieces) // 2
    return f"({balanced_arithmetic(operation, pieces[:middle], empty)} {operation} {balanced_arithmetic(operation, pieces[middle:], empty)})"


def validate_groups(groups):
    last_h = None
    degree = [0, 0]
    masses = [0, 0]
    count = 0
    for h, rows in groups:
        h = int(h)
        if h < 0 or (last_h is not None and h > last_h):
            raise ValueError("Outer exponents must be nonnegative and descending")
        last_h = h
        last_w = None
        for w, coefficient in rows:
            w, coefficient = int(w), int(coefficient)
            if w < 0 or (last_w is not None and w > last_w):
                raise ValueError("Inner exponents must be nonnegative and descending")
            last_w = w
            if coefficient:
                degree = [max(degree[0], w), max(degree[1], h)]
                masses[coefficient < 0] += abs(coefficient)
                count += 1
    return degree, masses, count


def append_balanced(names):
    if not names:
        return "[]"
    if len(names) == 1:
        return names[0]
    middle = len(names) // 2
    return f"({append_balanced(names[:middle])} ++ {append_balanced(names[middle:])})"


def groups_lean(groups, chunk_size):
    declarations = []
    outer = []
    for i, (h, rows) in enumerate(groups):
        names = []
        for j, start in enumerate(range(0, len(rows), chunk_size)):
            name = f"row{i}chunk{j}"
            inner = ",".join(f"({int(w)},({int(c)}))" for w, c in rows[start:start+chunk_size])
            declarations.append(f"def {name} : List (ℕ × ℤ) := [{inner}]")
            names.append(name)
        declarations.append(f"def row{i} : List (ℕ × ℤ) := {append_balanced(names)}")
        outer.append(f"({int(h)},row{i})")
    outer_names = []
    for j, start in enumerate(range(0, len(outer), chunk_size)):
        name = f"groupChunk{j}"
        declarations.append(f"def {name} : List (ℕ × List (ℕ × ℤ)) := [{','.join(outer[start:start+chunk_size])}]")
        outer_names.append(name)
    declarations.append(f"def groups : List (ℕ × List (ℕ × ℤ)) := {append_balanced(outer_names)}")
    return "\n".join(declarations)


def checksum(groups, bits, stride, negative):
    value = 0
    for h, rows in groups:
        for w, coefficient in rows:
            coefficient = int(coefficient)
            part = max(-coefficient if negative else coefficient, 0)
            value += part * pow(2, bits * (int(w) + stride * int(h)), CHECK_PRIME)
            value %= CHECK_PRIME
    return value


def export_leaf(leaf, stats, source_sha, output, bits, stride, runtime_check, chunk_size,
                family="A811Target"):
    leaf_id = int(leaf["id"])
    groups = leaf["sparse_horner_H"]
    degree, masses, count = validate_groups(groups)
    if degree != stats["degree"] or sum(masses) != int(stats["l1"]) or count != stats["monomials"]:
        raise ValueError(f"Leaf {leaf_id}: producer statistics disagree with coefficient data")
    runtime = ""
    if runtime_check:
        for name, negative in (("Positive", False), ("Negative", True)):
            runtime += f"\ntheorem packed{name}_checksum : packed{name} % {CHECK_PRIME} = {checksum(groups, bits, stride, negative)} := by decide\n"
    text = f"""import JonesRec.Recon.SparseBivariateCircuit

/-! Actual scalar-target leaf {leaf_id}, retained as signed sparse coefficient lists.
Portable input SHA256: {source_sha}
Original square variables: W=v^2,H=N^2; stride {stride}, base 2^{bits}.
These are polynomial bindings, not a Jones annihilation assertion. -/
namespace JonesRec.Ore.Check.Ann.{family}Leaves.L{leaf_id}
open JonesRec.Recon.SparseHornerPolynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

{groups_lean(groups, chunk_size)}
#check groups
def positive : List (ℕ × List (ℕ × ℕ)) := positiveGroups groups
def negative : List (ℕ × List (ℕ × ℕ)) := negativeGroups groups
noncomputable def symbolicPolynomial : MvPolynomial (Fin 2) ℤ :=
  Recon.SparseBivariateCircuit.denote groups
noncomputable def polynomialPositive : Polynomial ℕ := nestedDenote {stride} positive
noncomputable def polynomialNegative : Polynomial ℕ := nestedDenote {stride} negative
def packedPositive : ℕ := nestedPowerEval {bits} {stride} positive
def packedNegative : ℕ := nestedPowerEval {bits} {stride} negative

theorem checkedBox : Recon.SparseBivariateCircuit.boxCheck {degree[0]} {degree[1]} groups = true := by decide
theorem degreeW : symbolicPolynomial.degreeOf 0 ≤ {degree[0]} :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck {degree[0]} {degree[1]} groups checkedBox).1
theorem degreeH : symbolicPolynomial.degreeOf 1 ≤ {degree[1]} :=
  (Recon.SparseBivariateCircuit.degrees_of_boxCheck {degree[0]} {degree[1]} groups checkedBox).2
theorem symbolicPacked : Recon.PolynomialCircuit.pack 2 {stride-1} symbolicPolynomial = nestedDenote {stride} groups :=
  Recon.SparseBivariateCircuit.pack_denote {stride-1} groups

theorem signed_binding : nestedDenote {stride} groups =
    polynomialPositive.map (Nat.castRingHom ℤ) - polynomialNegative.map (Nat.castRingHom ℤ) :=
  nestedDenote_signed_split {stride} groups
#print axioms signed_binding

theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^{bits}) :=
  nestedPowerEval_correct_of_check {bits} {stride} positive (by decide)
#print axioms packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^{bits}) :=
  nestedPowerEval_correct_of_check {bits} {stride} negative (by decide)
#print axioms packedNegative_binding
theorem massPositive : polynomialPositive.eval 1 = {masses[0]} := by
  rw [polynomialPositive,nestedDenote_eval_one]
  decide
#print axioms massPositive
theorem massNegative : polynomialNegative.eval 1 = {masses[1]} := by
  rw [polynomialNegative,nestedDenote_eval_one]
  decide
#print axioms massNegative
{runtime}
end JonesRec.Ore.Check.Ann.{family}Leaves.L{leaf_id}
"""
    output.mkdir(parents=True, exist_ok=True)
    target = output / f"L{leaf_id}.lean"
    write_if_changed(target, text)
    return {"leaf": leaf_id, "path": str(target), "signed_monomials": count,
            "positive_mass_bits": masses[0].bit_length(), "negative_mass_bits": masses[1].bit_length(),
            "bits": bits, "stride": stride, "runtime_checksum": runtime_check,
            "coefficient_chunk_size": chunk_size,
            "kernel_checked": False, "ann_all_proved": False}


def export_packed_leaf(leaf_id, source_sha, output, bits, stride, family="A811Target"):
    """Cache a candidate numeral with an independent kernel input binding.

    The wrapper imports the original signed data; it does not replace them.
    Noncomputable declarations avoid exporting the huge numeral to C, while
    their definition remains available to kernel reduction.
    """
    source = output / f"L{leaf_id}.lean"
    if not source.is_file():
        raise ValueError(f"Generate and check the retained source leaf first: {source}")
    target_dir = output.parent / f"{family}PackedLeaves"
    target_dir.mkdir(parents=True, exist_ok=True)
    target = target_dir / f"L{leaf_id}.lean"
    write_if_changed(target, f"""import JonesRec.Recon.PackedNatCandidate
import JonesRec.Ore.Check.Ann.{family}Leaves.L{leaf_id}

/-! Untrusted numeral candidates, independently bound to retained signed data.
Portable input SHA256: {source_sha}
No target identity or Jones annihilation is asserted here. -/
namespace JonesRec.Ore.Check.Ann.{family}PackedLeaves.L{leaf_id}
open {family}Leaves.L{leaf_id}
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def packedPositive : ℕ := packed_nat_candidate% {family}Leaves.L{leaf_id}.packedPositive
noncomputable def packedNegative : ℕ := packed_nat_candidate% {family}Leaves.L{leaf_id}.packedNegative

theorem positive_computation : packedPositive = {family}Leaves.L{leaf_id}.packedPositive := by decide
theorem negative_computation : packedNegative = {family}Leaves.L{leaf_id}.packedNegative := by decide
theorem packedPositive_binding : packedPositive = polynomialPositive.eval (2^{bits}) :=
  positive_computation.trans {family}Leaves.L{leaf_id}.packedPositive_binding
theorem packedNegative_binding : packedNegative = polynomialNegative.eval (2^{bits}) :=
  negative_computation.trans {family}Leaves.L{leaf_id}.packedNegative_binding

#print axioms positive_computation
#print axioms negative_computation
#print axioms packedPositive_binding
#print axioms packedNegative_binding
end JonesRec.Ore.Check.Ann.{family}PackedLeaves.L{leaf_id}
""")
    return {"leaf": leaf_id, "path": str(target), "source_leaf": str(source),
            "bits": bits, "stride": stride, "kernel_checked": False,
            "literal_candidates": True, "ann_all_proved": False}


def condition_imports(leaf_ids, literal_candidates, bundle_manifest=None, family="A811Target"):
    leaf_family = f"{family}PackedLeaves" if literal_candidates else f"{family}Leaves"
    bundled = {}
    if bundle_manifest is not None:
        key = "packed_module" if literal_candidates else "source_module"
        for batch in bundle_manifest["batches"]:
            module = batch[key]
            expected = f"{family}PackedBatches" if literal_candidates else f"{family}LeafBatches"
            if not module.startswith(f"JonesRec.Ore.Check.Ann.{expected}."):
                raise ValueError(f"Unexpected batch module: {module}")
            for leaf_id in batch["leaves"]:
                if leaf_id in bundled:
                    raise ValueError(f"Duplicate bundled leaf: {leaf_id}")
                bundled[leaf_id] = module
    modules = dict.fromkeys(bundled.get(i, f"JonesRec.Ore.Check.Ann.{leaf_family}.L{i}")
                            for i in leaf_ids)
    return "\n".join(f"import {module}" for module in modules)


def export_condition(data, condition, source_sha, output, bits, stride, literal_candidates=False,
                     bundle_manifest=None, family="A811Target"):
    terms = data["circuits"][condition]
    leaf_ids = sorted({i for term in terms for i in term})
    indices = {leaf_id: i for i, leaf_id in enumerate(leaf_ids)}
    r = len(leaf_ids)
    signed = []
    expanded = []
    for term in terms:
        signed.append(balanced_expr("mul", [f"(.var {indices[i]})" for i in term], "(.int 1)"))
        expanded.append(balanced_expr("mul", [
            f"(.add (.var {2*indices[i]}) (.mul (.int (-1)) (.var {2*indices[i]+1})))" for i in term], "(.int 1)"))
    signed_expr = balanced_expr("add", signed, "(.int 0)")
    expanded_expr = balanced_expr("add", expanded, "(.int 0)")
    names = [f"{family}Leaves.L{i}" for i in leaf_ids]
    masses = [validate_groups(data["polynomial_leaves"][i]["sparse_horner_H"])[1] for i in leaf_ids]
    budget = sum(math.prod(sum(masses[indices[i]]) for i in term) for term in terms)
    polynomials = [f"{name}.polynomial{sign}" for name in names for sign in ("Positive", "Negative")]
    packed_names = [f"{family}PackedLeaves.L{i}" for i in leaf_ids] if literal_candidates else names
    packed = [f"{name}.packed{sign}" for name in packed_names for sign in ("Positive", "Negative")]
    mass_values = [str(a) for pair in masses for a in pair]
    bindings = [f"  · exact {name}.packed{sign}_binding" for name in packed_names for sign in ("Positive", "Negative")]
    mass_bindings = [f"  · exact {name}.mass{sign}" for name in names for sign in ("Positive", "Negative")]
    degrees = [data["leaf_stats"][i]["degree"] for i in leaf_ids]
    degree_vectors = [f"![{a},{b}]" for a,b in degrees]
    degree_bindings = [f"  · intro i\n    fin_cases i\n    · exact {name}.degreeW\n    · exact {name}.degreeH" for name in names]
    rewrites = ", ".join(f"← {name}.signed_binding" for name in names)
    # `change` checks the vector projections by definitional equality. A
    # restricted `dsimp` leaves Fin.induction behind, preventing leaf rewrites
    # and producing huge diagnostic goals on otherwise checked arithmetic.
    expanded_values = {
        i: f"({name}.polynomialPositive.map (Nat.castRingHom ℤ) + "
           f"((-1 : ℤ) : Polynomial ℤ) * {name}.polynomialNegative.map (Nat.castRingHom ℤ))"
        for i, name in zip(leaf_ids, names)
    }
    signed_values = {i: f"(Recon.SparseHornerPolynomial.nestedDenote {stride} {name}.groups)"
                     for i, name in zip(leaf_ids, names)}
    expanded_value = balanced_arithmetic("+", [balanced_arithmetic("*", [expanded_values[i] for i in term], "1") for term in terms], "0")
    signed_value = balanced_arithmetic("+", [balanced_arithmetic("*", [signed_values[i] for i in term], "1") for term in terms], "0")
    imports = condition_imports(leaf_ids, literal_candidates, bundle_manifest, family)
    condition_name = f"{family}{'Packed' if literal_candidates else ''}Condition{condition}"
    target = output.parent / f"{condition_name}.lean"
    write_if_changed(target, f"""{imports}
import JonesRec.Recon.SuppliedPolynomialCircuit
import Mathlib.Tactic.FinCases

/-! Scalar target condition {condition}, using the exact signed coefficient lists.
Portable input SHA256: {source_sha}
This certifies one cleared symbolic scalar condition, not source-reduction
provenance, denominator regularity, full-state matching or Jones AnnAll. -/
namespace JonesRec.Ore.Check.Ann.{condition_name}
open Recon.PolynomialCircuit Recon.SuppliedPolynomialCircuit
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

noncomputable def unsignedPolynomials : Fin {2*r} → Polynomial ℕ := ![{','.join(polynomials)}]
{'noncomputable ' if literal_candidates else ''}def packedValues : Fin {2*r} → ℕ := ![{','.join(packed)}]
def masses : Fin {2*r} → ℕ := ![{','.join(mass_values)}]
def signedGroups : Fin {r} → List (ℕ × List (ℕ × ℤ)) := ![{','.join(f'{name}.groups' for name in names)}]
def degreeBoxes : Fin {r} → Fin 2 → ℕ := ![{','.join(degree_vectors)}]
def expandedCircuit : Expr {2*r} := {expanded_expr}
def signedCircuit : Expr {r} := {signed_expr}

theorem packed_bindings : ∀ j, packedValues j = (unsignedPolynomials j).eval (2^{bits}) := by
  intro j
  fin_cases j
{chr(10).join(bindings)}

theorem mass_bindings : ∀ j, (unsignedPolynomials j).eval 1 = masses j := by
  intro j
  fin_cases j
{chr(10).join(mass_bindings)}

theorem coefficient_budget : bound (fun j => (unsignedPolynomials j).eval 1) expandedCircuit ≤ {budget} := by
  rw [funext mass_bindings]
  decide

theorem packed_check : digitsCheck (2^{bits}) (2^{bits}) 0
    (fastParts packedValues expandedCircuit).1 (fastParts packedValues expandedCircuit).2 = true := by decide

theorem expanded_polynomial_zero :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit = 0 :=
  zero_of_supplied_checks unsignedPolynomials expandedCircuit (2^{bits}) {budget}
    packedValues packed_bindings coefficient_budget (by decide) [2^{bits}]
    (by simp) (by decide) 0 (by
      intro p hp
      simp only [List.mem_singleton] at hp
      subst p
      exact packed_check)

theorem signed_binding :
    eval (fun j => (unsignedPolynomials j).map (Nat.castRingHom ℤ)) expandedCircuit =
      eval (fun j => Recon.SparseHornerPolynomial.nestedDenote {stride} (signedGroups j)) signedCircuit := by
  change {expanded_value} = {signed_value}
  simp only [Int.cast_neg, Int.cast_one, neg_one_mul, ← sub_eq_add_neg, {rewrites}]

theorem signed_packed_zero :
    eval (fun j => Recon.SparseHornerPolynomial.nestedDenote {stride} (signedGroups j)) signedCircuit = 0 := by
  rw [← signed_binding]
  exact expanded_polynomial_zero

theorem leaf_degrees : ∀ j i, (Recon.SparseBivariateCircuit.denote (signedGroups j)).degreeOf i ≤ degreeBoxes j i := by
  intro j
  fin_cases j
{chr(10).join(degree_bindings)}

theorem symbolic_zero :
    eval (fun j => Recon.SparseBivariateCircuit.denote (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.zero_of_packed signedGroups signedCircuit {stride-1}
    (by decide) degreeBoxes leaf_degrees (by decide) signed_packed_zero

theorem symbolic_value_zero {{R : Type*}} [CommRing R] (W H : R) :
    eval (fun j => Recon.SparseBivariateCircuit.value W H (signedGroups j)) signedCircuit = 0 :=
  Recon.SparseBivariateCircuit.value_zero_of_symbolic_zero signedGroups signedCircuit symbolic_zero W H

#print axioms symbolic_zero
#print axioms symbolic_value_zero
end JonesRec.Ore.Check.Ann.{condition_name}
""")
    return {"condition": condition, "path": str(target), "signed_leaves": r,
            "coefficient_budget_bits": budget.bit_length(), "kernel_checked": False,
            "literal_candidates": literal_candidates,
            "ann_all_proved": False}


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--input", type=Path, default=DEFAULT_INPUT)
    ap.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    ap.add_argument("--family-prefix", default="A811Target",
                    help="Lean namespace prefix for an independent target certificate")
    ap.add_argument("--leaf", type=int, nargs="+", default=[0])
    ap.add_argument("--condition-leaves", type=int)
    ap.add_argument("--all-condition-leaves", action="store_true",
                    help="Export the union of inputs used by every scalar condition")
    ap.add_argument("--condition", type=int,
                    help="Export one full cleared scalar condition and its leaves")
    ap.add_argument("--condition-only", action="store_true",
                    help="Export the condition without rewriting retained or bundled leaves")
    ap.add_argument("--bundle-manifest", type=Path,
                    help="Import checked input batches directly; requires --condition-only")
    ap.add_argument("--runtime-check", action="store_true")
    ap.add_argument("--literal-candidates", action="store_true",
                    help="Export cached Nat candidates bound to existing retained source leaves")
    ap.add_argument("--chunk-size", type=int, default=32,
                    help="Maximum coefficient-list literal length (1 to 32)")
    args = ap.parse_args()
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", args.family_prefix):
        ap.error("--family-prefix must be a Lean identifier")
    if args.family_prefix != "A811Target" and args.output == DEFAULT_OUTPUT:
        args.output = DEFAULT_OUTPUT.parent / f"{args.family_prefix}Leaves"
    if args.condition_only and args.condition is None:
        ap.error("--condition-only requires --condition")
    if args.bundle_manifest is not None and not args.condition_only:
        ap.error("--bundle-manifest requires --condition-only to preserve bundled inputs")
    if args.all_condition_leaves and (args.condition is not None or args.condition_leaves is not None):
        ap.error("--all-condition-leaves cannot be combined with a single condition")
    if not 1 <= args.chunk_size <= 32:
        ap.error("--chunk-size must be between 1 and 32")
    raw = args.input.read_bytes()
    data = json.loads(gzip.decompress(raw))
    if data["schema"] != "JonesRec.scalar_target.integer_circuit.v1":
        raise ValueError("Unsupported portable target schema")
    selected = set(args.leaf)
    condition = args.condition if args.condition is not None else args.condition_leaves
    if args.all_condition_leaves:
        selected = {i for circuit in data["circuits"] for term in circuit for i in term}
    elif condition is not None:
        if not 0 <= condition < len(data["circuits"]):
            ap.error("Condition index is out of range")
        selected = {i for term in data["circuits"][condition] for i in term}
    if any(i < 0 or i >= len(data["polynomial_leaves"]) for i in selected):
        raise ValueError("Invalid polynomial leaf selection")
    # The existing pack-injectivity theorem uses a conservative strict digit
    # guard. Choosing one extra position fits that theorem without weakening it.
    stride = max(b["degree_box"][0] for b in data["bounds"]) + 2
    bits = max(b["l1_bits"] for b in data["bounds"]) + 1
    sha = hashlib.sha256(raw).hexdigest()
    if args.condition_only:
        reports = []
    elif args.literal_candidates:
        reports = [export_packed_leaf(i, sha, args.output, bits, stride, args.family_prefix)
                   for i in sorted(selected)]
    else:
        reports = [export_leaf(data["polynomial_leaves"][i], data["leaf_stats"][i],
                               sha, args.output, bits, stride, args.runtime_check,
                               args.chunk_size, args.family_prefix) for i in sorted(selected)]
    if args.condition is not None:
        bundle_manifest = json.loads(args.bundle_manifest.read_text()) if args.bundle_manifest else None
        reports.append(export_condition(data, args.condition, sha, args.output, bits, stride,
                                        args.literal_candidates, bundle_manifest, args.family_prefix))
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
