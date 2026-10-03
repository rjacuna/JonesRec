"""Export supplied quotient transport identities for Lean's kernel.

The portable producer is an oracle.  Its proposed common denominator and
cleared numerators are checked independently in Lean, with original
denominator conditions explicit.  This certifies algebra, not Jones AnnAll.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
import tempfile
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
DEFAULT_INPUT = ROOT / "aj/bench/fixtures/8_11_axis1_quotient.json"
DEFAULT_OUTPUT = ROOT / "lean/JonesRec/Ore/Check/Ann/A811Quotient"


def polynomial(encoded, order):
    terms = []
    for exponents, numerator, denominator in encoded:
        if int(denominator) != 1:
            raise ValueError("Portable polynomial must have integral coefficients")
        coefficient = int(numerator)
        if coefficient == 0:
            continue
        factors = [] if coefficient == 1 else [f"(.int ({coefficient}))"]
        for i, j in enumerate(order):
            exponent = int(exponents[j])
            if exponent < 0:
                raise ValueError("Laurent shifts must be cleared before export")
            if exponent:
                variable = f"(.var {i})"
                factors.append(variable if exponent == 1 else f"(.pow {variable} {exponent})")
        terms.append(balanced("mul", factors, "(.int 1)"))
    return balanced("add", terms, "(.int 0)")


def balanced(operation, pieces, empty):
    if not pieces:
        return empty
    if len(pieces) == 1:
        return pieces[0]
    middle = len(pieces) // 2
    return f"(.{operation} {balanced(operation, pieces[:middle], empty)} {balanced(operation, pieces[middle:], empty)})"


def degree(encoded, r):
    return [max([0] + [int(e[i]) for e, a, _ in encoded if int(a)]) for i in range(r)]


def balanced_infix(operation, pieces, empty):
    """Preserve literal factors while avoiding a deep Lean expression spine."""
    if not pieces:
        return empty
    if len(pieces) == 1:
        return pieces[0]
    middle = len(pieces) // 2
    return f"({balanced_infix(operation, pieces[:middle], empty)} {operation} {balanced_infix(operation, pieces[middle:], empty)})"


def rational_polynomial(encoded, order, balanced_expression=False):
    """Retain the original rational coefficients as literal field expressions."""
    terms = []
    for exponents, numerator, denominator in encoded:
        numerator, denominator = int(numerator), int(denominator)
        if denominator <= 0:
            raise ValueError("Original rational coefficient denominator must be positive")
        if not numerator:
            continue
        factors = [f"({numerator} : K)" if balanced_expression and denominator == 1
                   else f"(({numerator} : K) / ({denominator} : K))"]
        for i, j in enumerate(order):
            exponent = int(exponents[j])
            if exponent < 0:
                raise ValueError("Original Laurent shifts must be cleared before export")
            if exponent:
                power = f"(xs {i})^({exponent} : ℕ)" if balanced_expression else f"(xs {i})^{exponent}"
                factors.append(f"(xs {i})" if exponent == 1 else power)
        terms.append(balanced_infix("*", factors, "(1 : K)") if balanced_expression
                     else "(" + " * ".join(factors) + ")")
    if balanced_expression:
        return balanced_infix("+", terms, "(0 : K)")
    return " + ".join(terms) or "(0 : K)"


def original_rational_binding(identity, order, names, size, balanced_originals=False):
    """Kernel-check joint integer scaling, including every original coefficient.

    These equations bind normalized algebra to the retained original rational
    terms. Characteristic zero makes each positive integer scale nonzero.
    They do not discharge the original source-factor denominator guards.
    """
    original = identity.get("original_rational_terms")
    if original is None:
        return ""
    scales = [int(s) for s in identity.get("term_integer_scales", [])]
    m = len(identity["terms"])
    if len(original) != m or len(scales) != m or any(s <= 0 for s in scales):
        raise ValueError("Original rational terms require one positive joint scale per term")
    nums = [rational_polynomial(t["numerator"], order, balanced_originals) for t in original]
    dens = [rational_polynomial(t["denominator"], order, balanced_originals) for t in original]
    unfolded = ", ".join(["originalNumerators", "originalDenominators", "termScales",
                            "numerators", "denominators", *names, "eval"])
    return f"""
/-! The normalized integer fractions are bound to the retained original
rational fractions here. Source-factor regularity remains a separate obligation. -/
def termScales : Fin {m} → ℕ := ![{', '.join(map(str, scales))}]
def originalNumerators {{K : Type*}} [Field K] (xs : Fin {size} → K) : Fin {m} → K :=
  ![{', '.join(nums)}]
def originalDenominators {{K : Type*}} [Field K] (xs : Fin {size} → K) : Fin {m} → K :=
  ![{', '.join(dens)}]

theorem numerator_scaling {{K : Type*}} [Field K] [CharZero K] (xs : Fin {size} → K) :
    ∀ i, eval xs (numerators i) = (termScales i : K)*originalNumerators xs i := by
  intro i
  fin_cases i <;> norm_num [{unfolded}] <;> ring

theorem denominator_scaling {{K : Type*}} [Field K] [CharZero K] (xs : Fin {size} → K) :
    ∀ i, eval xs (denominators i) = (termScales i : K)*originalDenominators xs i := by
  intro i
  fin_cases i <;> norm_num [{unfolded}] <;> ring

theorem scales_ne_zero {{K : Type*}} [Field K] [CharZero K] (i : Fin {m}) :
    (termScales i : K) ≠ 0 := by
  fin_cases i <;> norm_num [termScales]

theorem original_rational_algebra {{K : Type*}} [Field K] [CharZero K] (xs : Fin {size} → K)
    (hden : ∀ i, originalDenominators xs i ≠ 0)
    (hcommon : eval xs common ≠ 0) :
    ∑ i, originalNumerators xs i / originalDenominators xs i = 0 := by
  have hn := numerator_scaling xs
  have hd := denominator_scaling xs
  have hnorm (i : Fin {m}) : eval xs (denominators i) ≠ 0 := by
    rw [hd i]
    exact mul_ne_zero (scales_ne_zero i) (hden i)
  have h := algebra xs hnorm hcommon
  convert h using 1
  apply Finset.sum_congr rfl
  intro i _
  rw [hn i,hd i,mul_div_mul_left _ _ (scales_ne_zero i)]

#print axioms numerator_scaling
#print axioms denominator_scaling
#print axioms original_rational_algebra
"""


def export(identity, variables, source_sha, output, backend,
           namespace="JonesRec.Ore.Check.A811Quotient", indexed_components=False,
           balanced_originals=False):
    separator = "_C" if indexed_components else ""
    label = f"{identity['direction'].upper()}{separator}{identity['component']}"
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", label):
        raise ValueError("Identity label must be a Lean identifier")
    m, r = len(identity["terms"]), len(variables)
    polys = [identity["denominator"], *identity["cleared_integer_polynomials"]]
    for term in identity["terms"]:
        polys.extend([term["numerator"], term["denominator"]])
    degrees = [max(degree(p, r)[i] for p in polys) for i in range(r)]
    # Remove absent variables; give high-degree variables the small weights.
    order = sorted((i for i in range(r) if degrees[i]), key=lambda i: (-degrees[i], i))
    size = len(order)
    scale = int(identity["integer_clearing_scale"])
    if scale <= 0:
        raise ValueError("Clearing scale must be positive")
    declarations = []
    interned = {}

    def intern(encoded):
        expr = polynomial(encoded, order)
        if expr not in interned:
            name = f"p{len(interned)}"
            interned[expr] = name
            declarations.append(f"def {name} : Expr {size} := {expr}")
        return interned[expr]

    common = intern(identity["denominator"])
    if scale != 1:
        common = f"(.mul (.int {scale}) {common})"
    numerators = [intern(t["numerator"]) for t in identity["terms"]]
    denominators = [intern(t["denominator"]) for t in identity["terms"]]
    cleared = [intern(t) for t in identity["cleared_integer_polynomials"]]
    mass = sum(abs(int(a)) for p in identity["cleared_integer_polynomials"] for _, a, _ in p)
    # The zero-sum circuit keeps its own structural bound, independent of the
    # producer's stated height or degree.  Lean checks both guards itself.
    length_bound = max([0] + [degree(p, r)[i] for p in identity["cleared_integer_polynomials"] for i in order]) + 1
    base = 1 << max(1, mass.bit_length())
    zero_expr = "(.int 0)"
    for name in reversed(cleared):
        zero_expr = f"(.add {name} {zero_expr})"
    names = [line.split()[1] for line in declarations]
    unfolded = ", ".join(["crossTerm", "numerators", "denominators", "cleared", "common", *names, "eval"])
    proof_lines = []
    for i in range(m):
        if backend == "ring":
            proof_lines += [
                f"  · dsimp [{unfolded}]",
                "    ring",
            ]
        else:
            n, d, c = identity["terms"][i]["numerator"], identity["terms"][i]["denominator"], identity["cleared_integer_polynomials"][i]
            cd = degree(identity["denominator"], r)
            budget = max([0] + [max(degree(n, r)[j] + cd[j], degree(c, r)[j] + degree(d, r)[j]) for j in order]) + 1
            term_mass = sum(abs(int(a)) for _, a, _ in n) * scale * sum(abs(int(a)) for _, a, _ in identity["denominator"])
            term_mass += sum(abs(int(a)) for _, a, _ in c) * sum(abs(int(a)) for _, a, _ in d)
            term_base = 1 << max(1, term_mass.bit_length())
            proof_lines += [f"  · exact check_sound _ {budget} {term_base} [{term_base}] 0 (by decide) xs"]
    text = f"""import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-! Exported scalar quotient algebra, {identity['direction']} coordinate {identity['component']}.
Portable input SHA256: {source_sha}
Formal variable order: {', '.join(variables[j] for j in order)}.
No sequence annihilation or boundary assertion follows from this module. -/
namespace {namespace}.{label}
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option exponentiation.threshold 100000000

{chr(10).join(declarations)}

def numerators : Fin {m} → Expr {size} := ![{', '.join(numerators)}]
def denominators : Fin {m} → Expr {size} := ![{', '.join(denominators)}]
def cleared : Fin {m} → Expr {size} := ![{', '.join(cleared)}]
def common : Expr {size} := {common}
def zeroCircuit : Expr {size} := {zero_expr}

theorem cleared_check : check zeroCircuit {length_bound} {base} [{base}] 0 = true := by
  decide

theorem cross_zero {{K : Type*}} [CommRing K] (xs : Fin {size} → K) :
    ∀ i, eval xs (crossTerm (numerators i) (denominators i) common (cleared i)) = 0 := by
  intro i
  fin_cases i
{chr(10).join(proof_lines)}

theorem cleared_sum_zero {{K : Type*}} [CommRing K] (xs : Fin {size} → K) :
    ∑ i, eval xs (cleared i) = 0 := by
  have h := check_sound zeroCircuit {length_bound} {base} [{base}] 0 cleared_check xs
  simpa [zeroCircuit, cleared, Fin.sum_univ_succ, eval] using h

theorem algebra {{K : Type*}} [Field K] (xs : Fin {size} → K)
    (hden : ∀ i, eval xs (denominators i) ≠ 0)
    (hcommon : eval xs common ≠ 0) :
    ∑ i, eval xs (numerators i) / eval xs (denominators i) = 0 :=
  sum_eq_zero_of_cross xs numerators denominators cleared common hden hcommon
    (cross_zero xs) (cleared_sum_zero xs)

#print axioms algebra
end {namespace}.{label}
"""
    binding = original_rational_binding(identity, order, names, size, balanced_originals)
    if binding:
        text = text.replace("\n#print axioms algebra\n", binding + "\n#print axioms algebra\n")
    output.mkdir(parents=True, exist_ok=True)
    target = output / f"{label}.lean"
    target.write_text(text)
    return {"path": str(target), "variables": [variables[j] for j in order],
            "degree_guard": length_bound, "mass_guard": base,
            "source_sha256": source_sha, "backend": backend,
            "kernel_build_passed": False, "ann_all_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, default=DEFAULT_INPUT)
    parser.add_argument("--output", type=Path, default=DEFAULT_OUTPUT)
    parser.add_argument("--identity", help="For example k2_0; omit to export all six")
    parser.add_argument("--backend", choices=("ring", "packed"), default="ring")
    parser.add_argument("--namespace", default="JonesRec.Ore.Check.A811Quotient",
                        help="Namespace for the generated algebra theorems")
    parser.add_argument("--indexed-components", action="store_true",
                        help="Separate numeric row and component indices with _C")
    parser.add_argument("--balanced-originals", action="store_true",
                        help="Balance retained rational expressions and type their exponents as Nat")
    parser.add_argument("--batch-size", type=int,
                        help="Retain several independent namespaces per B<number> module")
    args = parser.parse_args()
    raw = args.input.read_bytes()
    artifact = json.loads(raw)
    if artifact["schema"] != "JonesRec.scalar_quotient.polynomial.v1":
        raise ValueError("Unsupported portable schema")
    selected = [i for i in artifact["identities"] if args.identity is None or
                args.identity == f"{i['direction']}_{i['component']}"]
    if not selected:
        raise ValueError("Requested identity is absent")
    if args.batch_size is not None and args.batch_size < 1:
        parser.error("--batch-size must be positive")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*(\.[A-Za-z_][A-Za-z0-9_]*)*", args.namespace):
        raise ValueError("Namespace must consist of Lean identifiers")
    separator = "_C" if args.indexed_components else ""
    labels = [f"{i['direction'].upper()}{separator}{i['component']}" for i in selected]
    if len(set(labels)) != len(labels):
        raise ValueError("Identity labels collide; use --indexed-components before exporting")
    if any(not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", label) for label in labels):
        raise ValueError("Identity labels must be Lean identifiers")
    source_sha = hashlib.sha256(raw).hexdigest()
    if args.batch_size is None:
        report = [export(i, artifact["variables"], source_sha, args.output, args.backend,
                         args.namespace, args.indexed_components, args.balanced_originals) for i in selected]
    else:
        report = []
        with tempfile.TemporaryDirectory(prefix="jonesrec-quotient-") as folder:
            temporary = Path(folder)
            generated = [export(i, artifact["variables"], source_sha, temporary, args.backend,
                                args.namespace, args.indexed_components, args.balanced_originals) for i in selected]
            pending = []
            for begin in range(0, len(selected), args.batch_size):
                group = generated[begin:begin+args.batch_size]
                imports, bodies = [], []
                for item in group:
                    lines = Path(item["path"]).read_text().splitlines(keepends=True)
                    end = 0
                    while end < len(lines) and lines[end].startswith("import "):
                        if lines[end] not in imports:
                            imports.append(lines[end])
                        end += 1
                    bodies.append("".join(lines[end:]))
                content = "".join(imports) + "\n" + "\n".join(bodies)
                target = args.output / f"B{begin // args.batch_size}.lean"
                pending.append((target, content))
                report.append({"path": str(target), "identities": labels[begin:begin+args.batch_size],
                               "source_sha256": source_sha,
                               "module_sha256": hashlib.sha256(content.encode()).hexdigest(),
                               "backend": args.backend, "kernel_build_passed": False,
                               "ann_all_proved": False})
            # Construct every module before replacing any output.
            args.output.mkdir(parents=True, exist_ok=True)
            for target, content in pending:
                if not target.exists() or target.read_text() != content:
                    target.write_text(content)
    print(json.dumps(report, indent=2))


if __name__ == "__main__":
    main()
