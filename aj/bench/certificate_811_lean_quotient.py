"""Export the six scalar quotient transport identities for Lean's kernel.

The portable producer is an oracle.  Its proposed common denominator and
cleared numerators are checked independently in Lean, with original
denominator conditions explicit.  This certifies algebra, not Jones AnnAll.
"""
from __future__ import annotations

import argparse
import hashlib
import json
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


def export(identity, variables, source_sha, output, backend,
           namespace="JonesRec.Ore.Check.A811Quotient"):
    label = f"{identity['direction'].upper()}{identity['component']}"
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
    args = parser.parse_args()
    raw = args.input.read_bytes()
    artifact = json.loads(raw)
    if artifact["schema"] != "JonesRec.scalar_quotient.polynomial.v1":
        raise ValueError("Unsupported portable schema")
    selected = [i for i in artifact["identities"] if args.identity is None or
                args.identity == f"{i['direction']}_{i['component']}"]
    if not selected:
        raise ValueError("Requested identity is absent")
    print(json.dumps([export(i, artifact["variables"], hashlib.sha256(raw).hexdigest(),
                             args.output, args.backend, args.namespace) for i in selected], indent=2))


if __name__ == "__main__":
    main()
