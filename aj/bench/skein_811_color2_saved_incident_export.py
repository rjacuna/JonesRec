"""Bind the retained first-axis M1 literals to the actual incident matrix.

Only the sixteen already saved entries are exported. The resulting Lean
proofs use rational algebra and actual QGeneric guards, not a supplied
transport or annihilation premise. Run the emitted module with memory_guard.
"""
import hashlib
import json
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
OUT = ROOT / "out/holonomic_source/parallel_811"
NAME = "K811Color2FirstAxisSavedIncident811"
PACKET_SHA = "90f758921a08bd2895ad7765eaab4dcd63d9f759f05f9482563bbc867523a5b4"


def key(terms):
    return tuple(sorted((tuple(e), Fraction(int(a), int(b))) for e, a, b in terms))


def polynomial(terms):
    monomials = []
    for exponents, numerator, denominator in terms:
        if len(exponents) != 4 or any(type(e) is not int or e < 0 for e in exponents):
            raise ValueError("invalid saved matrix monomial")
        if int(denominator) != 1:
            raise ValueError("expected original joint integer polynomial")
        term = f"({int(numerator)} : K)"
        for variable, exponent in zip(["v", "N", "X", "Y"], exponents):
            if exponent:
                term += f" * {variable}^{exponent}"
        monomials.append(term)
    return " + ".join(monomials) or "(0 : K)"


def main():
    packet_path = OUT / "skein_811_color2_first_axis_moving_pole_bundle.json"
    raw = packet_path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PACKET_SHA:
        raise ValueError("immutable saved first-axis bundle changed")
    packet = json.loads(raw)
    guards = json.loads((OUT / "skein_811_color2_first_axis_all_guard_factors.json").read_text())
    if packet["variables"] != ["v", "N", "X", "Y"]:
        raise ValueError("saved matrix variable order changed")
    matrix = packet["incident_M1_4x4"]
    if len(matrix) != 4 or any(len(row) != 4 for row in matrix):
        raise ValueError("saved matrix shape changed")
    lines = [
        "import JonesRec.Skein.K811Color2FirstAxisIncidentFlat811",
        "import JonesRec.Skein.K811Color2FirstAxisFactorDomain811",
        f"/-! Literal M1 from bundle SHA256 {PACKET_SHA}.",
        "No new physical readout is computed. All first-pair coordinates are retained. -/",
        f"namespace JonesRec.Skein.{NAME}",
        "open K811Color2FirstAxisIncidentFlat811 K811Color2FirstAxisFactorDomain811",
        "open Holonomic.Boundary13State811 (tailBits)",
        "noncomputable section", "variable {K : Type*} [Field K]",
        "set_option maxHeartbeats 2000000", "set_option maxRecDepth 100000",
    ]
    for i in range(4):
        for j in range(4):
            for role in ["numerator", "denominator"]:
                lines.append(f"def {role}{i}{j} (v N X Y : K) : K := {polynomial(matrix[i][j][role])}")
    for role in ["numerator", "denominator"]:
        rows = ["![" + ", ".join(f"{role}{i}{j} v N X Y" for j in range(4)) + "]" for i in range(4)]
        lines.append(f"def {role} (v N X Y : K) : Matrix (Fin 4) (Fin 4) K := ![" + ", ".join(rows) + "]")
    lines += [
        "def savedIncident (v N X Y : K) : Matrix (Fin 4) (Fin 4) K :=",
        "  fun i j => numerator v N X Y i j / denominator v N X Y i j",
        "theorem denominator_nonzero (v N X Y : K)",
        "    (hF : ∀ r, factorValue v N X Y r ≠ 0) (i j : Fin 4) :",
        "    denominator v N X Y i j ≠ 0 := by", "  fin_cases i <;> fin_cases j",
    ]
    for i in range(4):
        for j in range(4):
            matches = [r for r in guards["original_guard_rows"]
                       if key(r["original"]) == key(matrix[i][j]["denominator"])]
            if i == 0 and j == 0:
                unit, factors = 1, [[3, 1], [0, 1]]
            elif matches:
                unit, factors = int(matches[0]["unit"][0]), matches[0]["factors"]
                if int(matches[0]["unit"][1]) != 1:
                    raise ValueError("unexpected noninteger denominator unit")
            else:
                raise ValueError(f"missing original denominator factor recipe {i},{j}")
            product = f"({unit} : K)"
            proof = f"(by norm_num : ({unit} : K) ≠ 0)"
            for factor, exponent in factors:
                product += f" * (factorValue v N X Y {factor})^{exponent}"
                proof = f"(mul_ne_zero {proof} (pow_ne_zero {exponent} (hF {factor})))"
            lines += [
                f"  · change denominator{i}{j} v N X Y ≠ 0",
                f"    have he : denominator{i}{j} v N X Y = {product} := by",
                f"      simp [denominator{i}{j}" + (",factorValue" if factors else "") + "] <;> ring",
                "    rw [he]", f"    exact {proof}",
            ]
    lines += [
        "private theorem triple_fraction (a b c d e f x y : K)",
        "    (hb : b ≠ 0) (hd : d ≠ 0) (hf : f ≠ 0) (hy : y ≠ 0)",
        "    (hcross : x*(b*d*f) = (a*c*e)*y) :",
        "    x/y = a/b * (c/d) * (e/f) := by",
        "  rw [div_mul_div_comm,div_mul_div_comm]",
        "  exact (div_eq_div_iff hy (mul_ne_zero (mul_ne_zero hb hd) hf)).2 hcross",
        "theorem saved_incident_alias (v N X Y : K)",
        "    (hF : ∀ r, factorValue v N X Y r ≠ 0) (hX : X ≠ 0)",
        "    (hS : v^2-1 ≠ 0) (i j : Fin 4) :",
        "    savedIncident v N X Y i j =",
        "      firstMatrix v N X Y (tailBits i).1 (tailBits i).2 (tailBits j).1 (tailBits j).2 := by",
        "  have hv : v ≠ 0 := hF 9", "  have hN : N ≠ 0 := hF 8",
        "  have hmixed : v^4*N^2*X-1 ≠ 0 := hF 0",
        "  have hself : v^2*X-1 ≠ 0 := hF 4",
        "  have hinterior : N^2-X ≠ 0 := sub_ne_zero.mpr (sub_ne_zero.mp (hF 3)).symm",
        "  have hcolor : v^6*N^4-1 ≠ 0 := by",
        "    have he : v^6*N^4-1 = (v^3*N^2-1)*(v^3*N^2+1) := by ring",
        "    rw [he]", "    exact mul_ne_zero (hF 5) (hF 6)",
        "  fin_cases i <;> fin_cases j",
    ]
    index_num = "-N^2*X^2*(v^2-1)^4"
    index_den = "(v^2*X-1)^2*(N^2-X)*(v^4*N^2*X-1)"
    index_ne = "mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hself) hinterior) hmixed"
    leaf_den = "N^2*X*v*(v^2-1)^2"
    leaf_ne = "mul_ne_zero (mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hN) hX) hv) (pow_ne_zero 2 hS)"
    leaf_entries = {
        (0,0): ("-v*(v^2*X-1)", "(v^2-1)^2", "pow_ne_zero 2 hS"),
        (0,1): ("(v^2*N^2-1)*(v^2*N^2-X)", leaf_den+"*(v^6*N^4-1)", f"mul_ne_zero ({leaf_ne}) hcolor"),
        (1,1): ("(v^2*N^2-X)*(v^4*N^2*X-1)", leaf_den, leaf_ne),
    }
    node_entries = {
        (0,0): ("-v*(v^2*X-1)*(v^2*X*Y-1)", "X*(v^2-1)^2", "mul_ne_zero hX (pow_ne_zero 2 hS)"),
        (0,1): ("-v^5*(v^2*N^2-1)*(v^2*N^2-X)*(v^2*N^2-Y)", "(v^2-1)^2*(v^6*N^4-1)", "mul_ne_zero (pow_ne_zero 2 hS) hcolor"),
        (1,1): ("(v^2*N^2-X)*(v^4*N^2*X-1)", leaf_den, leaf_ne),
    }
    for i in range(4):
        for j in range(4):
            leaf_entry = leaf_entries.get((i//2,j//2))
            node_entry = node_entries.get((i%2,j%2))
            if leaf_entry is None or node_entry is None:
                lines += [f"  · simp [savedIncident,numerator,denominator,numerator{i}{j},denominator{i}{j},",
                          "      firstMatrix,leaf,node,Holonomic.ChannelState811.upper,tailBits]"]
                continue
            cn, cd, cne = leaf_entry
            en, ed, ene = node_entry
            lines += [
                f"  · have hd := denominator_nonzero v N X Y hF ({i} : Fin 4) ({j} : Fin 4)",
                f"    change denominator{i}{j} v N X Y ≠ 0 at hd",
                f"    change numerator{i}{j} v N X Y / denominator{i}{j} v N X Y =",
                f"      (({index_num}) / ({index_den})) * (({cn}) / ({cd})) * (({en}) / ({ed}))",
                f"    apply triple_fraction _ _ _ _ _ _ _ _ ({index_ne}) ({cne}) ({ene}) hd",
                f"    unfold numerator{i}{j} denominator{i}{j}",
                "    ring",
            ]
    lines += [
        "theorem actual_saved_incident (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)",
        "    (h1 : k1 < n) (h2 : k2 ≤ n) (i j : Fin 4) :",
        "    savedIncident v (v^n) ((v^k1)^2) ((v^k2)^2) i j =",
        "      K811Color2FirstAxisVectorTransport811.incident v (v^n) (v^k1) (v^k2)",
        "        (tailBits i).1 (tailBits i).2 (tailBits j).1 (tailBits j).2 := by",
        "  rw [saved_incident_alias v (v^n) ((v^k1)^2) ((v^k2)^2)",
        "    (actual_factor_nonzero v n k1 k2 h1 h2)",
        "    (pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero))",
        "    (QSeries.RacahNewton.power_minus_ne v 2 (by omega))]",
        "  rw [actual_first_matrix v n k1 k2 h1]",
        "#print axioms denominator_nonzero", "#print axioms saved_incident_alias",
        "#print axioms actual_saved_incident", "end", f"end JonesRec.Skein.{NAME}",
    ]
    destination = ROOT / f"lean/JonesRec/Skein/{NAME}.lean"
    source = "\n".join(lines) + "\n"
    if destination.exists() and destination.read_text() != source:
        raise ValueError("preserve existing saved-incident proof source")
    destination.write_text(source)
    print(json.dumps(dict(path=str(destination.relative_to(ROOT)),
                          sha256=hashlib.sha256(source.encode()).hexdigest(),
                          saved_entries=16, kernel_checked=False)))


if __name__ == "__main__":
    main()
