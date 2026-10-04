"""Bind the retained 13-by-4 first-axis basis to actual weighted states.

These literal coefficients already exist in the immutable moving-pole
bundle. The proof covers all natural first-index values, including endpoints;
it does not extend the strict-domain incident transport to those endpoints.
"""
import hashlib
import json
from pathlib import Path
from skein_811_color2_saved_incident_export import PACKET_SHA, polynomial

ROOT = Path(__file__).resolve().parents[2]
NAME = "K811Color2FirstAxisSavedBasis811"


def main():
    path = ROOT / "out/holonomic_source/parallel_811/skein_811_color2_first_axis_moving_pole_bundle.json"
    raw = path.read_bytes()
    if hashlib.sha256(raw).hexdigest() != PACKET_SHA:
        raise ValueError("immutable first-axis bundle changed")
    packet = json.loads(raw)
    rows = packet["basis13x4"]
    if len(rows) != 13 or any(len(row) != 4 for row in rows):
        raise ValueError("saved basis shape changed")
    catalog, codes = [], []
    for row in rows:
        encoded = []
        for fraction in row:
            if fraction not in catalog:
                catalog.append(fraction)
            encoded.append(catalog.index(fraction))
        codes.append(encoded)
    lines = [
        "import JonesRec.Skein.K811Color2FirstAxisVectorTransport811",
        "import JonesRec.Holonomic.Boundary13State811",
        f"/-! Complete saved basis, bundle SHA256 {PACKET_SHA}. -/",
        f"namespace JonesRec.Skein.{NAME}",
        "open Holonomic.Boundary13State811 (tailBits incident shape)",
        "open scoped BigOperators", "noncomputable section",
        "variable {K : Type*} [Field K]",
        "set_option maxHeartbeats 2000000", "set_option maxRecDepth 100000",
    ]
    for code, fraction in enumerate(catalog):
        lines.append(f"def literal{code} (v N X Y : K) : K := ({polynomial(fraction['numerator'])}) / ({polynomial(fraction['denominator'])})")
    literal_rows = ["![" + ", ".join(f"literal{code} v N X Y" for code in row) + "]" for row in codes]
    lines += [
        "def savedBasis (v N X Y : K) : Matrix (Fin 13) (Fin 4) K := ![" + ", ".join(literal_rows) + "]",
        "private theorem inverse_shape (A X : K) (hA : A ≠ 0) :",
        "    A/(-1+A*X) = 1/(X-1/A) := by",
        "  calc",
        "    A/(-1+A*X) = 1/((-1+A*X)/A) := by simp only [one_div,inv_div]",
        "    _ = _ := by congr 1; field_simp [hA]; ring",
        "theorem saved_basis_alias (v N X Y : K) (hv : v ≠ 0) (hN : N ≠ 0)",
        "    (i : Fin 13) (j : Fin 4) :",
        "    savedBasis v N X Y i j = if tailBits j = incident i then shape v N X i else 0 := by",
        "  have hp : literal2 v N X Y = 1/(X-1/(v^4*N^2)) := by",
        "    simpa [literal2] using inverse_shape (v^4*N^2) X",
        "      (mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN))",
        "  have hs : literal4 v N X Y = 1/(X-1/v^2) := by",
        "    simpa [literal4] using inverse_shape (v^2) X (pow_ne_zero _ hv)",
        "  have hsq : literal5 v N X Y = 1/(X-1/v^2)^2 := by",
        "    have he : (1 : K) + (-2 : K)*v^2*X + v^4*X^2 = (-1+v^2*X)^2 := by ring",
        "    have hn : v^4 = (v^2)^2 := by ring",
        "    unfold literal5", "    simp only [one_mul,pow_one]",
        "    rw [he,hn,← div_pow,inverse_shape (v^2) X (pow_ne_zero _ hv)]",
        "    simp only [div_pow,one_pow]",
        "  fin_cases i <;> fin_cases j <;>",
        "    simp [savedBasis,tailBits,incident,shape,literal0,literal1,literal3,hp,hs,hsq]",
        "theorem actual_saved_basis (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)",
        "    (i : Fin 13) (j : Fin 4) :",
        "    savedBasis v (v^n) ((v^k1)^2) ((v^k2)^2) i j =",
        "      if tailBits j = incident i then shape v (v^n) ((v^k1)^2) i else 0 := by",
        "  exact saved_basis_alias _ _ _ _ Ore.QGeneric.ne_zero",
        "    (pow_ne_zero _ Ore.QGeneric.ne_zero) i j",
        "/-- Every saved basis row contracts the actual four first-pair coordinates",
        "to its genuine weighted boundary13 source, without a transition premise. -/",
        "theorem actual_saved_basis_state (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)",
        "    (i : Fin 13) (t : Fin 4) :",
        "    (∑ j : Fin 4, savedBasis v (v^n) ((v^k1)^2) ((v^k2)^2) i j *",
        "      Holonomic.WeightedChannelState811.state v n k1 k2 k3",
        "        (Holonomic.FirstAxisSourceRow811.coord",
        "          (tailBits j).1 (tailBits j).2 (tailBits t).1 (tailBits t).2)) =",
        "      Holonomic.Boundary13State811.state v n k1 k2 k3 (i,t) := by",
        "  simp_rw [actual_saved_basis v n k1 k2]",
        "  fin_cases i <;> simp [Fin.sum_univ_succ,tailBits,incident,",
        "    Holonomic.Boundary13State811.state,Holonomic.Boundary13State811.coordinate,",
        "    Holonomic.FirstAxisSourceRow811.coord]",
        "#print axioms saved_basis_alias", "#print axioms actual_saved_basis",
        "#print axioms actual_saved_basis_state", "end", f"end JonesRec.Skein.{NAME}",
    ]
    source = "\n".join(lines) + "\n"
    destination = ROOT / f"lean/JonesRec/Skein/{NAME}.lean"
    if destination.exists() and destination.read_text() != source:
        raise ValueError("preserve existing saved basis source")
    destination.write_text(source)
    print(json.dumps(dict(path=str(destination.relative_to(ROOT)),
                          sha256=hashlib.sha256(source.encode()).hexdigest(),
                          saved_entries=52, unique_fractions=len(catalog),
                          kernel_checked=False)))


if __name__ == "__main__":
    main()
