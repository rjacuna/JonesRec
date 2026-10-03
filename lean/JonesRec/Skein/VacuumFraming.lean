import JonesRec.TL.Arc

/-!
# Framing normalization for the candidate handlebody vacuum diagram

The actual diagram replay has a mirrored crossing and a curl. This reuses
`X_cup_kink` for the curl scalar and checks the resulting coefficient
normalization. It does not identify that diagram with the boundary curve Z;
that geometric identification remains an independent obligation.
-/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

/-- The direction with crossing parameter `A⁻¹` contributes `-A³`.
The strand arity and cup position are arbitrary. -/
theorem positive_vacuum_curl (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n i : ℕ) (hi : i ≤ n) :
    T.comp (T.X A⁻¹ (n + 2) (i + 1)) (T.cup n i) =
      (-A ^ 3) • T.cup n i := by
  simpa only [inv_zpow', neg_neg, zpow_ofNat] using
    T.X_cup_kink (inv_ne_zero hA) hδ.inv n i hi

/-- The actual projected curl event word is cup at `i+1`, crossing at
`i+1`, cap at `i+1`. The neighboring crossing uses `B=A`, and the
zigzag/loop equations give the same `-A³` scalar. This is the local word
in the checked two-crossing Z-candidate drawing (take `n=1,i=0`). -/
theorem projected_positive_vacuum_curl (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n i : ℕ) (hi : i ≤ n) :
    T.comp (T.cap (n + 1) (i + 1))
      (T.comp (T.X A (n + 3) (i + 1)) (T.cup (n + 1) (i + 1))) =
      (-A ^ 3) • T.id (n + 1) := by
  have hs : A * T.δ + A⁻¹ = -A ^ 3 := by
    rw [hδ]
    simp only [zpow_ofNat, zpow_neg]
    field_simp [hA]
    ring
  rw [T.X_comp, T.e_cup_zig (n + 1) i (by omega),
    T.comp_add_right, T.comp_smul_right, T.comp_smul_right,
    T.loop (n + 1) (i + 1) (by omega), T.zag n i hi,
    smul_smul, ← add_smul, hs]

/-- The mirrored crossing piece, retaining the two puncture seams. -/
noncomputable def mirroredVacuumPiece (T : TLCat.{u} K) (A : K)
    (seamU seamUP : T.End 2) : T.Hom 0 0 :=
  T.comp (T.cap 0 0) (T.comp seamUP
    (T.comp (T.X A 2 1) (T.comp seamU (T.cup 0 0))))

/-- The exact event word of the two-crossing candidate drawing. -/
noncomputable def curledVacuumPiece (T : TLCat.{u} K) (A : K)
    (seamU seamUP : T.End 2) : T.Hom 0 0 :=
  T.comp (T.cap 0 0) (T.comp seamUP
    (T.comp (T.X A 2 1) (T.comp seamU
      (T.comp (T.comp (T.cap 2 1)
        (T.comp (T.X A 4 1) (T.cup 2 1))) (T.cup 0 0)))))

/-- Bind the actual checked local cup/cross/cap pattern to the existing TL
framing proof, without discarding either puncture seam. Identifying the
whole framed piece with boundary Z is still not asserted. -/
theorem curledVacuumPiece_eq (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (seamU seamUP : T.End 2) :
    curledVacuumPiece T A seamU seamUP =
      (-A ^ 3) • mirroredVacuumPiece T A seamU seamUP := by
  unfold curledVacuumPiece mirroredVacuumPiece
  rw [projected_positive_vacuum_curl T A hA hδ 1 0 (by decide)]
  simp only [T.comp_smul_left, T.comp_smul_right, T.id_comp]

/-- The straight smoothing of the actual mirrored crossing event. -/
noncomputable def vacuumStraightSmoothing (T : TLCat.{u} K)
    (seamU seamUP : T.End 2) : T.Hom 0 0 :=
  T.comp (T.cap 0 0) (T.comp seamUP (T.comp seamU (T.cup 0 0)))

/-- Closing one actual puncture seam. The geometric seam must be supplied
from the boundary embedding before this can be called a meridian. -/
noncomputable def punctureClosure (T : TLCat.{u} K) (seam : T.End 2) : T.End 0 :=
  T.comp (T.cap 0 0) (T.comp seam (T.cup 0 0))

/-- Exact local smoothing: the turnback splits into the two closed seams.
This retains their actual stacking and does not replace them by scalars. -/
theorem mirroredVacuumPiece_smoothings (T : TLCat.{u} K) (A : K)
    (seamU seamUP : T.End 2) :
    mirroredVacuumPiece T A seamU seamUP =
      A • vacuumStraightSmoothing T seamU seamUP +
      A⁻¹ • (punctureClosure T seamUP * punctureClosure T seamU) := by
  unfold mirroredVacuumPiece vacuumStraightSmoothing punctureClosure TLCat.X
  rw [T.comp_add_left, T.comp_smul_left, T.comp_smul_left,
    T.one_def, T.id_comp, T.comp_add_right, T.comp_smul_right, T.comp_smul_right,
    T.comp_add_right, T.comp_smul_right, T.comp_smul_right,
    T.e_eq 0 0 le_rfl]
  congr 1
  rw [T.mul_def]
  simp only [T.comp_assoc]

/-- Exact coefficients of the actual curl/crossing projection,
with closed punctures kept as morphisms until their embedding is bound. -/
theorem curledVacuumPiece_smoothings (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (seamU seamUP : T.End 2) :
    curledVacuumPiece T A seamU seamUP =
      (-A ^ 4) • vacuumStraightSmoothing T seamU seamUP +
      (-A ^ 2) • (punctureClosure T seamUP * punctureClosure T seamU) := by
  rw [curledVacuumPiece_eq T A hA hδ, mirroredVacuumPiece_smoothings,
    smul_add, smul_smul, smul_smul]
  have h1 : (-A ^ 3) * A = -A ^ 4 := by ring
  have h2 : (-A ^ 3) * A⁻¹ = -A ^ 2 := by field_simp
  rw [h1, h2]

#print axioms mirroredVacuumPiece_smoothings
#print axioms curledVacuumPiece_smoothings
/-- Applying that curl to the checked mirrored crossing coefficients gives
exactly the candidate Z-vacuum coefficients. The independent geometric
obligation is to identify this framed diagram with Z, not this arithmetic. -/
theorem candidate_Z_vacuum_coefficients (A x xprime y : K) (hA : A ≠ 0) :
    (-A ^ 3) * (A⁻¹ * x * xprime + A * y) =
      -(A ^ 2) * x * xprime - A ^ 4 * y := by
  field_simp [hA]
  ring

end JonesRec.Skein
#print axioms JonesRec.Skein.positive_vacuum_curl
#print axioms JonesRec.Skein.candidate_Z_vacuum_coefficients

#print axioms JonesRec.Skein.projected_positive_vacuum_curl

#print axioms JonesRec.Skein.curledVacuumPiece_eq
