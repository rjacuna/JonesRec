import JonesRec.Ore.HabiroInverse
import JonesRec.Ore.PlatSource
import JonesRec.Ore.Telescoping

namespace JonesRec.Ore.HabiroSource
noncomputable section
open HabiroInverse
open JonesRec.Engine.Plat
variable {K : Type*} [Field K] [DecidableEq K]

/-- Direct plat source for the sequence on which Hhat acts. -/
def fromPlat (q A : K) (P : Engine.Plat) : ℕ → K :=
  coefficients (node q) (PlatSource.jonesSum A P)

/-- Repository convention q=A⁻⁴, with k starting at zero. -/
def habiroFromPlat (A : K) (P : Engine.Plat) : ℕ → K :=
  fromPlat (A ^ (-4 : ℤ)) A P

/-- All-color inverse-transform bridge to the independently formalized Jones
invariant. Genericity is needed only at the finitely many colors used. -/
theorem fromPlat_eq (q A : K) [QGeneric q] (P : Engine.Plat)
    (hP : Engine.Plat.IsPlatKnot P)
    (hw : ∀ l ∈ P.word, 1 ≤ l.natAbs ∧ l.natAbs + 1 ≤ 2 * P.b)
    (k : ℕ) (hA : A ≠ 0)
    (hq : ∀ i ≤ k, EngineGenericP A P.b i) :
    fromPlat q A P k = ∑ i ∈ Finset.range (k + 1),
      LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA)
        (Recon.jonesPolyP P i) /
        ∏ j ∈ (Finset.range (k + 1)).erase i, (node q i - node q j) := by
  rw [fromPlat, source]
  apply Finset.sum_congr rfl
  intro i hi
  rw [PlatSource.source_eq_jones A P hP hw i hA (hq i (by
    have := Finset.mem_range.mp hi; omega))]

omit [DecidableEq K] in
/-- A checked certificate for the H-source gives an all-index recurrence.
The support representation is discharged here, rather than assumed. -/
theorem recurrence (q : K) [QGeneric q] (F : ℕ → K)
    (r : ℕ) (a boundary : ℕ → ℕ → K)
    (hcertificate : ∀ k i, i < k + r + 1 →
      ∑ j ∈ Finset.range (r + 1), a j k * summand q F (k + j) i =
        boundary k (i + 1) - boundary k i)
    (hend : ∀ k, boundary k (k + r + 1) = boundary k 0) :
    ∀ k, ∑ j ∈ Finset.range (r + 1), a j k * coefficients (node q) F (k + j) = 0 := by
  intro k
  apply Telescoping.recurrence_of_certificate (coefficients (node q) F)
    (summand q F) boundary (fun k => k + r + 1) r 0 a
    (fun n _ i hi => source_bounded q F (n + i) (n + r + 1) (by omega))
    (fun n _ i hi => hcertificate n i hi) (fun n _ => hend n) k (by omega)

#print axioms fromPlat_eq
#print axioms recurrence
end
end JonesRec.Ore.HabiroSource
