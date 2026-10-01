import JonesRec.Ore.Sys.WitnessComp
import JonesRec.Ore.PackedNat

/-!
# Packed inverse certificates for the system witness

The computed orbit matrix must still be identified with the supplied residues.
Packing an arbitrary invertible matrix is not sufficient to exclude a class.
This bridge retains that equality as an explicit proof obligation.
-/
namespace JonesRec.Ore.Sys
open Polynomial Matrix

theorem det_witnessM_ne_zero_of_packed
    {p : ℕ} [Fact p.Prime] {k' n : ℕ}
    {rv : ℕ → ZMod p → ZMod p} {numv denv Dv iv : ZMod p → ZMod p}
    {g x₀ : ZMod p} {d : ℕ} {r : ℕ → (ZMod p)[X]} {num den D : (ZMod p)[X]}
    (hiv : ∀ a, iv a = a⁻¹) (hrv : ∀ l y, rv l y = (r l).eval y)
    (hnum : ∀ y, numv y = num.eval y) (hden : ∀ y, denv y = den.eval y)
    (hDv : ∀ y, Dv y = D.eval y)
    (base : ℕ)
    (A B : Matrix (Fin (subsL (k' + 1) n).length) (Fin (subsL (k' + 1) n).length) ℕ)
    (pa pc : Fin (subsL (k' + 1) n).length → ℕ)
    (hA : A.map (Nat.cast : ℕ → ZMod p) =
      toMat _ (witnessML k' n rv numv denv Dv iv g x₀ d))
    (hpa : ∀ i, pa i = Nat.ofDigits base (List.ofFn (A i)))
    (hpc : ∀ j, pc j = Nat.ofDigits base (List.ofFn (fun i => B i j)).reverse)
    (hbound : ∀ i j, (List.ofFn (A i)).sum *
      PackedNat.maxCoeff (List.ofFn (fun k => B k j)).reverse < base)
    (hcheck : ∀ i j, (pa i * pc j / base ^ ((subsL (k' + 1) n).length - 1)) % base % p =
      (1 : Matrix (Fin (subsL (k' + 1) n).length) (Fin (subsL (k' + 1) n).length) ℕ) i j % p) :
    (witnessM r n (k' + 1) num den D g x₀ d).det ≠ 0 := by
  have h := PackedNat.det_ne_zero_of_packed p base _ A B pa pc hpa hpc hbound hcheck
  rw [hA, toMat_witnessML hiv hrv hnum hden hDv, det_submatrix_equiv_self] at h
  exact h

#print axioms det_witnessM_ne_zero_of_packed
end JonesRec.Ore.Sys
