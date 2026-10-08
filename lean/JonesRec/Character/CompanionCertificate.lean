import JonesRec.Ore.CertFp

/-!
The characteristic polynomial of a companion matrix, obtained from the
power basis of the polynomial quotient. This avoids requiring enough field
elements for interpolation and permits small-prime Rabin certificates.
-/

namespace JonesRec.Character.Riley

open Polynomial

theorem charpoly_eq_of_companion {K : Type*} [Field K] {n : ℕ}
    (f : K[X]) (hf : f.Monic) (hd : f.natDegree = n)
    (A : Matrix (Fin n) (Fin n) K)
    (hA : ∀ i j, A i j = if (j : ℕ) + 1 = n then -f.coeff i
      else if (i : ℕ) = (j : ℕ) + 1 then 1 else 0) : A.charpoly = f := by
  subst n
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  have hmin : minpoly K pb.gen = f := by
    simpa [pb, AdjoinRoot.minpoly_root, hf.leadingCoeff] using
      AdjoinRoot.minpoly_powerBasis_gen_of_monic hf
  have hm : Algebra.leftMulMatrix pb.basis pb.gen = A := by
    rw [pb.leftMulMatrix]
    ext i j
    rw [hA]
    simp only [Matrix.of_apply, PowerBasis.minpolyGen_eq, hmin]
    rfl
  have hc := charpoly_leftMulMatrix pb
  rw [hm, hmin] at hc
  exact hc

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.charpoly_eq_of_companion
