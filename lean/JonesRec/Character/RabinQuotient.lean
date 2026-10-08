import JonesRec.Ore.CertFp

/-! Rabin certificates directly in the polynomial quotient. -/
namespace JonesRec.Character.Riley
open Polynomial JonesRec.Ore

noncomputable def residue (p : ℕ) (f a : ℤ[X]) :
    AdjoinRoot (f.map (Int.castRingHom (ZMod p))) :=
  AdjoinRoot.mk _ (a.map (Int.castRingHom (ZMod p)))

theorem residue_mul_of_identity (p : ℕ) (f a b c q h : ℤ[X])
    (hc : a*b = f*q+c+C (p : ℤ)*h) :
    residue p f a * residue p f b = residue p f c := by
  have he := congrArg (residue p f) hc
  simpa [residue] using he

theorem map_eq_of_int_identity (p : ℕ) (a b h : ℤ[X])
    (he : a = b+C (p : ℤ)*h) :
    a.map (Int.castRingHom (ZMod p)) = b.map (Int.castRingHom (ZMod p)) := by
  have hm := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) he
  simpa using hm

theorem irreducible_of_frobenius_quotient {K : Type*} [Field K] [Fintype K]
    [DecidableEq K] (f : K[X]) (hf : f.Monic) (hd : 0 < f.natDegree)
    (hfix : (AdjoinRoot.root f)^(Fintype.card K ^ f.natDegree) = AdjoinRoot.root f)
    (hinv : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ f.natDegree → ∃ v : AdjoinRoot f,
      ((AdjoinRoot.root f)^(Fintype.card K ^ (f.natDegree / ℓ)) - AdjoinRoot.root f)*v = 1) :
    Irreducible f := by
  let pb := AdjoinRoot.powerBasis hf.ne_zero
  let m : AdjoinRoot f →ₐ[K] Matrix (Fin f.natDegree) (Fin f.natDegree) K :=
    Algebra.leftMulMatrix pb.basis
  have hchar : (m (AdjoinRoot.root f)).charpoly = f := by
    exact (charpoly_leftMulMatrix pb).trans (AdjoinRoot.minpoly_powerBasis_gen_of_monic hf)
  apply irreducible_of_frobenius_matrix hd f hf rfl (m (AdjoinRoot.root f)) hchar
  · simpa only [map_pow] using congrArg m hfix
  · intro ℓ hℓ hdiv
    obtain ⟨v,hv⟩ := hinv ℓ hℓ hdiv
    have hm := congrArg m hv
    simp only [map_mul, map_sub, map_pow, map_one] at hm
    exact (Matrix.isUnit_det_of_right_inverse hm).ne_zero

end JonesRec.Character.Riley

#print axioms JonesRec.Character.Riley.irreducible_of_frobenius_quotient
#print axioms JonesRec.Character.Riley.residue_mul_of_identity
#print axioms JonesRec.Character.Riley.map_eq_of_int_identity
