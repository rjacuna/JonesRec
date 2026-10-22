import JonesRec.SkeinUV.AffineSeparation
import JonesRec.SkeinUV.ProducerAffineScalar

/-! Checked rational certificates remain valid in one derived specialization
chamber. Polynomial support separation proves every denominator nonzero;
regularity is no longer an assumption supplied by an exporter. -/
namespace JonesRec.SkeinUV.Producer.Affine
open RationalReplay RationalReplay.Wire
noncomputable section

def keyLabel (k : RationalReplay.Key) : Label := ⟨k.2.1,k.2.2,k.1⟩

def keySpecialization (a b : ℤ) : RationalReplay.Key →+ RationalReplay.Key where
  toFun k := ((keyLabel k).evaluate a b,0,0)
  map_zero' := by simp [keyLabel,Label.evaluate]
  map_add' x y := by
    simp only [keyLabel,Label.evaluate,Prod.fst_add,Prod.snd_add]
    congr 1 <;> ring

def specializePolynomial (a b : ℤ) : Poly →+* Poly :=
  AddMonoidAlgebra.mapDomainRingHom ℚ (keySpecialization a b)

theorem evaluate_specialization (a b : ℤ) :
    evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)=
      formalMap.comp (specializePolynomial a b) := by
  rw [← Formal.eval_eq]
  apply AddMonoidAlgebra.ringHom_ext
  · intro q
    change _ = (evalPoly _ Formal.A Formal.u Formal.v)
      (AddMonoidAlgebra.mapDomain (keySpecialization a b) (AddMonoidAlgebra.single 0 q))
    simp [AddMonoidAlgebra.mapDomain_single,evalPoly,AddMonoidAlgebra.liftNCRingHom_single,powers]
  · intro k
    change (evalPoly _ Formal.A (Formal.A^a) (Formal.A^b)) (AddMonoidAlgebra.single k 1) =
      (evalPoly _ Formal.A Formal.u Formal.v)
        (AddMonoidAlgebra.mapDomain (keySpecialization a b) (AddMonoidAlgebra.single k 1))
    simp [AddMonoidAlgebra.mapDomain_single,evalPoly,AddMonoidAlgebra.liftNCRingHom_single,
      powers,keySpecialization,keyLabel,Label.evaluate,Units.val_zpow_eq_zpow_val,
      ← zpow_mul]
    rw [← zpow_add₀ (Units.ne_zero Formal.A),← zpow_add₀ (Units.ne_zero Formal.A)]
    congr 1
    ring

private theorem polynomial_ne_zero_of_separation (p : Poly) (hp : p≠0) (a b : ℤ)
    (hinj : Set.InjOn (keySpecialization a b) (↑p.coeff.support)) :
    specializePolynomial a b p≠0 := by
  intro h
  have hh : Finsupp.mapDomain (keySpecialization a b) p.coeff=0 :=
    congrArg AddMonoidAlgebra.coeff h
  have he := Finsupp.mapDomain_injOn (M := ℚ) (↑p.coeff.support : Set RationalReplay.Key) hinj
  have hz : p.coeff=0 := he (by simp) (by simp) (by simpa using hh)
  exact hp (AddMonoidAlgebra.coeff_injective hz)

/-- A finite family of nonzero Laurent polynomials has no specialization
poles in a single derived chamber. The parameter A remains indeterminate. -/
theorem polynomials_nonzero_eventually (polys : List Poly) (hn : ∀ p ∈ polys, p≠0) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low, ∀ p ∈ polys,
      evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b) p≠0 := by
  let labels := polys.flatMap fun p => p.coeff.support.toList.map keyLabel
  obtain ⟨B,hB⟩ := labels_separate_eventually labels
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB b hb
  refine ⟨low,fun a ha p hp => ?_⟩
  rw [evaluate_specialization,RingHom.comp_apply]
  apply (map_ne_zero_iff formalMap (IsFractionRing.injective Poly FormalField)).mpr
  apply polynomial_ne_zero_of_separation p (hn p hp) a b
  intro x hx y hy hxy
  have hlabel (k : RationalReplay.Key) (hk : k ∈ p.coeff.support) : keyLabel k ∈ labels := by
    simp only [labels,List.mem_flatMap,List.mem_map,Finset.mem_toList]
    exact ⟨p,hp,k,hk,rfl⟩
  have he : keyLabel x=keyLabel y := hlow a ha _ (hlabel x hx) _ (hlabel y hy)
    (congrArg Prod.fst hxy)
  rcases x with ⟨x1,x2,x3⟩
  rcases y with ⟨y1,y2,y3⟩
  simp only [keyLabel,Label.mk.injEq] at he
  exact Prod.ext he.2.2 (Prod.ext he.1 he.2.1)

/-- Acceptance itself supplies every denominator guard at specialization;
this includes all intermediate inversions, not just the final fraction. -/
theorem certificate_regular_eventually (c : Wire.Certificate) (hc : c.check=true) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      c.RegularAt (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)) := by
  have hformal := c.check_regular formalMap (IsFractionRing.injective Poly FormalField) hc
  have hn : ∀ p ∈ c.denominators, polynomial p≠0 := by
    intro p hp hz
    have h := (c.regular_iff_denominators formalMap).mp hformal p hp
    exact h (by rw [hz,map_zero])
  obtain ⟨B,hB⟩ := polynomials_nonzero_eventually (c.denominators.map polynomial)
    (by simpa only [List.forall_mem_map] using hn)
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB b hb
  refine ⟨low,fun a ha => (c.regular_iff_denominators _).mpr ?_⟩
  intro p hp
  exact hlow a ha _ (List.mem_map.mpr ⟨p,hp,rfl⟩)

theorem certificate_checked_eventually (c : Wire.Certificate) (e : RationalReplay.Expr)
    (hc : c.checkAgainst e=true) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      c.report.decode.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))=
        e.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b)) := by
  obtain ⟨B,hB⟩ := certificate_regular_eventually c (Bool.and_eq_true_iff.mp hc).1
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB b hb
  exact ⟨low,fun a ha => c.checked_expression e _ hc (hlow a ha)⟩

private theorem formalPower (n : ℤ) :
    (Formal.A:FormalField)^n=formalMap (AddMonoidAlgebra.single (n,0,0) 1) := by
  change (Formal.A:FormalField)^n=(Formal.generators (.ofAdd (n,0,0)):FormalField)
  rw [Formal.generators_decompose]
  simp [Units.val_zpow_eq_zpow_val]

private theorem formalPower_ne_one (n : ℤ) (hn : n≠0) :
    (Formal.A:FormalField)^n≠1 := by
  intro h
  rw [formalPower] at h
  have hp : AddMonoidAlgebra.single (n,0,0) (1:ℚ)=(1:Poly) :=
    IsFractionRing.injective Poly FormalField (by simpa only [formalMap,map_one] using h)
  have he := congrArg (fun p : Poly => p.coeff (n,0,0)) hp
  have hk : ((n,0,0):RationalReplay.Key)≠0 := fun h => hn (congrArg Prod.fst h)
  simp [AddMonoidAlgebra.coeff_single,AddMonoidAlgebra.one_def,Finsupp.single_apply,hk] at he

private theorem formal_factorial (n : ℕ) : quantumFactorial Formal.A n≠0 := by
  apply quantumFactorial_ne_zero_of_powers Formal.A n n le_rfl
  intro k hk _
  exact formalPower_ne_one _ (by omega)

private theorem formal_balanced (n : ℕ) (hn : 1≤n) : balanced Formal.A n≠0 :=
  balanced_ne_zero_of_power Formal.A n (formalPower_ne_one _ (by omega))

private theorem formal_denominator :
    (Formal.A:FormalField)^2-(Formal.A:FormalField)^(-2:ℤ)≠0 := by
  intro h
  have he := congrArg (fun x : FormalField => x*(Formal.A:FormalField)^(2:ℤ)) (sub_eq_zero.mp h)
  rw [zpow_neg,inv_mul_cancel₀ (zpow_ne_zero _ (Units.ne_zero Formal.A))] at he
  apply formalPower_ne_one 4 (by norm_num)
  simpa only [show (4:ℤ)=2+2 from rfl,zpow_add₀ (Units.ne_zero Formal.A),zpow_ofNat] using he

/-- A checked exported scalar, bound to the actual source lookup, has the
native coefficient as its specialization. Neither regularity nor a scalar
correctness equality is a premise. -/
theorem checked_recouple_eventually (s : AffineRacah.Input) (r : AffineRacah.Bounds s)
    (color root : Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate) (c : Wire.Certificate)
    (hbound : bounds s.a s.b s.i s.c s.d s.j=some r)
    (hadm : (admissible s.a s.b s.i && admissible s.c s.d s.i &&
      admissible s.a s.d s.j && admissible s.b s.c s.j)=true)
    (hchecked : checkedTable color root bounds table
      (.recouple s.a s.b s.i s.c s.d s.j)=some c)
    (hn : ∀ l ∈ s.colors, l.LexNonnegative) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ low : ℤ, ∀ a ≥ low,
      c.report.decode.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^a) (Formal.A^b))=
        Engine.recouple (Formal.A:FormalField)
          (AffineRacah.natAt s.a a b) (AffineRacah.natAt s.b a b) (AffineRacah.natAt s.i a b)
          (AffineRacah.natAt s.c a b) (AffineRacah.natAt s.d a b) (AffineRacah.natAt s.j a b) := by
  obtain ⟨e,hs,hc⟩ : ∃ e, spec color root bounds
      (.recouple s.a s.b s.i s.c s.d s.j)=some e ∧ c.checkAgainst e=true := by
    unfold checkedTable at hchecked
    cases hs : spec color root bounds (.recouple s.a s.b s.i s.c s.d s.j) with
    | none => simp [hs] at hchecked
    | some e =>
      cases ht : table (.recouple s.a s.b s.i s.c s.d s.j) with
      | none => simp [hs,ht] at hchecked
      | some c' =>
        by_cases h : c'.checkAgainst e=true
        · simp [hs,ht,h] at hchecked
          subst c
          exact ⟨e,rfl,h⟩
        · simp [hs,ht,h] at hchecked
  obtain ⟨B,hB⟩ := chamber_and _ _ (certificate_checked_eventually c e hc)
    (recouple_spec_eventually s r color root bounds e hbound hadm hs hn
      (algebraMap ℚ FormalField) Formal.A formal_factorial formal_denominator formal_balanced)
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB b hb
  exact ⟨low,fun a ha => (hlow a ha).1.trans (hlow a ha).2⟩

/-- Public forms of the generic-parameter regularity facts, for complete
producer specialization proofs. -/
theorem formal_factorial_nonzero (n : ℕ) : quantumFactorial Formal.A n≠0 := formal_factorial n

theorem formal_balanced_nonzero (n : ℕ) (hn : 1≤n) : balanced Formal.A n≠0 := formal_balanced n hn

theorem formal_quantum_denominator_nonzero :
    (Formal.A:FormalField)^2-(Formal.A:FormalField)^(-2:ℤ)≠0 := formal_denominator

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.certificate_checked_eventually

#print axioms JonesRec.SkeinUV.Producer.Affine.checked_recouple_eventually
