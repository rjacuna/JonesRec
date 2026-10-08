import JonesRec.Character.CharacterPullback

/-!
# An infinite peripheral-preserving family of two-bridge epimorphisms

For odd m and odd r, the presentations of T(2,m*r) and T(2,m) admit
an epimorphism a ↦ a^r, b ↦ b. It preserves the specified meridian and
sends the specified longitude to its r-th power. These are actual word
identities, not conclusions from determinant divisibility. The usual
identification of the peripheral words with those of a torus knot is
stated separately from the algebraic proof.
-/
namespace JonesRec.Character.Torus

def relator (n : ℕ) : FreeGroup Bool :=
  (FreeGroup.of true)^2 * ((FreeGroup.of false)^(2*n+1))⁻¹
abbrev Group (n : ℕ) := PresentedGroup {relator n}
def a (n : ℕ) : Group n := PresentedGroup.of true
def b (n : ℕ) : Group n := PresentedGroup.of false

theorem relation (n : ℕ) : a n ^ 2 = b n ^ (2*n+1) := by
  have h := PresentedGroup.one_of_mem (rels := {relator n}) (Set.mem_singleton (relator n))
  change PresentedGroup.mk {relator n} (relator n) = 1 at h
  simpa [relator, a, b, PresentedGroup.of, map_mul, map_pow, map_inv] using
    eq_of_mul_inv_eq_one h

def meridian (n : ℕ) : Group n := (b n ^ n)⁻¹ * a n
def longitude (n : ℕ) : Group n := a n ^ 2 * (meridian n ^ (2*(2*n+1)))⁻¹

def foldedIndex (n k : ℕ) : ℕ := n+(2*n+1)*k

theorem folded_odd (n k : ℕ) : 2*foldedIndex n k+1=(2*n+1)*(2*k+1) := by
  simp only [foldedIndex]; ring

theorem power_relation (n k : ℕ) : (a n^(2*k+1))^2 = b n^(2*foldedIndex n k+1) := by
  rw [← pow_mul, Nat.mul_comm (2*k+1) 2, pow_mul, relation, ← pow_mul, folded_odd]

def quotient (n k : ℕ) : Group (foldedIndex n k) →* Group n :=
  PresentedGroup.toGroup (f := fun v : Bool => if v then a n^(2*k+1) else b n) (by
    intro r hr
    rcases Set.mem_singleton_iff.mp hr with rfl
    simp only [relator, map_mul, map_pow, map_inv, FreeGroup.lift_apply_of,
      Bool.false_eq_true, ↓reduceIte, power_relation, mul_inv_cancel])

@[simp] theorem quotient_a (n k : ℕ) : quotient n k (a (foldedIndex n k)) = a n^(2*k+1) := by
  exact PresentedGroup.toGroup.of _
@[simp] theorem quotient_b (n k : ℕ) : quotient n k (b (foldedIndex n k)) = b n := by
  exact PresentedGroup.toGroup.of _

theorem odd_power (n k : ℕ) : a n^(2*k+1)=b n^((2*n+1)*k)*a n := by
  rw [pow_add, pow_one, pow_mul, relation, ← pow_mul]

theorem quotient_surjective (n k : ℕ) : Function.Surjective (quotient n k) := by
  apply MonoidHom.range_eq_top.mp
  apply top_unique
  rw [← PresentedGroup.closure_range_of {relator n}]
  apply (Subgroup.closure_le _).2
  rintro _ ⟨v,rfl⟩
  cases v
  · exact ⟨b (foldedIndex n k), quotient_b n k⟩
  · refine ⟨(b (foldedIndex n k)^((2*n+1)*k))⁻¹ * a (foldedIndex n k), ?_⟩
    change quotient n k _ = a n
    simp [odd_power, mul_assoc]

theorem quotient_meridian (n k : ℕ) :
    quotient n k (meridian (foldedIndex n k)) = meridian n := by
  simp only [meridian, map_mul, map_inv, map_pow, quotient_a, quotient_b, odd_power]
  simp only [foldedIndex, pow_add, mul_inv_rev]
  group

theorem central_meridian (n : ℕ) : Commute (a n^2) (meridian n) := by
  apply Commute.mul_right
  · rw [relation]
    exact ((Commute.refl (b n)).pow_pow (2*n+1) n).inv_right
  · exact (Commute.refl (a n)).pow_left 2

theorem quotient_longitude (n k : ℕ) :
    quotient n k (longitude (foldedIndex n k)) = longitude n^(2*k+1) := by
  have hc : Commute (a n^2) ((meridian n^(2*(2*n+1)))⁻¹) :=
    ((central_meridian n).pow_right _).inv_right
  simp only [longitude, map_mul, map_pow, map_inv, quotient_a, quotient_meridian]
  rw [hc.mul_pow]
  simp only [← pow_mul, ← inv_pow]
  rw [show (2*k+1)*2=2*(2*k+1) by omega,
    show 2*(2*foldedIndex n k+1)=(2*(2*n+1))*(2*k+1) by rw [folded_odd]; ring]

/-- In particular, T(2,9) maps to T(2,3), preserving meridians and
cubing the specified longitude. -/
theorem nine_to_three_peripheral :
    quotient 1 1 (meridian 4) = meridian 1 ∧
      quotient 1 1 (longitude 4) = longitude 1^3 :=
  ⟨quotient_meridian 1 1, quotient_longitude 1 1⟩

noncomputable def characterQuotient (K : Type*) [Field K] (n k : ℕ) :
    CharacterRing (Group (foldedIndex n k)) K →ₐ[K] CharacterRing (Group n) K :=
  characterRestriction K (quotient n k)

theorem characterQuotient_surjective (K : Type*) [Field K] (n k : ℕ) :
    Function.Surjective (characterQuotient K n k) :=
  characterRestriction_surjective K _ (quotient_surjective n k)

end JonesRec.Character.Torus

#print axioms JonesRec.Character.Torus.quotient_surjective
#print axioms JonesRec.Character.Torus.quotient_longitude
#print axioms JonesRec.Character.Torus.characterQuotient_surjective
