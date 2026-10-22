import JonesRec.TL.Arc

/-! Framing-corrected enhancement in the existing native TL category.

R1, R2 and R3 are already theorems of that category. A linear exterior
context retains every unaffected strand, puncture and inserted basis link.
The theorem below composes any finite sequence of these local replacements;
it does not assume equality of the initial and final evaluations.

This is the native semantic certificate format. A Python graph replay must
still supply these typed local replacements at its actual faces. No theorem
below identifies a zero winding tuple with an arbitrary null-homotopic path.
-/
namespace JonesRec.SkeinUV.Enhancement
open TLC TLC.TLCat
universe u
variable {K : Type*} [Field K] (T : TLCat.{u} K)
variable {M : Type*} [AddCommGroup M] [Module K M]

/-- The stored multiplier and the remaining diagram's native value. -/
abbrev State (K M : Type*) := K × M

def value (s : State K M) : M := s.1 • s.2

/-- Native, context-preserving replacements. Both R1 signs update the
multiplier by exactly the scalar of the removed curl. R2 and R3 keep it. -/
inductive Step : State K M → State K M → Prop
  | r1 (c : K) (B : K) (hB : B ≠ 0) (hδ : T.HδB B)
      (n i : ℕ) (hi : i ≤ n) (close : T.Hom n (n+2) →ₗ[K] M) :
      Step (c, close (T.comp (T.X B (n+2) (i+1)) (T.cup n i)))
        (c * (-B^(-3:ℤ)), close (T.cup n i))
  | r2 (c : K) (B : K) (hB : B ≠ 0) (hδ : T.HδB B)
      (n i : ℕ) (hi : 1 ≤ i) (hin : i < n) (close : T.End n →ₗ[K] M) :
      Step (c, close (T.X B n i * T.X B⁻¹ n i)) (c, close 1)
  | r3 (c : K) (B : K) (hB : B ≠ 0) (hδ : T.HδB B)
      (n k a b d : ℕ) (h : k+a+b+d ≤ n) (close : T.End n →ₗ[K] M) :
      Step (c, close (T.Xab B n (k+d) a b * T.Xab B n k a d * T.Xab B n (k+a) b d))
        (c, close (T.Xab B n k b d * T.Xab B n (k+b) a d * T.Xab B n k a b))

/-- The exterior is unchanged, including all independently placed insertions. -/
theorem Step.preserves {s t : State K M} (h : Step T s t) : value s=value t := by
  cases h with
  | r1 c B hB hδ n i hi close =>
    simp only [value,T.X_cup_kink hB hδ n i hi,map_smul,smul_smul]
  | r2 c B hB hδ n i hi hin close =>
    unfold value
    rw [T.X_mul_X_inv hB hδ n i hi hin]
  | r3 c B hB hδ n k a b d h close =>
    unfold value
    rw [T.Xab_YB hB hδ n k a b d h]

/-- A finite semantic replay; it may contain arbitrarily many reductions. -/
abbrev Trace := Relation.ReflTransGen (Step (M := M) T)

/-- Whole-sequence correctness, with the accumulated framing multiplier.
No final-value equality or per-sequence invariant is a hypothesis. -/
theorem Trace.preserves {s t : State K M} (h : Trace T s t) : value s=value t := by
  induction h using Relation.ReflTransGen.head_induction_on with
  | refl => rfl
  | head step _ ih => exact (Step.preserves T step).trans ih

/-- The exterior context already contains the complete inserted link, so
this applies to every basis count and all four peripheral/slide families. -/
theorem family_preserves {ι : Type*} (source target : ι → State K M)
    (traces : ∀ j, Trace T (source j) (target j)) :
    ∀ j, value (source j)=value (target j) := fun j => Trace.preserves T (traces j)

end JonesRec.SkeinUV.Enhancement
#print axioms JonesRec.SkeinUV.Enhancement.Step.preserves
#print axioms JonesRec.SkeinUV.Enhancement.Trace.preserves
#print axioms JonesRec.SkeinUV.Enhancement.family_preserves
