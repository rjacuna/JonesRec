import JonesRec.Skein.EncirclingProjector

/-! Explicit color/framing-free meridian conventions for the raw recurrence.
The sequence shift E is defined here; identifying a geometric preferred
longitude with its skein action is a separate obligation. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def colorMeridian (A : K) (n : ℕ) : K := A ^ (2 * (n : ℤ) + 2)
noncomputable def colorQ (A : K) (n : ℕ) : K := A ^ (-4 * (n : ℤ))

 theorem colorMeridian_step (A : K) (hA : A ≠ 0) (n d : ℕ) :
    colorMeridian A (n + d) = A ^ (2 * (d : ℤ)) * colorMeridian A n := by
  unfold colorMeridian
  have he : 2 * ((n + d : ℕ) : ℤ) + 2 = 2 * (d : ℤ) + (2 * (n : ℤ) + 2) := by
    push_cast; ring
  rw [he, zpow_add₀ hA]

 theorem colorQ_step (A : K) (hA : A ≠ 0) (n d : ℕ) :
    colorQ A (n + d) = A ^ (-4 * (d : ℤ)) * colorQ A n := by
  unfold colorQ
  have he : -4 * ((n + d : ℕ) : ℤ) = -4 * (d : ℤ) + (-4 * (n : ℤ)) := by
    push_cast; ring
  rw [he, zpow_add₀ hA]

/-- QF(n)=q^nF(n), with q=A^-4, is the exact index operator. -/
theorem colorQ_eq_index_power (A : K) (n : ℕ) : colorQ A n = (A ^ (-4 : ℤ)) ^ n := by
  unfold colorQ
  rw [← zpow_natCast, ← zpow_mul]

 theorem colorQ_meridian (A : K) (hA : A ≠ 0) (n : ℕ) :
    colorQ A n = A ^ (4 : ℤ) * (colorMeridian A n) ^ (-2 : ℤ) := by
  unfold colorQ colorMeridian
  rw [← zpow_mul, ← zpow_add₀ hA]
  congr 1
  ring

 theorem casimir_colorMeridian (A : K) (n : ℕ) :
    Engine.casimir A n = colorMeridian A n + (colorMeridian A n)⁻¹ := by
  unfold Engine.casimir colorMeridian
  have he : ((2 * n + 2 : ℕ) : ℤ) = 2 * (n : ℤ) + 2 := by push_cast; ring
  rw [he, zpow_neg]

/-- The actual checked TL meridian loop, at every color including zero,
in precisely the raw recurrence's M-convention. -/
theorem actual_colorMeridian_loop (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (h4 : A ^ (2 : ℤ) - A ^ (-2 : ℤ) ≠ 0) (hδ : TLCat.HδB T A)
    (hδ0 : T.δ ≠ 0) (n : ℕ)
    (hΔ : ∀ k ≤ n + 1, JW.Δ T.δ k ≠ 0)
    (hq : ∀ i, 1 ≤ i → i ≤ n + 2 → Engine.qint A i ≠ 0) :
    encirclingDiagram T A n =
      (-(colorMeridian A n + (colorMeridian A n)⁻¹)) • T.f n n := by
  rw [encirclingDiagram_eq_all T A hA h4 hδ hδ0 n hΔ hq, casimir_colorMeridian]

noncomputable def actColorQ (A : K) (F : ℕ → K) : ℕ → K := fun n => colorQ A n * F n
noncomputable def actColorM (A : K) (F : ℕ → K) : ℕ → K := fun n => colorMeridian A n * F n
def actColorE (F : ℕ → K) : ℕ → K := fun n => F (n + 1)

 theorem EQ_commutation (A : K) (hA : A ≠ 0) (F : ℕ → K) :
    actColorE (actColorQ A F) = fun n => A ^ (-4 : ℤ) * actColorQ A (actColorE F) n := by
  funext n
  simp only [actColorE, actColorQ, colorQ_step A hA n 1, Nat.cast_one, mul_one]
  ring

 theorem EM_commutation (A : K) (hA : A ≠ 0) (F : ℕ → K) :
    actColorE (actColorM A F) = fun n => A ^ (2 : ℤ) * actColorM A (actColorE F) n := by
  funext n
  simp only [actColorE, actColorM, colorMeridian_step A hA n 1, Nat.cast_one, mul_one]
  ring

#print axioms actual_colorMeridian_loop
#print axioms colorQ_meridian
#print axioms EQ_commutation
end JonesRec.Skein
