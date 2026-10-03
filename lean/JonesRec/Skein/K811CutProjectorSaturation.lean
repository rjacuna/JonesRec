import JonesRec.Skein.K811ProjectorRouting
import JonesRec.Skein.K811ParallelCut
import JonesRec.TL.KLJonesM

/-! Same-width projector circulation for the actual stored cut.
No color-changing naturality or annihilation identity is assumed. -/
namespace JonesRec.Skein
open JonesRec.TLC
universe u
variable {K : Type*} [Field K]

noncomputable def raw811Cap (T : TLCat.{u} K) (n : ℕ) : T.Hom (n+n+n) n :=
  T.comp (T.capsG n 0 n) (T.eqH (by omega : n+n+n=n+2*n))

theorem actual811_cup_box_mirror (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.comp (cableBoxes T n 1) (T.cableCup n 0) =
      T.comp (cableBoxes T n 0) (T.cableCup n 0) := by
  have hm := T.fsh_cupsG_mirror n 0 n 0 n (by omega) (by omega) hΔ
  simp only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, Nat.sub_self] at hm
  change T.comp (T.fsh (n+n+n) n n)
    (T.comp (T.eqH _) (T.cupsG n 0 n)) =
      T.comp (T.fsh (n+n+n) 0 n) (T.comp (T.eqH _) (T.cupsG n 0 n))
  rw [← T.comp_assoc, ← T.eqH_fsh, T.comp_assoc,
    ← T.comp_assoc (T.fsh _ 0 n), ← T.eqH_fsh, T.comp_assoc, hm]

theorem actual811_cap_box_mirror (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.comp (raw811Cap T n) (cableBoxes T n 1) =
      T.comp (raw811Cap T n) (cableBoxes T n 0) := by
  have hm := T.capsG_fsh_mirror n 0 n 0 n (by omega) (by omega) hΔ
  simp only [Nat.zero_add, Nat.add_zero, Nat.sub_zero, Nat.sub_self] at hm
  change T.comp (T.comp (T.capsG n 0 n) (T.eqH _)) (T.fsh (n+n+n) n n) =
      T.comp (T.comp (T.capsG n 0 n) (T.eqH _)) (T.fsh (n+n+n) 0 n)
  simp only [T.comp_assoc, T.eqH_fsh]
  simpa only [T.comp_assoc] using congrArg
    (fun x => T.comp x (T.eqH (by omega : n+n+n=n+2*n))) hm


/-- The same actual cap/cable morphism identifies the two rightmost
input boxes, because the stored braid sends them to the two capped boxes. -/
theorem actual811_cut_box_equal (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.comp (T.comp (raw811Cap T n) (T.cable A n K811BoundaryWord.word))
      (cableBoxes T n 2) =
    T.comp (T.comp (raw811Cap T n) (T.cable A n K811BoundaryWord.word))
      (cableBoxes T n 1) := by
  have h2 : T.cable A n K811BoundaryWord.word * cableBoxes T n 2 =
      cableBoxes T n 1 * T.cable A n K811BoundaryWord.word :=
    actual811_projector_route T A hA hδ n 2
  have h1 : T.cable A n K811BoundaryWord.word * cableBoxes T n 1 =
      cableBoxes T n 0 * T.cable A n K811BoundaryWord.word :=
    actual811_projector_route T A hA hδ n 1
  rw [T.comp_assoc, ← T.mul_def, h2, T.mul_def, ← T.comp_assoc,
    actual811_cap_box_mirror T n hΔ, T.comp_assoc, ← T.mul_def, ← h1,
    T.mul_def, ← T.comp_assoc]

/-- All three cable projectors may be inserted from the single rightmost
one: the two capped outputs and the two cupped inputs carry the same box. -/
theorem actual811_cut_projector_saturation (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.comp (T.comp (raw811Cap T n) (T.cable A n K811BoundaryWord.word))
      (T.comp (cableBoxes T n 2 * (cableBoxes T n 1 * cableBoxes T n 0))
        (T.cableCup n 0)) =
    T.comp (T.comp (raw811Cap T n) (T.cable A n K811BoundaryWord.word))
      (T.comp (cableBoxes T n 2) (T.cableCup n 0)) := by
  let H := T.comp (raw811Cap T n) (T.cable A n K811BoundaryWord.word)
  have he : T.comp H (cableBoxes T n 2) = T.comp H (cableBoxes T n 1) :=
    actual811_cut_box_equal T A hA hδ n hΔ
  have hi : cableBoxes T n 1 * cableBoxes T n 1 = cableBoxes T n 1 := by
    exact (T.fsh_mul_fsh (n+n+n) n n n n le_rfl (by omega) (by omega) hΔ).1
  have ha : T.comp (T.comp H (cableBoxes T n 2)) (cableBoxes T n 1) =
      T.comp H (cableBoxes T n 2) := by
    rw [he, T.comp_assoc, ← T.mul_def, hi, ← he]
  change T.comp H (T.comp _ _) = T.comp H (T.comp _ _)
  rw [T.mul_def, T.mul_def, ← T.comp_assoc, ← T.comp_assoc,
    ← T.comp_assoc, ha, T.comp_assoc, ← actual811_cup_box_mirror T n hΔ,
    ← T.comp_assoc, ha]
  rw [T.comp_assoc]

theorem actual811_return_box (T : TLCat.{u} K) (n : ℕ) :
    T.comp (cableBoxes T n 2) (T.cableCup n 0) =
      T.comp (T.cableCup n 0) (T.f n n) := by
  have hr := T.fsh_cupsG n 0 n 0 n (by omega) (by omega)
  simp only [Nat.zero_add] at hr
  have hr' : T.comp (T.fsh (n+2*n) (n+n) n) (T.cupsG n 0 n) =
      T.comp (T.cupsG n 0 n) (T.f n n) := by
    have he : T.fsh (n+2*n) (n+n) n = T.fsh (n+2*n) (2*n) n :=
      congrArg (fun j => T.fsh (n+2*n) j n) (by omega : n+n=2*n)
    rw [he]
    simpa only [T.f_eq_fsh_zero] using hr
  change T.comp (T.fsh (n+n+n) (n+n) n)
    (T.comp (T.eqH _) (T.cupsG n 0 n)) =
      T.comp (T.comp (T.eqH _) (T.cupsG n 0 n)) (T.f n n)
  rw [← T.comp_assoc, ← T.eqH_fsh, T.comp_assoc, hr', ← T.comp_assoc]

theorem actual811_three_box_product (T : TLCat.{u} K) (n : ℕ) :
    cableBoxes T n 2 * (cableBoxes T n 1 * cableBoxes T n 0) = T.Pout n n := by
  have h01 := T.fsh_comm_fsh (n+n+n) 0 n n n (by omega) (by omega)
  have h02 := T.fsh_comm_fsh (n+n+n) 0 n (n+n) n (by omega) (by omega)
  have h12 := T.fsh_comm_fsh (n+n+n) n n (n+n) n (by omega) (by omega)
  change T.fsh (n+n+n) (n+n) n *
    (T.fsh (n+n+n) n n * T.fsh (n+n+n) 0 n) = _
  rw [← mul_assoc, ← h12, mul_assoc, ← h02, ← mul_assoc, ← h01, mul_assoc]
  rw [TLCat.Pout, T.wrn_ff (n+n) n n n le_rfl, TLCat.ff,
    T.f_eq_fsh_zero, mul_assoc]

/-- Self-adjointness uses the actual disjoint box commutations. -/
theorem actual811_dagger_pout (T : TLCat.{u} K) (D : TLCat.Dagger T) (n : ℕ) :
    D.dag (T.Pout n n) = T.Pout n n := by
  have hp : T.Pout n n = cableBoxes T n 0 * (cableBoxes T n 1 * cableBoxes T n 2) := by
    change T.Pout n n = T.fsh (n+n+n) 0 n *
      (T.fsh (n+n+n) n n * T.fsh (n+n+n) (n+n) n)
    rw [TLCat.Pout, T.wrn_ff (n+n) n n n le_rfl, TLCat.ff, T.f_eq_fsh_zero, mul_assoc]
  calc
    D.dag (T.Pout n n) = cableBoxes T n 2 * (cableBoxes T n 1 * cableBoxes T n 0) := by
      rw [hp, D.dag_mul, D.dag_mul]
      change (D.dag (T.fsh (n+n+n) (n+n) n) * D.dag (T.fsh (n+n+n) n n)) *
        D.dag (T.fsh (n+n+n) 0 n) =
        T.fsh (n+n+n) (n+n) n * (T.fsh (n+n+n) n n * T.fsh (n+n+n) 0 n)
      rw [D.dag_fsh, D.dag_fsh, D.dag_fsh, mul_assoc]
    _ = T.Pout n n := actual811_three_box_product T n

theorem actual811_stored_word_pout (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) :
    T.cable A n K811BoundaryWord.word * T.Pout n n =
      T.Pout n n * T.cable A n K811BoundaryWord.word := by
  let B := T.cable A n K811BoundaryWord.word
  let F := cableBoxes T n
  have h0 : B * F 0 = F 2 * B := actual811_projector_route T A hA hδ n 0
  have h1 : B * F 1 = F 0 * B := actual811_projector_route T A hA hδ n 1
  have h2 : B * F 2 = F 1 * B := actual811_projector_route T A hA hδ n 2
  have hp : T.Pout n n = F 0 * (F 1 * F 2) := by
    change T.Pout n n = T.fsh (n+n+n) 0 n *
      (T.fsh (n+n+n) n n * T.fsh (n+n+n) (n+n) n)
    rw [TLCat.Pout, T.wrn_ff (n+n) n n n le_rfl, TLCat.ff, T.f_eq_fsh_zero, mul_assoc]
  have h01 : F 0 * F 1 = F 1 * F 0 :=
    T.fsh_comm_fsh (n+n+n) 0 n n n (by omega) (by omega)
  calc
    B * T.Pout n n = (B * F 0) * F 1 * F 2 := by rw [hp]; simp only [mul_assoc]
    _ = F 2 * (B * F 1) * F 2 := by rw [h0]; simp only [mul_assoc]
    _ = F 2 * F 0 * (B * F 2) := by rw [h1]; simp only [mul_assoc]
    _ = (F 2 * (F 0 * F 1)) * B := by rw [h2]; simp only [mul_assoc]
    _ = (F 2 * (F 1 * F 0)) * B := by rw [h01]
    _ = T.Pout n n * B := by rw [actual811_three_box_product T n]

theorem actual811_pout_idem (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.Pout n n * T.Pout n n = T.Pout n n := by
  let W := T.wrn n (T.ff (n+n) n n)
  let F := T.fsh (n+n+n) (n+n) n
  have hw : W*W=W := by
    change T.comp (T.wrn n (T.ff (n+n) n n))
      (T.wrn n (T.ff (n+n) n n)) = T.wrn n (T.ff (n+n) n n)
    rw [← T.wrn_comp, ← T.mul_def, T.ff_idem (n+n) n n le_rfl hΔ hΔ]
  have hf : F*F=F := JW.idem (T.tlShift (n+n+n) (n+n)) n
    (by change n ≤ (n+n+n)-(n+n); omega) hΔ
  have hc : W*F=F*W := by
    have h := T.wrn_fsh n (T.A_le_gen (n+n) (T.ff_mem_A (n+n) n n le_rfl))
    exact h
  change (W*F)*(W*F)=W*F
  calc
    (W*F)*(W*F) = W*(F*W)*F := by simp only [mul_assoc]
    _ = W*(W*F)*F := by rw [← hc]
    _ = (W*W)*(F*F) := by simp only [mul_assoc]
    _ = W*F := by rw [hw, hf]

theorem actual811_pout_return_absorption (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.Pout n n * cableBoxes T n 2 = T.Pout n n := by
  change (T.wrn n (T.ff (n+n) n n) * T.fsh (n+n+n) (n+n) n) *
    T.fsh (n+n+n) (n+n) n = _
  rw [mul_assoc, JW.idem (T.tlShift (n+n+n) (n+n)) n
    (by change n ≤ (n+n+n)-(n+n); omega) hΔ]
  rfl

theorem actual811_dagger_cable_cup (T : TLCat.{u} K) (D : TLCat.Dagger T) (n : ℕ) :
    D.dag (T.cableCup n 0) = raw811Cap T n := by
  unfold TLCat.cableCup raw811Cap
  rw [D.dag_comp, D.dag_eqH, T.dag_cupsG D n 0 (by omega)]

#print axioms actual811_pout_return_absorption
#print axioms actual811_stored_word_pout
#print axioms actual811_three_box_product
/-- A projector at the literal cut is the fully projected three-cable
readout. Closing the return strand to the standard four-plat is separate. -/
theorem actual811_cut_projected_readout (T : TLCat.{u} K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (n : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.tr n (T.comp (raw811Cut T A n) (T.f n n)) =
      T.tr n (T.comp (T.comp (raw811Cap T n) (T.cable A n K811BoundaryWord.word))
        (T.comp (cableBoxes T n 2 * (cableBoxes T n 1 * cableBoxes T n 0))
          (T.cableCup n 0))) := by
  rw [actual811_cut_projector_saturation T A hA hδ n hΔ, actual811_return_box]
  congr 1
  simp only [raw811Cut, raw811Cap, TLCat.cableCup, T.comp_assoc]

#print axioms actual811_cut_projected_readout
#print axioms actual811_cut_projector_saturation
#print axioms actual811_cut_box_equal
end JonesRec.Skein
