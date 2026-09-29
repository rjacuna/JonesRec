import JonesRec.Recon.CoeffP.Model
import JonesRec.Recon.CoeffM.HighestWeight
import JonesRec.Recon.Plat.Integrality

/-!
# The plat knot polynomial on the unit circle, with one cut cup

Part of the sharp plat coefficient bound.  `Recon/CoeffM/HighestWeight.lean` writes the Markov closure of a word as
a highest-weight sum; this file does the same for a plat and reads off the cut.  The chain there applies to a plat
as it stands once the operator is taken to be `PoutM · cableW (platWord P)` in the tensor model: its image is
q-symmetric on every cable, so the Markov lemma `tr_PoutM_eq_hw` needs no knot hypothesis, and no merge of the
projectors along the component is needed.  The cut is automatic: cable `0` is read in the state `u₀`, at the cup
through cable `0`.

* `symM_PoutM`: the image of the cable projectors `PoutM` is q-symmetric on every cable.
* `platBracket_tensor_eq_hw`: `platBracket = hwTraceM (PoutM · cableW (platWord P)) · Δ_n`, for any plat (knot or
  link) at `δ ≠ 0` and `Δ_j ≠ 0` for `j ≤ n`.  It rests on `platBracket_eq_trW` (`Recon/Plat/Word.lean`) and
  `PoutM_idem`.
* `klJonesP_tensor_eq_hw`, `jonesPolyP_eval_hw`: the framed form at every `A` with `[j] ≠ 0` for `1 ≤ j ≤ n + 2`,
  and the integral polynomial `jonesPolyP` of a plat knot evaluated there.  The latter goes through `klJonesP_eq_eval`
  (`Recon/Plat/Integrality.lean`, which uses the merge `tr_PoutP_knot` of `Recon/Plat/Merge.lean`) and the model
  independence `klJonesP_tensor_eq_match'` (`TL/KLJonesIndep.lean`).
* `hwTraceM_platWord`: the cup–caps are a rank-one operator (`cableW_Eword`, `Eword_apply`), cups `cupV` of the
  bottom pairing times caps `capV` of the top pairing, so the sum splits as
  `Σ_J w(J) · (PoutM · cupV)(glue (0ⁿ, lead J)) · capV (β (u₀ ⊗ u_J))`: the projected cups read with cable `0` in
  its leading word `0ⁿ` (the cut cup), the cabled braid `β = cableM P.word`, the caps.
* `norm_hwTraceM_platWord_le`, `norm_jonesPolyP_eval_le`: at `|z| = 1` the pivotal weights `w` and the framing have
  modulus `1`, so `|jonesPolyP(z)| ≤ Σ_J |(PoutM · cupV)(0ⁿ, lead J)| · |capV (β (u₀ ⊗ u_J))|`.
* `norm_jonesPolyP_eval_le_sharp`: with the bound `hw_terms_le` of `Recon/CoeffP/Model.lean` on the right-hand
  side, `|jonesPolyP P n (z)| ≤ (n + 1)^{b - 1} 3^{n |w|}` at every unit `z` with `[j] ≠ 0` for `1 ≤ j ≤ n + 2`.

The Lean-shaped sum `frame · Σ_J w(J) · cups · caps` was checked numerically before the proofs against the stored
normalised coloured Jones values of 4_1 and 7_7 (`n ≤ 3`) and of 10_1 and 9_42 (`n ≤ 2`, 9_42 with the nested
bottom pairing): the ratio was exactly `1`, and exactly `(n + 1)^{b - 1}` terms are nonzero.
-/

namespace JonesRec.Recon.CoeffP
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Tensor JonesRec.Recon.Coeff JonesRec.Recon.CoeffM Matrix
open JonesRec.Engine.Plat

variable {K : Type*} [Field K] (A : K) (hA : A ≠ 0)

/-- The image of the cable projectors is q-symmetric on every cable. -/
theorem symM_PoutM {n k : ℕ} (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0) (y : V K (NS n k)) :
    SymM A (((tensorCat A hA).PoutM n k).1 *ᵥ y) := by
  intro i
  have e : (tensorCat A hA).PoutM n k = (tensorCat A hA).PcM n k i * (tensorCat A hA).PoutM n k :=
    (PcM_mul_prodPcM (tensorCat A hA) n k hΔ i _ (List.mem_finRange i)).symm
  rw [e, tensorCat_mul_val, ← mulVec_mulVec]
  exact symOn_fsh_mulVec A hA (n * i) (cabM_le n k i) hΔ _

/-- **The plat bracket as a highest-weight sum**, any plat (knot or link), at every `A` with `δ ≠ 0` and
`Δ_j ≠ 0` for `j ≤ n`. -/
theorem platBracket_tensor_eq_hw (n : ℕ) (hδ : (tensorCat A hA).δ ≠ 0)
    (hΔ : ∀ j ≤ n, JW.Δ (tensorCat A hA).δ j ≠ 0) (P : Engine.Plat) (hP : IsPlat P) :
    (tensorCat A hA).platBracket A n P =
      hwTraceM A n P.k ((tensorCat A hA).PoutM n P.k * (tensorCat A hA).cableW A n P.k (platWord P)).1 *
        JW.Δ (tensorCat A hA).δ n := by
  have hΔ' : ∀ j < n, JW.Δ (tensorCat A hA).δ j ≠ 0 := fun j hj => hΔ j hj.le
  have e1 := (tensorCat A hA).platBracket_eq_trW A hA (tensorCat_δ A hA) n hΔ' P hP
  have e2 : (tensorCat A hA).PoutM n P.k * (tensorCat A hA).cableW A n P.k (platWord P) =
      (tensorCat A hA).PoutM n P.k * ((tensorCat A hA).PoutM n P.k * (tensorCat A hA).cableW A n P.k (platWord P)) := by
    rw [← mul_assoc, (tensorCat A hA).PoutM_idem n P.k hΔ']
  have hCA : (tensorCat A hA).PoutM n P.k * (tensorCat A hA).cableW A n P.k (platWord P) ∈
      JW.A ((tensorCat A hA).tl (NS n P.k)) (NS n P.k) :=
    JW.A_mul_A _ (prodPcM_mem_A _ n P.k _) ((tensorCat A hA).cableW_mem_A A n P.k _ (platWord_valid P hP))
  have hS : ∀ x, SymM A x → SymM A (((tensorCat A hA).PoutM n P.k * (tensorCat A hA).cableW A n P.k (platWord P)).1 *ᵥ x) := by
    intro x _
    rw [tensorCat_mul_val, ← mulVec_mulVec]
    exact symM_PoutM A hA hΔ' _
  have e3 := tr_PoutM_eq_hw A hA hδ hΔ _ hCA hS
  exact e1.trans ((congrArg _ e2).trans e3)

/-- **The Kauffman–Lins value of a plat in the tensor model, as a highest-weight sum**, at every `A` with `[j] ≠ 0`
for `1 ≤ j ≤ n + 2`. -/
theorem klJonesP_tensor_eq_hw (n : ℕ) (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) (P : Engine.Plat)
    (hP : IsPlat P) :
    (tensorCat A hA).klJonesP A n P = ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) *
      hwTraceM A n P.k ((tensorCat A hA).PoutM n P.k * (tensorCat A hA).cableW A n P.k (platWord P)).1 := by
  have hδ : (tensorCat A hA).δ ≠ 0 :=
    δ_ne_of_qint A (tensorCat_δ A hA) (hq 1 le_rfl (by omega)) (hq 2 (by omega) (by omega))
  have hΔ := Δ_ne_of_qint A hA (tensorCat_δ A hA) n (fun j h1 h2 => hq j h1 (by omega))
  rw [TLCat.klJonesP, platBracket_tensor_eq_hw A hA n hδ hΔ P hP, mul_div_assoc,
    mul_div_cancel_right₀ _ (hΔ n le_rfl)]

/-- **Highest-weight trace formula for `jonesPolyP`.**  For a plat knot, at every `A ≠ 0` with `[j] ≠ 0` for
`1 ≤ j ≤ n + 2`. -/
theorem jonesPolyP_eval_hw (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ)
    (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint A j ≠ 0) :
    LaurentPolynomial.eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPolyP P n) =
      ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P) *
        hwTraceM A n P.k ((tensorCat A hA).PoutM n P.k * (tensorCat A hA).cableW A n P.k (platWord P)).1 := by
  rw [← klJonesP_eq_eval P hP n A hA hq, ← klJonesP_tensor_eq_match' A hA n P, klJonesP_tensor_eq_hw A hA n hq P hP.1]

/-! ### The cup–caps are rank one -/

/-- A cast conjugate of `cups ∘ caps` is the cast cups after the cast caps. -/
theorem conjH_comp {T : TLCat K} {a b : ℕ} (h : a = b) (X : T.Hom 0 a) (Y : T.Hom a 0) :
    T.conjH h (T.comp X Y) = T.comp (T.comp (T.eqH h) X) (T.comp Y (T.eqH h.symm)) := by
  simp only [conjH, T.comp_assoc]

/-- In the tensor model a map through `0` strands is an outer product. -/
theorem tensor_comp_zero_apply {a b : ℕ} (X : (tensorCat A hA).Hom 0 b) (Y : (tensorCat A hA).Hom a 0)
    (F : Fin b → Fin 2) (G : Fin a → Fin 2) :
    ((tensorCat A hA).comp X Y).1 F G = X.1 F Fin.elim0 * Y.1 Fin.elim0 G := by
  show (X.1 * Y.1) F G = _
  rw [Matrix.mul_apply, Fintype.sum_unique]
  congr 2

/-- The `2b` cables of a plat have `NS n P.k` strands. -/
theorem tgtN_platK (n : ℕ) (P : Engine.Plat) (hP : IsPlat P) : tgtN n (2 * P.b) = NS n P.k := by
  have hb := hP.1
  rw [show 2 * P.b = P.k + 1 by unfold Engine.Plat.k; omega]
  exact tgtN_NS n P.k

/-- The cabled cups of the bottom pairing, as a vector on the `NS n P.k` strands. -/
noncomputable def cupV (n : ℕ) (P : Engine.Plat) (h : tgtN n (2 * P.b) = NS n P.k) : V K (NS n P.k) :=
  fun F => ((tensorCat A hA).comp ((tensorCat A hA).eqH h)
    ((tensorCat A hA).cupsOfK n (cupPlan (2 * P.b) P.bot) (2 * P.b))).1 F Fin.elim0

/-- The cabled caps of the top pairing, as a covector on the `NS n P.k` strands. -/
noncomputable def capV (n : ℕ) (P : Engine.Plat) (h : tgtN n (2 * P.b) = NS n P.k) : V K (NS n P.k) :=
  fun G => ((tensorCat A hA).comp ((tensorCat A hA).capsOfK n (cupPlan (2 * P.b) P.top) (2 * P.b))
    ((tensorCat A hA).eqH h.symm)).1 Fin.elim0 G

/-- **The cup–caps of a plat are rank one**: `cups ⊗ caps` in the tensor model. -/
theorem Eword_apply (n : ℕ) (P : Engine.Plat) (hP : IsPlat P) (h : tgtN n (2 * P.b) = NS n P.k)
    (F G : Fin (NS n P.k) → Fin 2) :
    ((tensorCat A hA).cableW A n P.k ((Eword P).map Letter.E)).1 F G = cupV A hA n P h F * capV A hA n P h G := by
  obtain ⟨b', w, bot, top⟩ := P
  obtain ⟨b, rfl⟩ : ∃ b, b' = b + 1 := ⟨b' - 1, by have := hP.1; simp only at this; omega⟩
  show ((tensorCat A hA).cableW A n (2 * b + 1) _).1 F G = _
  rw [(tensorCat A hA).cableW_Eword A n b _ rfl hP h, conjH_comp, tensor_comp_zero_apply]
  rfl

/-- **The plat highest-weight sum, split at the cup–caps**:
`hwTraceM (PoutM · cableW (platWord P)) = Σ_J w(J) · (PoutM · cups)(0ⁿ, lead J) · caps (β (u₀ ⊗ u_J))`. -/
theorem hwTraceM_platWord (n : ℕ) (P : Engine.Plat) (hP : IsPlat P) (h : tgtN n (2 * P.b) = NS n P.k) :
    hwTraceM A n P.k ((tensorCat A hA).PoutM n P.k * (tensorCat A hA).cableW A n P.k (platWord P)).1 =
      ∑ J : Fin P.k → Fin (n + 1), (∏ p, Tensor.w A n (lead n (J p))) *
        ((((tensorCat A hA).PoutM n P.k).1 *ᵥ cupV A hA n P h) (glue (Fin.cons (lead n 0) fun p => lead n (J p))) *
          (capV A hA n P h ⬝ᵥ (((tensorCat A hA).cableM A n P.k P.word).1 *ᵥ
            tensM (Fin.cons (u A n 0) fun p => u A n (J p))))) := by
  unfold hwTraceM
  refine Finset.sum_congr rfl fun J _ => ?_
  congr 1
  set x := tensM (Fin.cons (u A n 0) fun p => u A n (J p)) with hx
  have hE : ((tensorCat A hA).cableW A n P.k ((Eword P).map Letter.E)).1 =
      Matrix.vecMulVec (cupV A hA n P h) (capV A hA n P h) := by
    ext F G; rw [Eword_apply A hA n P hP h, Matrix.vecMulVec_apply]
  rw [platWord, cableW_append, cableW_map_X, tensorCat_mul_val, tensorCat_mul_val, ← mulVec_mulVec,
    ← mulVec_mulVec, hE, Matrix.vecMulVec_mulVec, mulVec_smul, Pi.smul_apply, op_smul_eq_mul]

/-! ### On the unit circle: what the bound has to control -/

/-- **At `|a| = 1` the pivotal weights drop out**: the plat highest-weight sum is at most
`Σ_J |(PoutM · cups)(0, J)| · |caps (β (u₀ ⊗ u_J))|`.  The cups factor carries the cut (cable `0` in the state
`u₀`); the orientation-weighted norm bounds the rest. -/
theorem norm_hwTraceM_platWord_le {a : ℂ} (ha : ‖a‖ = 1) (ha0 : a ≠ 0) (n : ℕ) (P : Engine.Plat) (hP : IsPlat P)
    (h : tgtN n (2 * P.b) = NS n P.k) :
    ‖hwTraceM a n P.k ((tensorCat a ha0).PoutM n P.k * (tensorCat a ha0).cableW a n P.k (platWord P)).1‖ ≤
      ∑ J : Fin P.k → Fin (n + 1),
        ‖(((tensorCat a ha0).PoutM n P.k).1 *ᵥ cupV a ha0 n P h) (glue (Fin.cons (lead n 0) fun p => lead n (J p)))‖ *
          ‖capV a ha0 n P h ⬝ᵥ (((tensorCat a ha0).cableM a n P.k P.word).1 *ᵥ
            tensM (Fin.cons (u a n 0) fun p => u a n (J p)))‖ := by
  rw [hwTraceM_platWord a ha0 n P hP h]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun J _ => ?_)
  rw [norm_mul, norm_mul, norm_prod, Finset.prod_eq_one (fun p _ => norm_w_eq_one ha n _), one_mul]

/-- **The plat knot polynomial on the unit circle**, reduced to the cup, crossing and cap factors: at every unit `z`
with `[j] ≠ 0` for `1 ≤ j ≤ n + 2`. -/
theorem norm_jonesPolyP_eval_le (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ) (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1)
    (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint (z : ℂ) j ≠ 0) :
    let h := tgtN_platK n P hP.1
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPolyP P n)‖ ≤
      ∑ J : Fin P.k → Fin (n + 1),
        ‖(((tensorCat (z : ℂ) z.ne_zero).PoutM n P.k).1 *ᵥ cupV (z : ℂ) z.ne_zero n P h)
            (glue (Fin.cons (lead n 0) fun p => lead n (J p)))‖ *
          ‖capV (z : ℂ) z.ne_zero n P h ⬝ᵥ (((tensorCat (z : ℂ) z.ne_zero).cableM (z : ℂ) n P.k P.word).1 *ᵥ
            tensM (Fin.cons (u (z : ℂ) n 0) fun p => u (z : ℂ) n (J p)))‖ := by
  intro h
  have hz' : Units.mk0 (z : ℂ) z.ne_zero = z := Units.mk0_val z _
  rw [← hz', jonesPolyP_eval_hw (z : ℂ) z.ne_zero P hP n hq, norm_mul]
  have hf : ‖((-1) ^ n * (z : ℂ) ^ (n ^ 2 + 2 * n)) ^ (-platWrithe P)‖ = 1 := by simp [norm_zpow, hz]
  rw [hf, one_mul]
  exact norm_hwTraceM_platWord_le hz z.ne_zero n P hP.1 h


/-- **The plat knot polynomial on the unit circle is at most `(n + 1)^{b - 1} 3^{n |w|}`**: at every unit `z` with
`[j] ≠ 0` for `1 ≤ j ≤ n + 2`, `|jonesPolyP P n (z)| ≤ (n + 1)^{b - 1} · 3^{n · |P.word|}`.  The cut sum of
`norm_jonesPolyP_eval_le`, bounded term by term by `hw_terms_le`. -/
theorem norm_jonesPolyP_eval_le_sharp (P : Engine.Plat) (hP : IsPlatKnot P) (n : ℕ) (z : ℂˣ) (hz : ‖(z : ℂ)‖ = 1)
    (hq : ∀ j, 1 ≤ j → j ≤ n + 2 → Engine.qint (z : ℂ) j ≠ 0) :
    ‖LaurentPolynomial.eval₂ (Int.castRingHom ℂ) z (jonesPolyP P n)‖ ≤
      (n + 1) ^ (P.b - 1) * 3 ^ (n * P.word.length) := by
  have hΔ : ∀ j < n, JW.Δ (loopVal (z : ℂ)) j ≠ 0 := fun j hj =>
    Δ_ne_of_qint (z : ℂ) z.ne_zero (loopVal_eq_zpow (z : ℂ)) n (fun k h1 h2 => hq k h1 (by omega)) j hj.le
  have hG := gb_ne_zero_of_qint (n := n) z.ne_zero (fun s h1 h2 => hq s h1 (by omega))
  exact (norm_jonesPolyP_eval_le P hP n z hz hq).trans
    (hw_terms_le P hP.1 n hz hΔ hG (tgtN_platK n P hP.1))

end JonesRec.Recon.CoeffP

#print axioms JonesRec.Recon.CoeffP.platBracket_tensor_eq_hw
#print axioms JonesRec.Recon.CoeffP.klJonesP_tensor_eq_hw
#print axioms JonesRec.Recon.CoeffP.jonesPolyP_eval_hw
#print axioms JonesRec.Recon.CoeffP.hwTraceM_platWord
#print axioms JonesRec.Recon.CoeffP.norm_jonesPolyP_eval_le
#print axioms JonesRec.Recon.CoeffP.norm_jonesPolyP_eval_le_sharp
