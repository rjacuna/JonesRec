import JonesRec.Ore.Native.PolyMod

/-!
# The window divisibility `π_a^s ∣ Φ₀` of the system route, as a computable check

`Sys/System.lean`'s `SysFacts.divs` asks, for every orbit `O` of a system record (canonical polynomial `can`, window
`[a, b]`, `w = b - a + 1`, `s = ∑_{t < w} ord_{p_n}(a + t)`), that every entry of the polynomial matrix
`Φ₀ = C₀(x) C₀(g x) ⋯ C₀(g^{w-1} x)` (`DCurv.Phi0`, `C₀` the scaled companion matrix of the operator) be divisible by
`π_a^s`, `π_a = ptPoly g can a`.  This file computes `Φ₀` modulo `M = π_a^s` on coefficient lists
(`JonesRec/Ore/Native/PolyMod.lean`), left to right: `P₀ = 1`, `P_{m+1} = P_m · C₀(g^m x)`, where the product with
the sparse `C₀` costs `2 n²` products modulo `M` per step (`c0Row`), and checks that every entry of `P_w` is zero.

**Headlines** (namespace `JonesRec.Ore.Native`).
* `Phi0_map_prod`: `Φ₀` mapped by any ring hom `ψ` is the ordered product of the `C₀.map (ψ ∘ (x ↦ aⁱ x))`.
* `shiftL`, `c0Row`, `c0Step`, `idP`, `phi0L`, `toMatQ`; **`toMatQ_phi0L`** (`P_w` is `Φ₀` modulo `M`).
* `csQ`, **`DivOK`** (decidable), **`dvd_Phi0_of_divOK`**: `DivOK g r n can a s w` gives
  `ptPoly g (polyQ can) a ^ s ∣ Φ₀ i j` for all `i j`.

No `native_decide` here.
-/

namespace JonesRec.Ore.Native

open Polynomial JonesRec.Ore JonesRec.Ore.Sys JonesRec.Ore.DCurv

/-! ## `Φ₀` as an ordered product -/

section Prod

variable {k : Type*} [Field k]

/-- `p(x) ↦ p(aᵐ x)`. -/
noncomputable abbrev shiftPow (a : k) (m : ℕ) : k[X] →+* k[X] := Polynomial.compRingHom (C (a ^ m) * X)

/-- **`Φ₀` mapped by a ring hom `ψ`** is `∏_{i < m} C₀.map (ψ ∘ shiftPow a i)` (ordered, `i = 0` on the left). -/
theorem Phi0_map_prod {S : Type*} [CommRing S] (rb : ℕ → k[X]) (n : ℕ) (a : k) :
    ∀ (m : ℕ) (ψ : k[X] →+* S), (Phi0 rb n a m).map ψ =
      (List.ofFn fun i : Fin m => (C0poly rb n).map (ψ.comp (shiftPow a i))).prod
  | 0, ψ => by rw [Phi0, Matrix.map_one _ (map_zero _) (map_one _), List.ofFn_zero, List.prod_nil]
  | m + 1, ψ => by
    rw [Phi0, Matrix.map_mul, Matrix.map_map, List.ofFn_succ, List.prod_cons]
    have h1 : ⇑ψ ∘ ⇑(shiftPoly a) = ⇑(ψ.comp (shiftPoly a)) := rfl
    rw [h1, Phi0_map_prod rb n a m (ψ.comp (shiftPoly a))]
    have h0 : ψ.comp (shiftPow a ((0 : Fin (m + 1)) : ℕ)) = ψ :=
      RingHom.ext fun p => by simp [shiftPow]
    rw [h0]
    congr 1
    refine congrArg (fun L => List.prod L) (congrArg List.ofFn (funext fun i => ?_))
    have : (ψ.comp (shiftPoly a)).comp (shiftPow a i) = ψ.comp (shiftPow a (i.succ : ℕ)) := by
      refine RingHom.ext fun p => ?_
      simp only [RingHom.coe_comp, Function.comp_apply, coe_compRingHom_apply, shiftPow, Fin.val_succ]
      rw [comp_assoc, mul_comp, C_comp, X_comp, pow_succ, C_mul, mul_assoc]
    rw [this]

lemma prod_ofFn_succ_right {M : Type*} [Monoid M] (F : ℕ → M) (m : ℕ) :
    (List.ofFn fun i : Fin (m + 1) => F i).prod = (List.ofFn fun i : Fin m => F i).prod * F m := by
  rw [List.ofFn_succ', List.concat_eq_append, List.prod_append, List.prod_singleton]
  simp

end Prod

/-! ## The list computation -/

section Lists

variable {R : Type*} [CommRing R]

/-- `c · pw aⁱ` for the coefficients `cᵢ`: the coefficient list of `pw · l(a x)`. -/
def shiftAux (a : R) : R → List R → List R
  | _, [] => []
  | pw, c :: l => c * pw :: shiftAux a (pw * a) l

/-- The coefficient list of `l(a x)`. -/
def shiftL (a : R) (l : List R) : List R := shiftAux a 1 l

lemma polyL_shiftAux (a : R) : ∀ (pw : R) (l : List R),
    polyL (shiftAux a pw l) = C pw * (polyL l).comp (C a * X)
  | pw, [] => by simp [shiftAux, polyL]
  | pw, c :: l => by
    rw [shiftAux, polyL, polyL, polyL_shiftAux a (pw * a) l, add_comp, mul_comp, C_comp, X_comp, C_mul, C_mul]
    ring

lemma polyL_shiftL (a : R) (l : List R) : polyL (shiftL a l) = (polyL l).comp (C a * X) := by
  rw [shiftL, polyL_shiftAux, C_1, one_mul]

/-- One row of `P · C₀`, modulo `M`: `cs = [c₀, …, cₙ]` are the (reduced) coefficients of `C₀`. -/
def c0Row (M : List R) (e n : ℕ) (cs : List (List R)) (row : List (List R)) : List (List R) :=
  (List.range n).map fun j =>
    if j + 1 < n then mulModL M e (row.getD (j + 1) []) (cs.getD n [])
    else negL (sumL ((List.range n).map fun k => mulModL M e (row.getD k []) (cs.getD k [])))

/-- `P ↦ P · C₀` modulo `M`, row by row. -/
def c0Step (M : List R) (e n : ℕ) (cs : List (List R)) (P : List (List (List R))) : List (List (List R)) :=
  P.map (c0Row M e n cs)

/-- The identity matrix of coefficient lists. -/
def idP (n : ℕ) : List (List (List R)) :=
  (List.range n).map fun i => (List.range n).map fun j => if i = j then [1] else []

/-- `P_m`: `P₀ = 1`, `P_{m+1} = P_m · C₀(m)` with the coefficient lists `csOf m` of `C₀(m)`. -/
def phi0L (M : List R) (e n : ℕ) (csOf : ℕ → List (List R)) : ℕ → List (List (List R))
  | 0 => idP n
  | m + 1 => c0Step M e n (csOf m) (phi0L M e n csOf m)

/-- A matrix of coefficient lists, read modulo `M`. -/
noncomputable def toMatQ (M : List R) (n : ℕ) (P : List (List (List R))) :
    Matrix (Fin n) (Fin n) (R[X] ⧸ Ideal.span {polyL M}) :=
  Matrix.of fun i j => phiM M ((P.getD i []).getD j [])

lemma toMatQ_idP (M : List R) (n : ℕ) : toMatQ M n (idP n) = 1 := by
  ext i j
  rw [toMatQ, Matrix.of_apply, idP, getD_range_map _ _ i.isLt, getD_range_map _ _ j.isLt, Matrix.one_apply]
  by_cases h : (i : ℕ) = j
  · rw [if_pos h, if_pos (Fin.ext h), phiM, polyL, polyL, map_add, map_mul, map_zero, mul_zero, add_zero, map_one]
    simp
  · rw [if_neg h, if_neg (fun h' => h (congrArg Fin.val h')), phiM, polyL, map_zero]

variable {M : List R} {e : ℕ}

lemma phiM_nil : phiM M ([] : List R) = 0 := by rw [phiM, polyL, map_zero]

lemma phiM_row_c0Step (n : ℕ) (cs : List (List R)) (P : List (List (List R))) (i j : ℕ) :
    phiM M (((c0Step M e n cs P).getD i []).getD j []) = phiM M ((c0Row M e n cs (P.getD i [])).getD j []) := by
  by_cases hi : i < P.length
  · rw [c0Step, getD_map_of_lt _ _ _ [] hi]
  · have hPi : P.getD i [] = [] := List.getD_eq_default _ _ (by omega)
    have hSi : (c0Step M e n cs P).getD i [] = [] :=
      List.getD_eq_default _ _ (by rw [c0Step, List.length_map]; omega)
    rw [hSi, hPi, List.getD_nil, phiM_nil, c0Row]
    by_cases hj : j < n
    · rw [getD_range_map _ _ hj]
      split_ifs
      · simp [mulModL, pmulL, redL, phiM_nil]
      · rw [phiM_negL, phiM_sumL, List.map_map]
        have : ∀ k : ℕ, (phiM M ∘ fun k => mulModL M e (([] : List (List R)).getD k []) (cs.getD k [])) k = 0 :=
          fun k => by simp [mulModL, pmulL, redL, phiM_nil]
        rw [List.map_congr_left (fun k _ => this k)]
        simp
    · rw [List.getD_eq_default _ _ (by simp; omega), phiM_nil]

/-- The matrix `C₀` with the entries of `cs` read modulo `M`. -/
noncomputable def c0Q (M : List R) (n : ℕ) (cs : List (List R)) :
    Matrix (Fin n) (Fin n) (R[X] ⧸ Ideal.span {polyL M}) :=
  Matrix.of fun k j => if (j : ℕ) + 1 < n then (if (k : ℕ) = j + 1 then phiM M (cs.getD n []) else 0)
    else -phiM M (cs.getD k [])

theorem toMatQ_c0Step (hM : MonicL M e) (n : ℕ) (cs : List (List R)) (P : List (List (List R))) :
    toMatQ M n (c0Step M e n cs P) = toMatQ M n P * c0Q M n cs := by
  ext i j
  rw [toMatQ, Matrix.of_apply, phiM_row_c0Step, Matrix.mul_apply]
  simp only [toMatQ, c0Q, Matrix.of_apply]
  rw [c0Row, getD_range_map _ _ j.isLt]
  by_cases hj : (j : ℕ) + 1 < n
  · rw [if_pos hj, phiM_mulModL hM]
    simp only [if_pos hj]
    rw [Finset.sum_eq_single ⟨(j : ℕ) + 1, hj⟩]
    · simp
    · intro b _ hb; rw [if_neg (fun h => hb (Fin.ext h)), mul_zero]
    · intro h; exact absurd (Finset.mem_univ _) h
  · rw [if_neg hj, phiM_negL, phiM_sumL, List.map_map]
    simp only [if_neg hj]
    rw [sum_range_map_list, ← Fin.sum_univ_eq_sum_range, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [Function.comp_apply, phiM_mulModL hM]
    ring

theorem toMatQ_phi0L (hM : MonicL M e) (n : ℕ) (csOf : ℕ → List (List R)) :
    ∀ m, toMatQ M n (phi0L M e n csOf m) = (List.ofFn fun i : Fin m => c0Q M n (csOf i)).prod
  | 0 => by rw [phi0L, toMatQ_idP]; simp
  | m + 1 => by
    rw [phi0L, toMatQ_c0Step hM, toMatQ_phi0L hM n csOf m, prod_ofFn_succ_right (fun i => c0Q M n (csOf i)) m]

lemma all_getD_getD {P : List (List (List R))} (hz : ∀ row ∈ P, ∀ ent ∈ row, ∀ c ∈ ent, c = 0) (i j : ℕ) :
    ∀ c ∈ (P.getD i []).getD j [], c = 0 := by
  intro c hc
  by_cases hi : i < P.length
  · rw [List.getD_eq_getElem _ _ hi] at hc
    by_cases hj : j < (P[i]).length
    · rw [List.getD_eq_getElem _ _ hj] at hc
      exact hz _ (List.getElem_mem hi) _ (List.getElem_mem hj) c hc
    · rw [List.getD_eq_default _ _ (by omega)] at hc; simp at hc
  · rw [List.getD_eq_default P [] (by omega)] at hc; simp at hc

end Lists

/-! ## Over a field: `P_w` is `Φ₀` modulo `M` -/

section Field

variable {k : Type*} [Field k] {M : List k} {e : ℕ}

theorem c0Q_eq (rb : ℕ → k[X]) (n : ℕ) (a : k) (m : ℕ) (cs : List (List k))
    (hcs : ∀ i ≤ n, phiM M (cs.getD i []) = Ideal.Quotient.mk _ ((rb i).comp (C (a ^ m) * X))) :
    c0Q M n cs = (C0poly rb n).map ((Ideal.Quotient.mk (Ideal.span {polyL M})).comp (shiftPow a m)) := by
  ext i j
  simp only [c0Q, C0poly, Matrix.of_apply, Matrix.map_apply]
  split_ifs with h1 h2
  · rw [hcs n le_rfl]; rfl
  · rw [map_zero]
  · rw [map_neg, hcs i (by omega)]; rfl

/-- **`M` divides every entry of `Φ₀`** when the list computation of `Φ₀` modulo `M` gives zero lists. -/
theorem dvd_Phi0_of_zero (hM : MonicL M e) (rb : ℕ → k[X]) (n : ℕ) (a : k) (w : ℕ)
    (csOf : ℕ → List (List k))
    (hcs : ∀ m < w, ∀ i ≤ n, phiM M ((csOf m).getD i []) = Ideal.Quotient.mk _ ((rb i).comp (C (a ^ m) * X)))
    (hz : ∀ row ∈ phi0L M e n csOf w, ∀ ent ∈ row, ∀ c ∈ ent, c = 0) :
    ∀ i j, polyL M ∣ Phi0 rb n a w i j := by
  have hmat : toMatQ M n (phi0L M e n csOf w) = (Phi0 rb n a w).map (Ideal.Quotient.mk _) := by
    rw [toMatQ_phi0L hM, Phi0_map_prod rb n a w]
    exact congrArg (fun L => List.prod L)
      (congrArg List.ofFn (funext fun i => c0Q_eq rb n a i (csOf i) (hcs i i.isLt)))
  intro i j
  have := congrFun (congrFun hmat i) j
  rw [toMatQ, Matrix.of_apply, Matrix.map_apply] at this
  rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, ← this, phiM,
    polyL_eq_zero_of_all (all_getD_getD hz i j), map_zero]

end Field

/-! ## The check over `ℚ` -/

/-- The coefficient lists of `C₀(g^m x)` reduced modulo `M`: `redL M e (r_i(g^m x))`, `i ≤ n`. -/
def csQ (g : ℤ) (r : ℕ → List ℤ) (n : ℕ) (M : List ℚ) (e m : ℕ) : List (List ℚ) :=
  (List.range (n + 1)).map fun i => redL M e (shiftL ((g : ℚ) ^ m) ((r i).map (Int.cast : ℤ → ℚ)))

/-- `M` monic of degree `e`, and `Φ₀ = C₀(x) ⋯ C₀(g^{w-1} x)` is `0` modulo `M`. -/
def DivOKAux (g : ℤ) (r : ℕ → List ℤ) (n : ℕ) (M : List ℚ) (e w : ℕ) : Prop :=
  MonicL M e ∧ ∀ row ∈ phi0L M e n (csQ g r n M e) w, ∀ ent ∈ row, ∀ c ∈ ent, c = 0

instance (g : ℤ) (r : ℕ → List ℤ) (n : ℕ) (M : List ℚ) (e w : ℕ) : Decidable (DivOKAux g r n M e w) := by
  unfold DivOKAux; infer_instance

/-- **The window check** of one orbit (`can`, `a`, `s`, `w`): `π_a^s ∣ Φ₀` modulo `π_a^s`, with
`π_a = ptPolyL g can a`. -/
def DivOK (g : ℤ) (r : ℕ → List ℤ) (n : ℕ) (can : List ℚ) (a : ℤ) (s w : ℕ) : Prop :=
  DivOKAux g r n (ppowL (ptPolyL g can a) s) ((ppowL (ptPolyL g can a) s).length - 1) w

instance (g : ℤ) (r : ℕ → List ℤ) (n : ℕ) (can : List ℚ) (a : ℤ) (s w : ℕ) : Decidable (DivOK g r n can a s w) := by
  unfold DivOK; infer_instance

/-- **The window check is sound**: `π_a^s` divides every entry of `Φ₀`. -/
theorem dvd_Phi0_of_divOK {g : ℤ} (hg : (g : ℚ) ≠ 0) {r : ℕ → List ℤ} {n : ℕ} {can : List ℚ} {a : ℤ} {s w : ℕ}
    (hlc : can.getD (can.length - 1) 0 = 1) (h : DivOK g r n can a s w) :
    ∀ i j, ptPoly (g : ℚ) (polyQ can) a ^ s ∣
      Phi0 (fun i => (polyOfList (r i)).map (Int.castRingHom ℚ)) n (g : ℚ) w i j := by
  obtain ⟨hM, hz⟩ := h
  have hpoly : polyL (ppowL (ptPolyL g can a) s) = ptPoly (g : ℚ) (polyQ can) a ^ s := by
    rw [polyL_ppowL, polyL_ptPolyL hg, pointPoly_eq_ptPoly g hlc]
  rw [← hpoly]
  refine dvd_Phi0_of_zero hM _ n _ w _ (fun m _ i hi => ?_) hz
  rw [csQ, getD_range_map _ _ (by omega : i < n + 1), phiM_redL hM, phiM, polyL_shiftL, polyL_map_intCast']

end JonesRec.Ore.Native
