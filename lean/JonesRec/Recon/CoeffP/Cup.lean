import JonesRec.Recon.CoeffP.CrossBound
import JonesRec.Recon.Coeff.Sym
import JonesRec.Recon.Coeff.DFT

set_option linter.unusedSimpArgs false

/-!
# The projected nested cup in the `u ⊗ u` coordinates, and the cup and cap weights

Part of the sharp plat coefficient bound.  The plat highest-weight sum (the trace of `PoutM · cableW (platWord P)`)
reads the cabled cups of the bottom pairing through the Jones–Wenzl boxes of the cables.  This file computes one
such projected cup in the q-symmetric basis `u_j` (`Coeff/Pass.lean`) and the weights it and a cap carry in the
orientation-weighted norm of `CoeffP/CrossBound.lean`: `γ_up(j) = √C(n, j)`, `γ_down(j) = |G(n, j)| / √C(n, j)`
(`gw`), with `G = gb t`, `t = A⁴` (`QBinom.lean`).

* **The bilinear pairing** `Σ_f u_j(f) u_k(f) = δ_{jk} G(n, j)` (`sum_u_mul_u`), by the `snoc` recursion of `u` and
  Pascal's rule for `G`.
* **The Jones–Wenzl box in coordinates** (`fsh_val`): on a window of `m` strands,
  `f = 1 ⊗ (Σ_{j ≤ m} u_j u_jᵀ / G(m, j)) ⊗ 1` (`jwM`), at every `A ≠ 0` where the box exists and `G(m, j) ≠ 0`.
  The proof characterises the matrix (`eq_opAt_jwM_of`): it fixes the vectors that are q-symmetric on the window
  (`fsh_mulVec_of_symOn`), and its rows are q-symmetric there (`symOn_row`), since `f e_i = 0` and the letter `e`
  of the tensor model is a symmetric matrix (`eLast_zero_symm`: the cap tensor is minus the cup tensor,
  `C_eq_neg_U`).  Testing it on `φ ⊗ u_k`, with `φ` the indicator of the other strands, and using the pairing gives
  its columns at the leading states.
* **The nested cup** `nestCup` joins strand `n - 1 - i` of one block to strand `i` of the other by the cup tensor
  `U`; it is `(-1)^n` times the kernel `capK` of the nested cap (`nestCup_eq_capK`, `nestCap_eq_sum`).  On two
  q-symmetric blocks it is `(-1)^j A^{n-2j} G(n, j)` for `j + k = n` and `0` otherwise (`sum_u_nestCup_u`, with
  `nestCap_u` of `QBinom.lean` and the weight conservation `nestCap_u_ne`).
* **The projected cup is `P⁻¹`** (`projCup_eq`): `(P ⊗ P) · cup = Σ_{j ≤ n} c_j u_j ⊗ u_{n-j}` with
  `c_j = (-1)^j A^{n-2j} / G(n, j)` (`cupCoeff`), and `c_j · cap(u_{n-j} ⊗ u_j) = 1`, the inverse of the q-binomial
  cap pairing (`cupCoeff_mul_nestCap`).  Its coordinates at the leading states are `c_j` on `j + k = n` and `0`
  elsewhere (`projCup_lead`).  On two windows `p, …, p + n - 1` and `q, …, q + n - 1` of any number of strands, with
  any factor on the other strands, the two boxes of `tensorCat` send the nested cup to this `projCup`
  (`fsh_mulVec_fsh_mulVec_cup`).
* **Genericity.**  The hypothesis `G(n, j) ≠ 0` follows from `[s] ≠ 0` for `1 ≤ s ≤ n` (`gb_ne_zero_of_qint`) and
  holds at every point `exp(i) ω^k` of the DFT grid (`gb_ne_zero_grid`), both through `gb_ne_zero`.
* **The weights**, at `|A| = 1`.  A cup or cap joins an up block to a down block, and
  `γ_o(j) γ_{¬o}(n - j) = |G(n, j)|` whichever is up (`gw_mul_gw_compl`).  Hence each term of a cup weighs `1`
  (`cup_weight`) and **a cup costs `n + 1`** (`cup_weight_sum`); **the cut cup costs `1`** (`cut_weight`: the cut
  block carries `u_0`, its partner `u_n`, `|c_0| = 1` and `γ_o(n) = 1`, with no genericity); and **the dual weight
  of a cap is at most `1`**, `|cap(u_j ⊗ u_k)| ≤ γ_o(j) γ_{¬o}(k)` (`norm_nestCap_u_le`, no genericity).

Not proved here: the layout of the plat's cups and caps as products over the pairs of its plans (`cupsOfK`,
`capsOfK`), and the assembly of these weights with the crossing bounds.

**Headlines.** `sum_u_mul_u`, `eq_opAt_jwM_of`, `fsh_val`, `sum_u_nestCup_u`, `projCup_eq`, `projCup_lead`,
`cupCoeff_mul_nestCap`, `fsh_mulVec_fsh_mulVec_cup`, `gb_ne_zero_of_qint`, `gb_ne_zero_grid`, `cup_weight_sum`,
`cut_weight`, `norm_nestCap_u_le`.
-/

namespace JonesRec.Recon.CoeffP
open JonesRec.Recon.Coeff JonesRec.TLC JonesRec.TLC.Tensor Matrix

/-! ### The bilinear pairing of the q-symmetric vectors -/

section Dot
variable {K : Type*} [Field K] (A : K)

/-- **The bilinear pairing of the q-symmetric vectors**: `Σ_f u_j(f) u_k(f) = δ_{jk} G_{A⁴}(n, j)`. -/
theorem sum_u_mul_u : ∀ (n j k : ℕ),
    ∑ f : Fin n → Fin 2, u A n j f * u A n k f = if j = k then gb (A ^ 4) n j else 0
  | 0, j, k => by
    rcases j with _ | j <;> rcases k with _ | k <;> simp [u]
  | n + 1, j, k => by
    simp only [Tensor.sum_snoc (fun f => u A (n + 1) j f * u A (n + 1) k f), u_succ_snoc, Fin.sum_univ_two,
      Fin.isValue, if_true, zero_ne_one, one_ne_zero, if_false, mul_zero, add_zero, zero_add]
    rcases j with _ | j <;> rcases k with _ | k
    · simp [sum_u_mul_u n 0 0]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero, mul_zero, zero_mul, pow_zero, one_mul]
      simp_rw [mul_left_comm (u A n 0 _)]
      rw [← Finset.mul_sum, sum_u_mul_u n 0 (k + 1), if_neg (by omega), if_neg (by omega), mul_zero]
    · simp only [Nat.add_one_ne_zero, ↓reduceIte, add_zero, mul_zero, zero_mul, pow_zero, mul_one]
      simp_rw [mul_assoc, one_mul]
      rw [← Finset.mul_sum, sum_u_mul_u n (j + 1) 0, if_neg (by omega), mul_zero]
    · simp only [Nat.add_one_ne_zero, if_false, Nat.add_sub_cancel]
      have e1 : ∀ x, (A ^ (2 * (j + 1)) * u A n (j + 1) x + 0) * (A ^ (2 * (k + 1)) * u A n (k + 1) x + 0) =
          (A ^ (2 * (j + 1)) * A ^ (2 * (k + 1))) * (u A n (j + 1) x * u A n (k + 1) x) := fun x => by ring
      simp_rw [e1]
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_u_mul_u n (j + 1) (k + 1), sum_u_mul_u n j k]
      by_cases hjk : j = k
      · subst hjk; simp only [if_true, gb_succ_succ]; ring
      · simp [hjk]

end Dot

/-! ### The Jones–Wenzl box on a window, in coordinates -/

section Proj
variable {K : Type*} [Field K] (A : K)

/-- The matrix of the projector onto the q-symmetric vectors of `m` strands, `Σ_{j ≤ m} u_j u_jᵀ / G(m, j)`. -/
noncomputable def jwM (m : ℕ) : M K m m :=
  fun f g => ∑ j ∈ Finset.range (m + 1), u A m j f * u A m j g / gb (A ^ 4) m j

/-- In the tensor model the cap tensor is minus the cup tensor. -/
theorem C_eq_neg_U (a b : Fin 2) : C A a b = -U A a b := by
  fin_cases a <;> fin_cases b <;> simp [C, U]

/-- The letter `e` of the tensor model is a symmetric matrix. -/
theorem eLast_zero_symm (F G : Fin (0 + 2) → Fin 2) : eLast A 0 F G = eLast A 0 G F := by
  rw [eLast_apply, eLast_apply, if_pos (Subsingleton.elim _ _), if_pos (Subsingleton.elim _ _), C_eq_neg_U,
    C_eq_neg_U]
  ring

variable {N : ℕ} (p : ℕ) {m : ℕ} (h : p + m ≤ N)

omit [Field K] in
/-- An operator on a window with a symmetric matrix is symmetric. -/
theorem opAt_symm {R : Type*} [Field R] {q r : ℕ} (hq : q + r ≤ N) (x : M R r r) (hx : ∀ f g, x f g = x g f)
    (F G : Fin N → Fin 2) : opAt q hq x F G = opAt q hq x G F := by
  unfold opAt
  by_cases hFG : Agree q r F G
  · rw [if_pos hFG, if_pos hFG.symm, hx]
  · rw [if_neg hFG, if_neg fun h' => hFG h'.symm]

/-- A matrix killed on the right by the letters of a window has q-symmetric rows on that window. -/
theorem symOn_row {Q : M K N N}
    (hQ : ∀ i (hi : i + 2 ≤ m), Q * opAt (p + i) (show p + i + 2 ≤ N by omega) (eLast A 0) = 0)
    (F : Fin N → Fin 2) : SymOn A p h (fun G => Q F G) := by
  intro i hi
  funext H
  have e := congrFun (congrFun (hQ i hi) F) H
  rw [Matrix.mul_apply, Matrix.zero_apply] at e
  simp only [mulVec, dotProduct, Pi.zero_apply]
  rw [← e]
  refine Finset.sum_congr rfl fun G _ => ?_
  rw [opAt_symm _ _ (eLast_zero_symm A)]
  ring

omit [Field K] in
/-- Agreement off the window is transitive. -/
theorem agree_iff_of_agree {f g : Fin N → Fin 2} (G0 : Fin N → Fin 2) (hfg : Agree p m f g) :
    Agree p m f G0 ↔ Agree p m g G0 :=
  ⟨fun H t ht => (hfg t ht).symm.trans (H t ht), fun H t ht => (hfg t ht).trans (H t ht)⟩

/-- **A projector onto the q-symmetric vectors of a window is determined by its fixed vectors and its rows.**
If `Q` fixes every vector that is q-symmetric on the window and has q-symmetric rows there, then
`Q = 1 ⊗ (Σ_j u_j u_jᵀ / G(m, j)) ⊗ 1`, at every `A ≠ 0` with `G(m, j) ≠ 0` for `j ≤ m`. -/
theorem eq_opAt_jwM_of (hA : A ≠ 0) (hG : ∀ j ≤ m, gb (A ^ 4) m j ≠ 0) {Q : M K N N}
    (hfix : ∀ x, SymOn A p h x → Q *ᵥ x = x) (hrow : ∀ F, SymOn A p h (fun G => Q F G)) :
    Q = opAt p h (jwM A m) := by
  have ha : ∀ F G, Q F G =
      ∑ k ∈ Finset.range (m + 1), Q F (setWin p h G (lead m k)) * u A m k (win p h G) := by
    intro F G
    have := congrFun (eq_sum_of_symOn A p h hA (hrow F)) G
    rw [this, Finset.sum_apply]
    rfl
  have hb : ∀ (G0 : Fin N → Fin 2) (k : ℕ), k ≤ m → ∀ F,
      Q F (setWin p h G0 (lead m k)) * gb (A ^ 4) m k = if Agree p m F G0 then u A m k (win p h F) else 0 := by
    intro G0 k hk F
    set φ : (Fin N → Fin 2) → K := fun G => if Agree p m G G0 then 1 else 0 with hφdef
    have hφ : OffWin p m φ := fun f g hfg => by simp only [hφdef, agree_iff_of_agree p G0 hfg]
    have hx := symOn_place A p h hφ (isSym_u A hA m k)
    have e := congrFun (hfix _ hx) F
    have lhs : (Q *ᵥ place p h φ (u A m k)) F = Q F (setWin p h G0 (lead m k)) * gb (A ^ 4) m k := by
      simp only [mulVec, dotProduct, place, hφdef]
      have : ∀ G, Q F G * ((if Agree p m G G0 then (1 : K) else 0) * u A m k (win p h G)) =
          if Agree p m G0 G then Q F G * u A m k (win p h G) else 0 := by
        intro G
        by_cases hG0 : Agree p m G G0
        · rw [if_pos hG0, if_pos hG0.symm]; ring
        · rw [if_neg hG0, if_neg fun h' => hG0 h'.symm]; ring
      simp_rw [this]
      rw [sum_agree p h G0]
      have hQ' : ∀ g', Q F (setWin p h G0 g') =
          ∑ l ∈ Finset.range (m + 1), Q F (setWin p h G0 (lead m l)) * u A m l g' := by
        intro g'
        rw [ha F]
        simp only [setWin_setWin, win_setWin]
      have hsum : ∑ g' : Fin m → Fin 2, Q F (setWin p h G0 g') * u A m k (win p h (setWin p h G0 g')) =
          ∑ l ∈ Finset.range (m + 1), Q F (setWin p h G0 (lead m l)) *
            ∑ g' : Fin m → Fin 2, u A m l g' * u A m k g' := by
        calc _ = ∑ g' : Fin m → Fin 2,
              (∑ l ∈ Finset.range (m + 1), Q F (setWin p h G0 (lead m l)) * u A m l g') * u A m k g' :=
              Finset.sum_congr rfl fun g' _ => by rw [← hQ' g', win_setWin]
          _ = _ := by
            simp_rw [Finset.sum_mul, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun g' _ => by ring
      rw [hsum]
      simp_rw [sum_u_mul_u]
      rw [Finset.sum_eq_single k]
      · simp
      · intro l _ hl; simp [hl]
      · intro hk'; exact absurd (Finset.mem_range.2 (by omega)) hk'
    rw [← lhs, e]
    simp only [place, hφdef]
    split_ifs <;> simp
  ext F G
  rw [ha F G]
  have hc : ∀ k ∈ Finset.range (m + 1), Q F (setWin p h G (lead m k)) * u A m k (win p h G) =
      if Agree p m F G then u A m k (win p h F) * u A m k (win p h G) / gb (A ^ 4) m k else 0 := by
    intro k hk
    have hk' : k ≤ m := Nat.lt_succ_iff.1 (Finset.mem_range.1 hk)
    rw [eq_div_of_mul_eq (hG k hk') (hb G k hk' F)]
    split_ifs
    · ring
    · simp
  rw [Finset.sum_congr rfl hc]
  simp only [opAt, jwM]
  split_ifs
  · rfl
  · simp

/-- **The Jones–Wenzl box on a window, in coordinates**: `f = 1 ⊗ (Σ_{j ≤ m} u_j u_jᵀ / G(m, j)) ⊗ 1`, at every
`A ≠ 0` where the box exists and `G(m, j) ≠ 0` for `j ≤ m`. -/
theorem fsh_val (hA : A ≠ 0) (hΔ : JW.Good ((tensorCat A hA).tlShift N p) m)
    (hG : ∀ j ≤ m, gb (A ^ 4) m j ≠ 0) : ((tensorCat A hA).fsh N p m).1 = opAt p h (jwM A m) := by
  refine eq_opAt_jwM_of A p h hA hG (fun x hx => fsh_mulVec_of_symOn A hA p h hx) (symOn_row A p h ?_)
  intro i hi
  have e := JW.f_mul_e ((tensorCat A hA).tlShift N p) m (by simp only [TLCat.tlShift_N]; omega) hΔ
    (i := i + 1) (by omega) (by omega)
  have e' := congrArg Subtype.val e
  rw [tensorCat_mul_val] at e'
  simp only [TLCat.tlShift_e] at e'
  rw [show p + (i + 1) = p + i + 1 by ring, tensorCat_e_val A hA N (p + i) (by omega)] at e'
  exact e'

end Proj


/-! ### The nested cup, and its projection in the `u ⊗ u` coordinates -/

section Cup
variable {K : Type*} [Field K] (A : K)

/-- The nested cap of two blocks of `n` strands as a bilinear kernel: strand `n - 1 - i` of the first block is capped
with strand `i` of the second. -/
def capK (n : ℕ) (f g : Fin n → Fin 2) : K := ∏ i : Fin n, C A (f (Fin.rev i)) (g i)

/-- **The nested cup** of two blocks of `n` strands: strand `n - 1 - i` of the first block is joined to strand `i`
of the second by the cup tensor `U`. -/
def nestCup (n : ℕ) (f g : Fin n → Fin 2) : K := ∏ i : Fin n, U A (f (Fin.rev i)) (g i)

/-- The cup tensor is minus the cap tensor, so the nested cup is `(-1)^n` times the nested cap kernel. -/
theorem nestCup_eq_capK (n : ℕ) (f g : Fin n → Fin 2) : nestCup A n f g = (-1) ^ n * capK A n f g := by
  have hU : ∀ a b : Fin 2, U A a b = -1 * C A a b := fun a b => by rw [C_eq_neg_U]; ring
  simp only [nestCup, capK, hU, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Peeling the outer pair of the nested cap kernel. -/
theorem capK_snoc_cons (n : ℕ) (f g : Fin n → Fin 2) (a b : Fin 2) :
    capK A (n + 1) (Fin.snoc f a) (Fin.cons b g) = C A a b * capK A n f g := by
  simp only [capK, Fin.prod_univ_succ, Fin.rev_zero, Fin.snoc_last, Fin.cons_zero, Fin.rev_succ,
    Fin.snoc_castSucc, Fin.cons_succ]

omit [Field K] in
/-- A sum over `Fin (k + 1) → Fin 2` is a sum over the first bit and the rest. -/
theorem sum_cons' {R : Type*} [AddCommMonoid R] {k : ℕ} (F : (Fin (k + 1) → Fin 2) → R) :
    ∑ g, F g = ∑ b : Fin 2, ∑ g' : Fin k → Fin 2, F (Fin.cons b g') := by
  rw [← (Fin.consEquiv fun _ => Fin 2).sum_comp, Fintype.sum_prod_type]
  rfl

/-- `nestCap` is the bilinear form of the kernel `capK`. -/
theorem nestCap_eq_sum : ∀ (n : ℕ) (x y : V K n),
    nestCap A n x y = ∑ f, ∑ g, x f * capK A n f g * y g
  | 0, x, y => by
    have hf : ∀ f : Fin 0 → Fin 2, f = Fin.elim0 := fun f => Subsingleton.elim _ _
    simp [nestCap, capK, Fintype.sum_unique, hf]
  | n + 1, x, y => by
    rw [nestCap]
    rw [Tensor.sum_snoc (α := Fin 2) (β := K) (k := n)]
    simp only [sum_cons' (R := K) (k := n)]
    simp_rw [capK_snoc_cons, nestCap_eq_sum n, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_comm (β := K)]
    refine Finset.sum_congr rfl fun a _ => ?_
    conv_rhs => rw [Finset.sum_comm (β := K)]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring

/-- The cap pairs `u_j` with `u_k` only for `j + k = n` (the weight is conserved). -/
theorem nestCap_u_ne (hA : A ≠ 0) : ∀ (n j k : ℕ), j + k ≠ n → nestCap A n (u A n j) (u A n k) = 0
  | 0, j, k, h => by
    simp only [nestCap, u]
    split_ifs <;> first | omega | simp
  | n + 1, j, k, h => by
    simp only [nestCap, Fin.sum_univ_two, C, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
      Matrix.cons_val_fin_one, zero_mul, zero_add, add_zero]
    rw [u_snoc_zero_fun, u_cons_zero_fun, nestCap_smul_left]
    rcases j with _ | j
    · rw [u_snoc_one_fun_zero, nestCap_zero_left]
      rcases k with _ | k
      · have hz : (fun g => u A (n + 1) 0 (Fin.cons 1 g)) = 0 := funext fun g => u_cons_one_zero A n g
        rw [hz, nestCap_zero_right]; ring
      · rw [u_cons_one_fun A hA, nestCap_smul_right, nestCap_u_ne hA n 0 k (by omega)]; ring
    · rw [u_snoc_one_fun, nestCap_u_ne hA n j k (by omega)]
      rcases k with _ | k
      · have hz : (fun g => u A (n + 1) 0 (Fin.cons 1 g)) = 0 := funext fun g => u_cons_one_zero A n g
        rw [hz, nestCap_zero_right]; ring
      · rw [u_cons_one_fun A hA, nestCap_smul_right, nestCap_u_ne hA n (j + 1) k (by omega)]; ring

/-- **The cup on two q-symmetric blocks**: `Σ u_j(f) cup(f, g) u_k(g) = (-1)^j A^{n-2j} G(n, j)` if `j + k = n`,
and `0` otherwise. -/
theorem sum_u_nestCup_u (hA : A ≠ 0) (n j k : ℕ) :
    ∑ f, ∑ g, u A n j f * nestCup A n f g * u A n k g =
      if j + k = n then (-1) ^ j * A ^ n / A ^ (2 * j) * gb (A ^ 4) n j else 0 := by
  have e : ∑ f, ∑ g, u A n j f * nestCup A n f g * u A n k g = (-1) ^ n * nestCap A n (u A n j) (u A n k) := by
    rw [nestCap_eq_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [nestCup_eq_capK]; ring
  rw [e]
  split_ifs with hjk
  · rw [nestCap_u A hA n j k hjk, ← hjk, pow_add]
    have : ((-1 : K) ^ j * (-1) ^ k) * (-1) ^ k = (-1) ^ j := by
      rw [mul_assoc, ← pow_add, ← two_mul, pow_mul]; simp
    linear_combination (A ^ (j + k) / A ^ (2 * j) * gb (A ^ 4) (j + k) j) * this
  · rw [nestCap_u_ne A hA n j k hjk, mul_zero]

/-- The projection of the nested cup by the Jones–Wenzl boxes of its two blocks, `(P ⊗ P) · cup`, with `P = jwM`. -/
noncomputable def projCup (n : ℕ) (f g : Fin n → Fin 2) : K :=
  ∑ f', ∑ g', jwM A n f f' * jwM A n g g' * nestCup A n f' g'

/-- The coefficient of `u_j ⊗ u_{n-j}` in the projected cup, `(-1)^j A^{n-2j} / G(n, j)`. -/
noncomputable def cupCoeff (n j : ℕ) : K := (-1) ^ j * A ^ n / (A ^ (2 * j) * gb (A ^ 4) n j)

/-- **The projected nested cup in `u ⊗ u` coordinates**: `(P ⊗ P) · cup = Σ_{j ≤ n} c_j u_j ⊗ u_{n-j}` with
`c_j = (-1)^j A^{n-2j} / G(n, j)` (`cupCoeff`), at every `A ≠ 0` with `G(n, j) ≠ 0` for `j ≤ n`. -/
theorem projCup_eq (hA : A ≠ 0) (n : ℕ) (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0) (f g : Fin n → Fin 2) :
    projCup A n f g = ∑ j ∈ Finset.range (n + 1), cupCoeff A n j * u A n j f * u A n (n - j) g := by
  have e1 : projCup A n f g = ∑ j ∈ Finset.range (n + 1), ∑ k ∈ Finset.range (n + 1),
      u A n j f * u A n k g / (gb (A ^ 4) n j * gb (A ^ 4) n k) *
        ∑ f', ∑ g', u A n j f' * nestCup A n f' g' * u A n k g' := by
    simp only [projCup, jwM, Finset.sum_mul_sum, Finset.sum_mul, Finset.mul_sum]
    simp only [Finset.sum_comm (s := (Finset.univ : Finset (Fin n → Fin 2))) (t := Finset.range (n + 1))]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    refine Finset.sum_congr rfl fun f' _ => Finset.sum_congr rfl fun g' _ => ?_
    field_simp
  rw [e1]
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  simp_rw [sum_u_nestCup_u A hA]
  rw [Finset.sum_eq_single (n - j)]
  · rw [if_pos (by omega), gb_symm _ hj', cupCoeff]
    have := hG j hj'
    field_simp
  · intro k _ hk; rw [if_neg (by omega), mul_zero]
  · intro hk; exact absurd (Finset.mem_range.2 (by omega)) hk

/-- The coordinates of the projected cup: at the leading states it is `c_j` on `j + k = n` and `0` elsewhere. -/
theorem projCup_lead (hA : A ≠ 0) (n : ℕ) (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0) {j k : ℕ} (hj : j ≤ n) (hk : k ≤ n) :
    projCup A n (lead n j) (lead n k) = if j + k = n then cupCoeff A n j else 0 := by
  rw [projCup_eq A hA n hG, Finset.sum_eq_single j]
  · rw [u_lead A n j j hj, u_lead A n (n - j) k hk, if_pos rfl]
    split_ifs with h1 h2 h2
    · ring
    · omega
    · omega
    · ring
  · intro i _ hi; rw [u_lead A n i j hj, if_neg hi]; ring
  · intro h; exact absurd (Finset.mem_range.2 (by omega)) h

/-- **The projected cup is the inverse of the cap pairing** (`= P⁻¹`): `c_j · cap(u_{n-j} ⊗ u_j) = 1`. -/
theorem cupCoeff_mul_nestCap (hA : A ≠ 0) {n j : ℕ} (hj : j ≤ n) (hG : gb (A ^ 4) n j ≠ 0) :
    cupCoeff A n j * nestCap A n (u A n (n - j)) (u A n j) = 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hj
  have e : gb (A ^ 4) (j + m) m = gb (A ^ 4) (j + m) j := by
    rw [← gb_symm _ (show j ≤ j + m by omega)]; congr 1; omega
  rw [nestCap_u A hA (j + m) (j + m - j) j (by omega), show j + m - j = m by omega, e, cupCoeff]
  have h2 : ((-1 : K) ^ j) * (-1) ^ j = 1 := by rw [← pow_add, ← two_mul, pow_mul]; simp
  field_simp
  rw [show ((-1 : K) ^ j) ^ 2 = 1 by rw [sq, h2]]
  ring

/-- **The projected cup on two windows of the tensor model.**  A nested cup joining the window `p, …, p + n - 1` to
the window `q, …, q + n - 1` (`p + n ≤ q`), with any factor `φ` on the other strands, is projected by the two
Jones–Wenzl boxes to `φ · projCup`, i.e. to `φ · Σ_j c_j u_j ⊗ u_{n-j}` (`projCup_eq`). -/
theorem fsh_mulVec_fsh_mulVec_cup (hA : A ≠ 0) {N p q n : ℕ} (h1 : p + n ≤ N) (h2 : q + n ≤ N) (hd : p + n ≤ q)
    (hΔ1 : JW.Good ((tensorCat A hA).tlShift N p) n) (hΔ2 : JW.Good ((tensorCat A hA).tlShift N q) n)
    (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0) {φ : (Fin N → Fin 2) → K} (hφ1 : OffWin p n φ) (hφ2 : OffWin q n φ)
    (F : Fin N → Fin 2) :
    (((tensorCat A hA).fsh N p n).1 *ᵥ (((tensorCat A hA).fsh N q n).1 *ᵥ
        fun G => φ G * nestCup A n (win p h1 G) (win q h2 G))) F =
      φ F * projCup A n (win p h1 F) (win q h2 F) := by
  rw [fsh_val A p h1 hA hΔ1 hG, fsh_val A q h2 hA hΔ2 hG, opAt_mulVec_apply]
  simp_rw [opAt_mulVec_apply, win_setWin_disjoint p h1 h2 (Or.inl hd), win_setWin,
    win_setWin_disjoint q h2 h1 (Or.inr hd), win_setWin]
  rw [projCup, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g1 _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun g2 _ => ?_
  rw [hφ2 _ _ (agree_setWin q h2 _ g2).symm, hφ1 _ _ (agree_setWin p h1 F g1).symm]
  ring

end Cup

/-! ### Genericity: the Gaussian binomials do not vanish where the quantum integers do not -/

section Generic
variable {K : Type*} [Field K] {A : K}

/-- `[s] ≠ 0` gives `(A⁴)^s ≠ 1`. -/
theorem pow_four_pow_ne_one_of_qint (hA : A ≠ 0) {s : ℕ} (hs : Engine.qint A s ≠ 0) : (A ^ 4) ^ s ≠ 1 := by
  intro h1
  apply hs
  unfold Engine.qint
  have e : A ^ ((2 * s : ℕ) : ℤ) = A ^ (-((2 * s : ℕ) : ℤ)) := by
    rw [_root_.zpow_neg]
    apply eq_inv_of_mul_eq_one_left
    rw [← zpow_add₀ hA, show (((2 * s : ℕ) : ℤ) + ((2 * s : ℕ) : ℤ)) = ((4 * s : ℕ) : ℤ) by push_cast; ring,
      zpow_natCast, pow_mul, h1]
  rw [e, sub_self, zero_div]

/-- **Genericity from the quantum integers**: if `[s] ≠ 0` for `1 ≤ s ≤ n`, then `G_{A⁴}(n, j) ≠ 0` for `j ≤ n`. -/
theorem gb_ne_zero_of_qint (hA : A ≠ 0) {n : ℕ} (hq : ∀ s, 1 ≤ s → s ≤ n → Engine.qint A s ≠ 0) :
    ∀ j ≤ n, gb (A ^ 4) n j ≠ 0 :=
  gb_ne_zero _ fun s h1 h2 => pow_four_pow_ne_one_of_qint hA (hq s h1 h2)

end Generic

open Complex in
/-- **Genericity on the DFT grid**: at every grid point `A = exp(i) ω^k`, `G_{A⁴}(n, j) ≠ 0` for `j ≤ n`. -/
theorem gb_ne_zero_grid {ω : ℂ} {K : ℕ} (hK : 0 < K) (hω : IsPrimitiveRoot ω K) (k n : ℕ) :
    ∀ j ≤ n, gb ((exp I * ω ^ k) ^ 4) n j ≠ 0 :=
  gb_ne_zero _ fun s h1 _ => by
    rw [← pow_mul]; exact grid_pow_ne_one hK hω k (4 * s) (by omega)

/-! ### The cup and cap weights on the unit circle -/

section Weights

/-- The weights of a cup or a cap joining an up block to a down block: `γ_o(j) γ_{¬o}(n - j) = |G(n, j)|`,
whichever block is up. -/
theorem gw_mul_gw_compl (t : ℂ) (o : Bool) {n j : ℕ} (hj : j ≤ n) :
    gw t n o j * gw t n (!o) (n - j) = ‖gb t n j‖ := by
  have hc : (0 : ℝ) < Real.sqrt (n.choose j) := Real.sqrt_pos.2 (by exact_mod_cast Nat.choose_pos hj)
  cases o
  · simp only [gw, Bool.not_false, if_true, Bool.false_eq_true, if_false, Nat.choose_symm hj, gb_symm t hj]
    field_simp
  · simp only [gw, Bool.not_true, if_true, Bool.false_eq_true, if_false, Nat.choose_symm hj]
    field_simp

/-- At either end of a block the weight is `1`, up or down. -/
theorem gw_zero (t : ℂ) (n : ℕ) (o : Bool) : gw t n o 0 = 1 := by
  cases o <;> simp [gw]

theorem gw_self (t : ℂ) (n : ℕ) (o : Bool) : gw t n o n = 1 := by
  cases o <;> simp [gw]

variable {A : ℂ} (hA1 : ‖A‖ = 1)
include hA1

/-- A point of the unit circle is nonzero. -/
theorem A_ne_zero_of_norm : A ≠ 0 := by
  intro h; rw [h, norm_zero] at hA1; exact zero_ne_one hA1

/-- On the unit circle `|c_j| = 1 / |G(n, j)|`. -/
theorem norm_cupCoeff (n j : ℕ) : ‖cupCoeff A n j‖ = 1 / ‖gb (A ^ 4) n j‖ := by
  simp [cupCoeff, norm_div, norm_mul, norm_pow, hA1]

/-- **Each term of a cup weighs `1`**: `|c_j| γ_o(j) γ_{¬o}(n - j) = 1`, whichever block is up. -/
theorem cup_weight (o : Bool) {n j : ℕ} (hj : j ≤ n) (hG : gb (A ^ 4) n j ≠ 0) :
    ‖cupCoeff A n j‖ * (gw (A ^ 4) n o j * gw (A ^ 4) n (!o) (n - j)) = 1 := by
  rw [norm_cupCoeff hA1, gw_mul_gw_compl _ o hj, one_div, inv_mul_cancel₀ (norm_ne_zero_iff.2 hG)]

/-- **A cup costs `n + 1`**: `Σ_{j ≤ n} |c_j| γ_o(j) γ_{¬o}(n - j) = n + 1`, at every `A` on the unit circle with
`G(n, j) ≠ 0` for `j ≤ n` (e.g. on the DFT grid, `gb_ne_zero_grid`). -/
theorem cup_weight_sum (o : Bool) (n : ℕ) (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0) :
    ∑ j ∈ Finset.range (n + 1), ‖cupCoeff A n j‖ * (gw (A ^ 4) n o j * gw (A ^ 4) n (!o) (n - j)) = n + 1 := by
  rw [Finset.sum_congr rfl fun j hj => cup_weight hA1 o (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj))
    (hG j (Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)))]
  simp

/-- **The cut cup weighs `1`**: the cut block carries `u_0`, its partner `u_n`, and `|c_0| γ_o(n) = 1` for either
orientation of the partner, with no genericity. -/
theorem cut_weight (n : ℕ) (o : Bool) : ‖cupCoeff A n 0‖ * gw (A ^ 4) n o n = 1 := by
  rw [norm_cupCoeff hA1, gw_self]; simp

/-- **The dual weight of a cap is at most `1`**: `|cap(u_j ⊗ u_k)| ≤ γ_o(j) γ_{¬o}(k)`, whichever block is up
(with equality for `j + k = n`; the cap vanishes otherwise).  No genericity. -/
theorem norm_nestCap_u_le (o : Bool) (n j k : ℕ) :
    ‖nestCap A n (u A n j) (u A n k)‖ ≤ gw (A ^ 4) n o j * gw (A ^ 4) n (!o) k := by
  by_cases hjk : j + k = n
  · obtain rfl : k = n - j := by omega
    rw [nestCap_u A (A_ne_zero_of_norm hA1) n j (n - j) hjk, gw_mul_gw_compl _ o (by omega : j ≤ n)]
    simp [norm_div, norm_mul, norm_pow, hA1]
  · rw [nestCap_u_ne A (A_ne_zero_of_norm hA1) n j k hjk, norm_zero]
    exact mul_nonneg (gw_nonneg _ _ _ _) (gw_nonneg _ _ _ _)

end Weights

end JonesRec.Recon.CoeffP

#print axioms JonesRec.Recon.CoeffP.sum_u_mul_u
#print axioms JonesRec.Recon.CoeffP.eq_opAt_jwM_of
#print axioms JonesRec.Recon.CoeffP.fsh_val
#print axioms JonesRec.Recon.CoeffP.sum_u_nestCup_u
#print axioms JonesRec.Recon.CoeffP.projCup_eq
#print axioms JonesRec.Recon.CoeffP.projCup_lead
#print axioms JonesRec.Recon.CoeffP.cupCoeff_mul_nestCap
#print axioms JonesRec.Recon.CoeffP.fsh_mulVec_fsh_mulVec_cup
#print axioms JonesRec.Recon.CoeffP.gb_ne_zero_of_qint
#print axioms JonesRec.Recon.CoeffP.gb_ne_zero_grid
#print axioms JonesRec.Recon.CoeffP.cup_weight_sum
#print axioms JonesRec.Recon.CoeffP.cut_weight
#print axioms JonesRec.Recon.CoeffP.norm_nestCap_u_le
