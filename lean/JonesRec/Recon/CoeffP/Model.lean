import JonesRec.Recon.CoeffP.Coeffs
import JonesRec.Recon.CoeffP.Cup
import JonesRec.Recon.CoeffM.Norm
import JonesRec.TL.Plat.CupState
import JonesRec.Recon.Plat.Merge
import JonesRec.TL.Tensor.Entry

/-!
# The Sym-coefficient model of a plat

Part of the sharp plat coefficient bound.  In the tensor model the plat highest-weight sum is a sum over the states
`J` of the cables `1, …, 2b - 1` (cable `0` cut in the state `u₀`) of two factors: the projected cups of the bottom
pairing read at the leading words `(0ⁿ, lead J)`, and the caps of the top pairing applied to the cabled braid of
`u₀ ⊗ u_J`.  This file computes the cups and caps pair by pair in the q-symmetric basis `u_j` of the cables
(`Coeff/Pass.lean`), sets up the orientation-weighted norm of `CoeffP/CrossBound.lean` on all `2b` cables, and bounds
the two factors: each cabled letter costs `3^n`, the caps at most `1`, each cup `n + 1` and the cut cup `1`.  Write
`t = A⁴`, `G = gb t`, `γ_up(j) = √C(n, j)`, `γ_down(j) = |G(n, j)| / √C(n, j)` (`gw`).

* **Pairs of an insertion plan.**  `pairProd Φ plan L g` is the product of `Φ` over the pairs of the plan, in its
  own order: the head `m` pairs cables `m` and `m + 1` of `L` cables, the tail pairs the others (`skip2`).
  `PlanRel r` asks `r` on every pair and `PlanAlt` that an orientation alternates on every pair.  A sum over the
  data of all cables of a product over the pairs factorises pair by pair (`sum_pairProd`, through `split2`); a
  product over the pairs is bounded by a product over the cables (`pairProd_le_prod`) or pair by pair
  (`pairProd_le_pow`).
* **The orientation-weighted norm** `gnormO t n k o x = Σ_J |x(lead J)| Π_i γ_{o i}(J i)` on `k + 1` cables.  On a
  basis vector it is `Π_i γ_{o i}(J i)` (`gnormO_tensM_u`).  A cabled crossing on a basis vector is the sum of
  formula (E) (`Xab_place2_pos_range`, `Xab_place2_neg_range`) with the other cables riding along (`tensM_eq_place2`),
  so its norm, with the orientations moved with the strands, is at most `3^n` times (`gnormO_Xab_basis`, from
  `cross_bound_pos_E`, `cross_bound_neg_E`).  On vectors q-symmetric on every cable: `gnormO_crossM_le`, and along a
  valid word, with the orientation carried by the word's permutation, `Γ_{o ∘ π⁻¹}(cable x) ≤ 3^{n |w|} Γ_o(x)`
  (`gnormO_cableM_le`).  The cut basis vector `u₀ ⊗ u_J` has norm `Π_p γ(J p)` (`gnormO_tensM_cons`).
* **Cups and caps in the tensor model.**  `cabT` reads a cable of the `tgtN` layout, `dropT` removes two cables, and
  `InsAt Φ m` says that a map inserts the pair function `Φ` on two new cables after cable `m`.  Entrywise, nested
  cups at the right end are products of the cup tensor (`cupsG_mulVec`, from `cupP_apply`), so the bare cabled cup
  inserts the nested cup (`cupE_mulVec`, `insAt_insCK`) and the projected one inserts `projCup`
  (`cupRP_mulVec`, `insAt_insPK`, from `fsh_mulVec_fsh_mulVec_cup`); the extra cables on the right ride along
  (`wrn_mulVec`, `InsAt.wrn`).  Hence the cups of a valid plan are `Π_pairs nestCup` (`cupsOfK_col`) and the cable
  projectors after them `Π_pairs projCup` (`PoutC_cupsOfK_col`, through `PoutC_insCK`).  The caps are the transposes
  of the cups up to `(-1)^n` per pair (`capP_eq_neg_transpose`, `capsG_eq_transpose`, `insCapK_eq_transpose`), so
  they are `Π_pairs capK` (`capsOfK_row`).
* **In the cable coordinates** of `CoeffM/Cable.lean` (`NS` layout, the cast `eqH`): the projected cups at the
  leading words are `Π_pairs cupPair`, `cupPair(x, y) = c_x` for `x + y = n` and `0` otherwise (`projCups_lead`,
  from `projCup_lead`), and the caps against a tensor product are `Π_pairs cap(v a ⊗ v b)` (`caps_dot_tensM`).
* **On the unit circle.**  For an orientation alternating on the caps the caps are at most the norm
  (`norm_caps_dot_le`, from `norm_nestCap_u_le`).  The summed weight of a cup between an up and a down cable is
  `n + 1` (`cupTheta_gw`, `cup_weight_sum`), and `1` for the cut cup (`cupTheta_cut`, `cut_weight`); so over the
  pairs of an alternating plan the summed cup weights are at most `(n + 1)^{#pairs}` (`cup_pairs_le`), and
  `(n + 1)^{#pairs - 1}` with the cut (`cup_pairs_cut_le`, `sum_cups_le`).
* **The orientation of a plat** (`platOri`): cable `c` runs upward in the walk's orientation, `upAt P (c + 1)`.  It
  alternates on the cups (`platOri_bot`) and, carried up through the braid, on the caps (`platOri_top`): the bottom
  pairing and the cap return are fixed-point-free involutions whose product has no orbit through both ends of a cup
  (`InvPair.bipartite`), so the least elements of the orbits of `s` and of its partner differ (`upAt_partner_ne`,
  `upAt_capRet_ne`); `planAlt_of_partner` reads an alternating orientation off the partner map `planPartner`.
* **Headline** `hw_terms_le`: for a plat on `2b` cables, at every `a` on the unit circle with `Δ_j ≠ 0` for `j < n`
  and `G(n, j) ≠ 0` for `j ≤ n`, the terms of the highest-weight sum satisfy
  `Σ_J |(PoutM · cups)(0ⁿ, lead J)| · |caps(β (u₀ ⊗ u_J))| ≤ (n + 1)^{b - 1} 3^{n |w|}`.  No knot hypothesis is
  used.

The pair formulas for the cups, the projected cups and the caps were checked numerically before the proofs against
the recursions `cupsOfK`, `capsOfK`, `PoutC` of the tensor model on random valid plans (colours `n ≤ 2`, up to three
pairs), and so were the cup sums, the multi-cable oriented crossing bound and the alternation of the walk's
orientation on random plats.

Not here: that the plat highest-weight sum is `frame · Σ_J w(J) (PoutM · cups)(0ⁿ, lead J) · caps(β (u₀ ⊗ u_J))`
(the plat trace formula and the rank-one cup–caps), and the resulting coefficient bound for `jonesPolyP`.

**Headlines.** `hw_terms_le`, `gnormO_cableM_le`, `gnormO_crossM_le`, `gnormO_Xab_basis`, `norm_caps_dot_le`,
`sum_cups_le`, `projCups_lead`, `caps_dot_tensM`, `cupsOfK_col`, `PoutC_cupsOfK_col`, `capsOfK_row`, `platOri_bot`,
`platOri_top`, `sum_pairProd`.
-/

namespace JonesRec.Recon.CoeffP
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Tensor JonesRec.Recon.Coeff JonesRec.Recon.CoeffM Matrix

/-! ### Pairings by insertion plans -/

section Pairs

/-- The cables other than `m`, `m + 1` of `K + 2` cables: `c ↦ c` for `c < m`, `c ↦ c + 2` otherwise. -/
def skip2 {K : ℕ} (m : ℕ) (c : Fin K) : Fin (K + 2) := ⟨if (c : ℕ) < m then c else c + 2, by split_ifs <;> omega⟩

theorem skip2_val {K : ℕ} (m : ℕ) (c : Fin K) :
    ((skip2 m c : Fin (K + 2)) : ℕ) = if (c : ℕ) < m then (c : ℕ) else (c : ℕ) + 2 :=
  rfl

/-- Put `x`, `y` on cables `m`, `m + 1` and `g` on the others. -/
def ins2 {X : Type*} {K : ℕ} (m : ℕ) (hm : m ≤ K) (x y : X) (g : Fin K → X) (i : Fin (K + 2)) : X :=
  if h : (i : ℕ) < m then g ⟨i, by omega⟩ else if h1 : (i : ℕ) = m then x else if h2 : (i : ℕ) = m + 1 then y else
    g ⟨i - 2, by have := i.isLt; omega⟩

variable {X : Type*} {K : ℕ} (m : ℕ) (hm : m ≤ K)

theorem ins2_m (x y : X) (g : Fin K → X) : ins2 m hm x y g ⟨m, by omega⟩ = x := by simp [ins2]

theorem ins2_m1 (x y : X) (g : Fin K → X) : ins2 m hm x y g ⟨m + 1, by omega⟩ = y := by simp [ins2]

theorem ins2_skip2 (x y : X) (g : Fin K → X) (c : Fin K) : ins2 m hm x y g (skip2 m c) = g c := by
  unfold ins2
  have hv := skip2_val m c
  split_ifs with h1 h2 h3
  all_goals first
    | (congr 1; ext; simp only; split_ifs at hv <;> omega)
    | (exfalso; split_ifs at hv <;> omega)

theorem ins2_eta (g : Fin (K + 2) → X) :
    ins2 m hm (g ⟨m, by omega⟩) (g ⟨m + 1, by omega⟩) (g ∘ skip2 m) = g := by
  funext i
  unfold ins2
  split_ifs with h1 h2 h3
  · simp only [Function.comp]; congr 1; ext; simp [skip2_val, h1]
  · congr 1; ext; simp [h2]
  · congr 1; ext; simp [h3]
  · simp only [Function.comp]; congr 1; ext; rw [skip2_val]; simp only; split_ifs <;> omega

/-- The data on `K + 2` cables is the data on cables `m`, `m + 1` and on the others. -/
def split2 : (Fin (K + 2) → X) ≃ X × X × (Fin K → X) where
  toFun g := (g ⟨m, by omega⟩, g ⟨m + 1, by omega⟩, g ∘ skip2 m)
  invFun p := ins2 m hm p.1 p.2.1 p.2.2
  left_inv g := ins2_eta m hm g
  right_inv p := by
    obtain ⟨x, y, g⟩ := p
    simp only [Prod.mk.injEq]
    exact ⟨ins2_m m hm x y g, ins2_m1 m hm x y g, funext fun c => ins2_skip2 m hm x y g c⟩

/-- A sum over the data on `K + 2` cables: the cables `m`, `m + 1` first. -/
theorem sum_split2 [Fintype X] {M : Type*} [AddCommMonoid M] (F : (Fin (K + 2) → X) → M) :
    ∑ g, F g = ∑ x, ∑ y, ∑ g' : Fin K → X, F (ins2 m hm x y g') := by
  rw [← (split2 m hm).symm.sum_comp, Fintype.sum_prod_type, Finset.sum_congr rfl fun x _ => Fintype.sum_prod_type _]
  rfl

theorem skip2_eq_succAbove (c : Fin K) :
    skip2 m c = (⟨m, by omega⟩ : Fin (K + 2)).succAbove ((⟨m, by omega⟩ : Fin (K + 1)).succAbove c) := by
  ext
  simp only [skip2_val, Fin.succAbove, Fin.lt_def, Fin.val_castSucc]
  split_ifs <;> simp_all; omega

/-- A product over `K + 2` cables: the cables `m`, `m + 1` first. -/
theorem prod_split2 {M : Type*} [CommMonoid M] (f : Fin (K + 2) → M) :
    ∏ i, f i = f ⟨m, by omega⟩ * f ⟨m + 1, by omega⟩ * ∏ c : Fin K, f (skip2 m c) := by
  rw [Fin.prod_univ_succAbove f ⟨m, by omega⟩, Fin.prod_univ_succAbove _ ⟨m, by omega⟩, mul_assoc]
  have e : (⟨m, by omega⟩ : Fin (K + 2)).succAbove (⟨m, by omega⟩ : Fin (K + 1)) = ⟨m + 1, by omega⟩ := by
    ext; simp [Fin.succAbove]
  rw [e]
  congr 2
  exact Finset.prod_congr rfl fun c _ => by rw [← skip2_eq_succAbove m hm c]

end Pairs

section PairProd
variable {X : Type*}

/-- **The product over the pairs of an insertion plan.**  The head `m` of the plan pairs cables `m` and `m + 1`
of `K + 2` cables; the tail pairs the others (`skip2`).  `Φ` is evaluated on the data of the two cables of each
pair, left cable first.  (`0` when the plan does not fit the cables.) -/
def pairProd {R : Type*} [CommMonoidWithZero R] (Φ : X → X → R) : List ℕ → (K : ℕ) → (Fin K → X) → R
  | [], _, _ => 1
  | _ :: _, 0, _ => 0
  | _ :: _, 1, _ => 0
  | m :: plan, K + 2, g =>
    if h : m ≤ K then Φ (g ⟨m, by omega⟩) (g ⟨m + 1, by omega⟩) * pairProd Φ plan K (g ∘ skip2 m) else 0

/-- **A relation on every pair of an insertion plan** (and the plan fits the cables). -/
def PlanRel (r : X → X → Prop) : List ℕ → (K : ℕ) → (Fin K → X) → Prop
  | [], K, _ => K = 0
  | _ :: _, 0, _ => False
  | _ :: _, 1, _ => False
  | m :: plan, K + 2, g => ∃ _ : m ≤ K, r (g ⟨m, by omega⟩) (g ⟨m + 1, by omega⟩) ∧ PlanRel r plan K (g ∘ skip2 m)

/-- **An orientation alternating on the pairs** of a plan: the two cables of each pair run opposite ways. -/
def PlanAlt (plan : List ℕ) (K : ℕ) (o : Fin K → Bool) : Prop := PlanRel (· ≠ ·) plan K o

theorem pairProd_cons {R : Type*} [CommMonoidWithZero R] (Φ : X → X → R) (m : ℕ) (plan : List ℕ) {K : ℕ}
    (hm : m ≤ K) (g : Fin (K + 2) → X) :
    pairProd Φ (m :: plan) (K + 2) g = Φ (g ⟨m, by omega⟩) (g ⟨m + 1, by omega⟩) * pairProd Φ plan K (g ∘ skip2 m) := by
  simp [pairProd, hm]

theorem pairProd_map {Y R : Type*} [CommMonoidWithZero R] (Φ : Y → Y → R) (f : X → Y) :
    ∀ (plan : List ℕ) (K : ℕ) (g : Fin K → X), pairProd Φ plan K (f ∘ g) = pairProd (fun a b => Φ (f a) (f b)) plan K g
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: _, 1, _ => rfl
  | m :: plan, K + 2, g => by
    by_cases hm : m ≤ K
    · rw [pairProd_cons _ m plan hm, pairProd_cons _ m plan hm, ← pairProd_map Φ f plan K (g ∘ skip2 m)]; rfl
    · simp [pairProd, hm]

theorem planRel_map {Y : Type*} (r : Y → Y → Prop) (f : X → Y) :
    ∀ (plan : List ℕ) (K : ℕ) (g : Fin K → X), PlanRel r plan K (f ∘ g) ↔ PlanRel (fun a b => r (f a) (f b)) plan K g
  | [], _, _ => Iff.rfl
  | _ :: _, 0, _ => Iff.rfl
  | _ :: _, 1, _ => Iff.rfl
  | m :: plan, K + 2, g => by
    simp only [PlanRel]
    rw [← planRel_map r f plan K (g ∘ skip2 m)]; rfl

theorem pairProd_congr {R : Type*} [CommMonoidWithZero R] {Φ Ψ : X → X → R} (h : ∀ a b, Φ a b = Ψ a b)
    (plan : List ℕ) (K : ℕ) (g : Fin K → X) : pairProd Φ plan K g = pairProd Ψ plan K g := by
  rw [show Φ = Ψ from funext fun a => funext fun b => h a b]

/-- The modulus of a product over the pairs is the product of the moduli. -/
theorem norm_pairProd {R : Type*} [NormedField R] (Φ : X → X → R) :
    ∀ (plan : List ℕ) (K : ℕ) (g : Fin K → X), ‖pairProd Φ plan K g‖ = pairProd (fun a b => ‖Φ a b‖) plan K g
  | [], _, _ => by simp [pairProd]
  | _ :: _, 0, _ => by simp [pairProd]
  | _ :: _, 1, _ => by simp [pairProd]
  | m :: plan, K + 2, g => by
    by_cases hm : m ≤ K
    · rw [pairProd_cons _ m plan hm, pairProd_cons _ m plan hm, norm_mul, norm_pairProd Φ plan K]
    · simp [pairProd, hm]

theorem pairProd_nonneg {Θ : X → X → ℝ} (h0 : ∀ a b, 0 ≤ Θ a b) :
    ∀ (plan : List ℕ) (K : ℕ) (g : Fin K → X), 0 ≤ pairProd Θ plan K g
  | [], _, _ => by simp [pairProd]
  | _ :: _, 0, _ => by simp [pairProd]
  | _ :: _, 1, _ => by simp [pairProd]
  | m :: plan, K + 2, g => by
    by_cases hm : m ≤ K
    · rw [pairProd_cons _ m plan hm]; exact mul_nonneg (h0 _ _) (pairProd_nonneg h0 plan K _)
    · simp [pairProd, hm]

/-- **The factorisation of a sum over the cables.**  For a plan that fits the `K` cables, a sum over the data of
all cables of a product over the pairs, times weights on the cables, is the product over the pairs of the summed
pair: `Σ_g Π_pairs Ψ(g a, g b) · Π_c w_c(g c) = Π_pairs Σ_{x, y} Ψ(x, y) w_a(x) w_b(y)`. -/
theorem sum_pairProd [Fintype X] {R : Type*} [CommRing R] (Ψ : X → X → R) :
    ∀ (plan : List ℕ) (K : ℕ), K = 2 * plan.length → ∀ w : Fin K → X → R,
    ∑ g : Fin K → X, pairProd Ψ plan K g * ∏ c, w c (g c) =
      pairProd (fun (a b : X → R) => ∑ x, ∑ y, Ψ x y * a x * b y) plan K w
  | [], K, hK, w => by
    simp only [List.length_nil, mul_zero] at hK
    subst hK
    simp [pairProd]
  | m :: plan, 0, hK, _ => by simp at hK
  | m :: plan, 1, hK, _ => by simp at hK; omega
  | m :: plan, K + 2, hK, w => by
    have hK' : K = 2 * plan.length := by simp at hK; omega
    by_cases hm : m ≤ K
    · have step : ∀ x y (g' : Fin K → X), pairProd Ψ (m :: plan) (K + 2) (ins2 m hm x y g') *
          ∏ c, w c (ins2 m hm x y g' c) =
          (Ψ x y * w ⟨m, by omega⟩ x * w ⟨m + 1, by omega⟩ y) *
            (pairProd Ψ plan K g' * ∏ c, (w ∘ skip2 m) c (g' c)) := by
        intro x y g'
        rw [pairProd_cons _ m plan hm, prod_split2 m hm, ins2_m m hm, ins2_m1 m hm]
        have e1 : (ins2 m hm x y g' ∘ skip2 m) = g' := funext fun c => ins2_skip2 m hm x y g' c
        have e2 : ∏ c : Fin K, w (skip2 m c) (ins2 m hm x y g' (skip2 m c)) =
            ∏ c : Fin K, (w ∘ skip2 m) c (g' c) :=
          Finset.prod_congr rfl fun c _ => by rw [ins2_skip2]; rfl
        rw [e1, e2]
        ring
      rw [sum_split2 m hm, pairProd_cons _ m plan hm, ← sum_pairProd Ψ plan K hK' (w ∘ skip2 m)]
      simp_rw [step]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.mul_sum]
    · simp [pairProd, hm]

/-- **A product over the pairs bounded by a product over the cables**: if `Θ(a, b) ≤ β(a) β(b)` on every pair
related by `r`, then `Π_pairs Θ ≤ Π_c β(g c)`. -/
theorem pairProd_le_prod {r : X → X → Prop} {Θ : X → X → ℝ} {β : X → ℝ} (h0 : ∀ a b, 0 ≤ Θ a b)
    (hβ : ∀ a, 0 ≤ β a) (hΘ : ∀ a b, r a b → Θ a b ≤ β a * β b) :
    ∀ (plan : List ℕ) (K : ℕ) (g : Fin K → X), PlanRel r plan K g → pairProd Θ plan K g ≤ ∏ c, β (g c)
  | [], K, g, h => by
    simp only [PlanRel] at h; subst h; simp [pairProd]
  | _ :: _, 0, _, h => h.elim
  | _ :: _, 1, _, h => h.elim
  | m :: plan, K + 2, g, ⟨hm, hr, h⟩ => by
    rw [pairProd_cons _ m plan hm, prod_split2 m hm]
    exact mul_le_mul (hΘ _ _ hr) (pairProd_le_prod h0 hβ hΘ plan K _ h) (pairProd_nonneg h0 _ _ _)
      (mul_nonneg (hβ _) (hβ _))

/-- **A product over the pairs bounded pair by pair**: if `Θ ≤ B` on every pair related by `r`, then
`Π_pairs Θ ≤ B^{#pairs}`. -/
theorem pairProd_le_pow {r : X → X → Prop} {Θ : X → X → ℝ} {B : ℝ} (h0 : ∀ a b, 0 ≤ Θ a b)
    (hΘ : ∀ a b, r a b → Θ a b ≤ B) :
    ∀ (plan : List ℕ) (K : ℕ) (g : Fin K → X), PlanRel r plan K g → pairProd Θ plan K g ≤ B ^ plan.length
  | [], K, g, h => by simp [pairProd]
  | _ :: _, 0, _, h => h.elim
  | _ :: _, 1, _, h => h.elim
  | m :: plan, K + 2, g, ⟨hm, hr, h⟩ => by
    rw [pairProd_cons _ m plan hm, List.length_cons, pow_succ']
    have hB : 0 ≤ B := (h0 _ _).trans (hΘ _ _ hr)
    exact mul_le_mul (hΘ _ _ hr) (pairProd_le_pow h0 hΘ plan K _ h) (pairProd_nonneg h0 _ _ _) hB

end PairProd

/-! ### The orientation-weighted norm, and `3^n` per cabled crossing -/

section Norm
variable {n k : ℕ}

/-- **The orientation-weighted norm** of a vector of the `k + 1` cables, in the coordinates of the leading words:
`Σ_J ‖x(lead J)‖ Π_i γ_{o i}(J i)`, with `γ_up(j) = √C(n, j)`, `γ_down(j) = |G_t(n, j)| / √C(n, j)` (`gw`).  On a
vector q-symmetric on every cable it is `Σ_J |c_J| Π_i γ_{o i}(J i)` in the basis `u_{J 0} ⊗ ⋯ ⊗ u_{J k}`. -/
noncomputable def gnormO (t : ℂ) (n k : ℕ) (o : Fin (k + 1) → Bool) (x : V ℂ (NS n k)) : ℝ :=
  ∑ J : Fin (k + 1) → Fin (n + 1), ‖x (glue fun i => lead n (J i))‖ * ∏ i, gw t n (o i) (J i)

theorem gnormO_nonneg (t : ℂ) (o : Fin (k + 1) → Bool) (x : V ℂ (NS n k)) : 0 ≤ gnormO t n k o x :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (norm_nonneg _) (Finset.prod_nonneg fun _ _ => gw_nonneg _ _ _ _)

/-- The norm of a combination is at most the combination of the norms. -/
theorem gnormO_sum_smul_le {ι : Type*} (s : Finset ι) (c : ι → ℂ) (v : ι → V ℂ (NS n k)) (t : ℂ)
    (o : Fin (k + 1) → Bool) :
    gnormO t n k o (∑ i ∈ s, c i • v i) ≤ ∑ i ∈ s, ‖c i‖ * gnormO t n k o (v i) := by
  unfold gnormO
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun J _ => ?_
  have hW : 0 ≤ ∏ i, gw t n (o i) (J i) := Finset.prod_nonneg fun _ _ => gw_nonneg _ _ _ _
  rw [Finset.sum_apply]
  calc ‖∑ i ∈ s, (c i • v i) (glue fun p => lead n (J p))‖ * ∏ i, gw t n (o i) (J i)
      ≤ (∑ i ∈ s, ‖c i‖ * ‖v i (glue fun p => lead n (J p))‖) * ∏ i, gw t n (o i) (J i) := by
        refine mul_le_mul_of_nonneg_right ((norm_sum_le _ _).trans (le_of_eq ?_)) hW
        exact Finset.sum_congr rfl fun i _ => by rw [Pi.smul_apply, smul_eq_mul, norm_mul]
    _ = _ := by rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun i _ => by ring

/-- **The norm of a basis vector**: `Π_i γ_{o i}(J i)`. -/
theorem gnormO_tensM_u (a t : ℂ) (o : Fin (k + 1) → Bool) (J : Fin (k + 1) → ℕ) (hJ : ∀ i, J i ≤ n) :
    gnormO t n k o (tensM fun i => u a n (J i)) = ∏ i, gw t n (o i) (J i) := by
  unfold gnormO
  set J0 : Fin (k + 1) → Fin (n + 1) := fun i => ⟨J i, Nat.lt_succ_of_le (hJ i)⟩
  have hc : ∀ J' : Fin (k + 1) → Fin (n + 1), (tensM fun i => u a n (J i)) (glue fun i => lead n (J' i)) =
      if J' = J0 then 1 else 0 := by
    intro J'
    rw [tensM_glue]
    simp only [fun i => u_lead a n (J i) (J' i) (Nat.lt_succ_iff.1 (J' i).isLt)]
    split_ifs with h
    · subst h; simp [J0]
    · obtain ⟨i, hi⟩ := Function.ne_iff.1 h
      refine Finset.prod_eq_zero (Finset.mem_univ i) (if_neg fun e => hi (Fin.ext ?_))
      simp [J0, e]
  rw [Finset.sum_eq_single J0 (fun J' _ h => by rw [hc, if_neg h, norm_zero, zero_mul]) (by simp), hc,
    if_pos rfl, norm_one, one_mul]

variable {K : Type*} [Field K]

/-- **A basis vector as two blocks**: `tensM w` is `place2` of its cables `j`, `j + 1`, the other cables in the
factor `φ`, which is also the factor of every `v` agreeing with `w` off those two cables. -/
theorem tensM_eq_place2 {j : ℕ} (hj : j + 1 ≤ k) (h : n * j + n + n ≤ NS n k) (v w : Fin (k + 1) → V K n)
    (hvw : ∀ i : Fin (k + 1), (i : ℕ) ≠ j → (i : ℕ) ≠ j + 1 → w i = v i) :
    tensM w = place2 (n * j) h (fun F => ∏ i ∈ (Finset.univ.erase (⟨j, by omega⟩ : Fin (k + 1))).erase
      ⟨j + 1, by omega⟩, v i (cabs F i)) (w ⟨j, by omega⟩) (w ⟨j + 1, by omega⟩) := by
  set ia : Fin (k + 1) := ⟨j, by omega⟩
  set ib : Fin (k + 1) := ⟨j + 1, by omega⟩
  have hab : ia ≠ ib := fun e => by simp [ia, ib, Fin.ext_iff] at e
  funext F
  unfold tensM place2
  rw [prod_split hab]
  have wa : win (n * j) (show n * j + n ≤ NS n k by omega) F = cabs F ia := win_cab ia F
  have wb : win (n * j + n) h F = cabs F ib :=
    (win_congr_p (show n * j + n = n * (ib : ℕ) by simp only [ib]; ring) h (cabM_le n k ib) F).trans (win_cab ib F)
  rw [wa, wb]
  have e : ∏ i ∈ (Finset.univ.erase ia).erase ib, w i (cabs F i) = ∏ i ∈ (Finset.univ.erase ia).erase ib,
      v i (cabs F i) := Finset.prod_congr rfl fun i hi => by
    obtain ⟨hib', hia'⟩ := Finset.mem_erase.1 hi
    have hia'' := Finset.ne_of_mem_erase hia'
    rw [hvw i (fun e => hia'' (Fin.ext e)) (fun e => hib' (Fin.ext e))]
  rw [e]; ring

/-- The factor of the other cables ignores the window of cables `j`, `j + 1`. -/
theorem offWin_prodS {j : ℕ} (hj : j + 1 ≤ k) (v : Fin (k + 1) → V K n) :
    OffWin (n * j) (n + n) (fun F : Fin (NS n k) → Fin 2 => ∏ i ∈ (Finset.univ.erase (⟨j, by omega⟩ : Fin (k + 1))).erase
      ⟨j + 1, by omega⟩, v i (cabs F i)) := fun F G hFG => Finset.prod_congr rfl fun i hi => by
  obtain ⟨hib', hia'⟩ := Finset.mem_erase.1 hi
  have hia'' := Finset.ne_of_mem_erase hia'
  rw [cabs_eq_of_agree_two (fun e => hia'' (Fin.ext e)) (fun e => hib' (Fin.ext e)) hFG]

section Unit
variable {a : ℂ} (ha : ‖a‖ = 1)
include ha

/-- **A cabled crossing of cables `j`, `j + 1` on a basis vector costs `3^n`** in the orientation-weighted norm,
the orientations travelling with the strands (`o ∘ swap`): the coefficients of (E) (`Xab_place2_pos_range`,
`Xab_place2_neg_range`) and the oriented crossing bounds (`cross_bound_pos_E`, `cross_bound_neg_E`), the other
cables riding along in `φ`. -/
theorem gnormO_Xab_basis (pos : Bool) (j : ℕ) (hj : j + 1 ≤ k) (o : Fin (k + 1) → Bool)
    (J : Fin (k + 1) → Fin (n + 1)) :
    gnormO (a ^ 4) n k (fun i => o (Equiv.swap (⟨j, by omega⟩ : Fin (k + 1)) ⟨j + 1, by omega⟩ i))
      (((tensorCat a (A_ne_zero_of_norm ha)).Xab (if pos then a else a⁻¹) (NS n k) (n * j) n n).1 *ᵥ
        tensM fun i => u a n (J i)) ≤ 3 ^ n * ∏ i, gw (a ^ 4) n (o i) (J i) := by
  have ha0 := A_ne_zero_of_norm ha
  set ia : Fin (k + 1) := ⟨j, by omega⟩
  set ib : Fin (k + 1) := ⟨j + 1, by omega⟩
  have hab : ia ≠ ib := fun e => by simp [ia, ib, Fin.ext_iff] at e
  set S := (Finset.univ.erase ia).erase ib
  have hmemS : ∀ i ∈ S, i ≠ ia ∧ i ≠ ib := fun i hi => by
    obtain ⟨hib', hia'⟩ := Finset.mem_erase.1 hi
    exact ⟨Finset.ne_of_mem_erase hia', hib'⟩
  have hN : n * j + n + n ≤ NS n k := by
    have := cabM_le n k ib
    have e : n * (ib : ℕ) = n * j + n := by simp only [ib]; ring
    omega
  set v : Fin (k + 1) → V ℂ n := fun i => u a n (J i)
  set φ : (Fin (NS n k) → Fin 2) → ℂ := fun F => ∏ i ∈ S, v i (cabs F i)
  have hφ : OffWin (n * j) (n + n) φ := offWin_prodS hj v
  have hx := tensM_eq_place2 hj hN v v (fun _ _ _ => rfl)
  set i0 : ℕ := (J ia : ℕ)
  set j0 : ℕ := (J ib : ℕ)
  have hi0 : i0 ≤ n := Nat.lt_succ_iff.1 (J ia).isLt
  have hj0 : j0 ≤ n := Nat.lt_succ_iff.1 (J ib).isLt
  -- the output basis vectors
  set Jm : ℕ → ℕ → Fin (k + 1) → ℕ := fun x y i => if i = ia then x else if i = ib then y else J i
  have hJm : ∀ x y, tensM (fun i => u a n (Jm x y i)) = place2 (n * j) hN φ (u a n x) (u a n y) := by
    intro x y
    rw [tensM_eq_place2 hj hN v (fun i => u a n (Jm x y i)) (fun i h1 h2 => by
      simp only [Jm, if_neg (fun e : i = ia => h1 (by rw [e])), if_neg (fun e : i = ib => h2 (by rw [e]))]; rfl)]
    have c1 : (⟨j, by omega⟩ : Fin (k + 1)) = ia := rfl
    have c2 : (⟨j + 1, by omega⟩ : Fin (k + 1)) = ib := rfl
    simp only [Jm, c1, c2, if_true, if_neg hab.symm]
    rfl
  have hR : ∀ x y, x ≤ n → y ≤ n →
      gnormO (a ^ 4) n k (fun i => o (Equiv.swap ia ib i)) (tensM fun i => u a n (Jm x y i)) =
        gw (a ^ 4) n (o ib) x * gw (a ^ 4) n (o ia) y * ∏ i ∈ S, gw (a ^ 4) n (o i) (J i) := by
    intro x y hx hy
    rw [gnormO_tensM_u a _ _ _ (fun i => by
      simp only [Jm]; split_ifs
      · exact hx
      · exact hy
      · exact Nat.lt_succ_iff.1 (J i).isLt), prod_split hab]
    simp only [Jm, if_pos rfl, if_neg hab.symm, Equiv.swap_apply_left, Equiv.swap_apply_right]
    congr 1
    refine Finset.prod_congr rfl fun i hi => ?_
    obtain ⟨h1, h2⟩ := hmemS i hi
    rw [if_neg h1, if_neg h2, Equiv.swap_apply_of_ne_of_ne h1 h2]
  have hprod : ∏ i, gw (a ^ 4) n (o i) (J i) =
      gw (a ^ 4) n (o ia) i0 * gw (a ^ 4) n (o ib) j0 * ∏ i ∈ S, gw (a ^ 4) n (o i) (J i) := prod_split hab _
  have hS0 : 0 ≤ ∏ i ∈ S, gw (a ^ 4) n (o i) (J i) := Finset.prod_nonneg fun _ _ => gw_nonneg _ _ _ _
  rw [hx, hprod]
  cases pos
  · -- the negative crossing
    rw [if_neg (by simp), Xab_place2_neg_range ha0 (n * j) n hN φ hφ hi0]
    simp_rw [← hJm]
    refine (gnormO_sum_smul_le _ _ _ _ _).trans ?_
    rw [Finset.sum_congr rfl fun m hm => by
      rw [hR _ _ (by have := Finset.mem_range.1 hm; omega) (by have := Finset.mem_range.1 hm; omega)]]
    have hb := cross_bound_neg_E ha (o ia) (o ib) hi0 hj0
    calc ∑ m ∈ Finset.range (min (n - i0) j0 + 1), ‖cN a n n i0 (j0 - m) m‖ *
          (gw (a ^ 4) n (o ib) (j0 - m) * gw (a ^ 4) n (o ia) (i0 + m) * ∏ i ∈ S, gw (a ^ 4) n (o i) (J i))
        = (∑ m ∈ Finset.range (min (n - i0) j0 + 1), ‖cN a n n i0 (j0 - m) m‖ *
          (gw (a ^ 4) n (o ia) (i0 + m) * gw (a ^ 4) n (o ib) (j0 - m))) * ∏ i ∈ S, gw (a ^ 4) n (o i) (J i) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (3 ^ n * (gw (a ^ 4) n (o ia) i0 * gw (a ^ 4) n (o ib) j0)) * ∏ i ∈ S, gw (a ^ 4) n (o i) (J i) :=
          mul_le_mul_of_nonneg_right hb hS0
      _ = _ := by ring
  · -- the positive crossing
    rw [if_pos rfl, Xab_place2_pos_range ha0 (n * j) n hN φ hφ hj0]
    simp_rw [← hJm]
    refine (gnormO_sum_smul_le _ _ _ _ _).trans ?_
    rw [Finset.sum_congr rfl fun m hm => by
      rw [hR _ _ (by have := Finset.mem_range.1 hm; omega) (by have := Finset.mem_range.1 hm; omega)]]
    have hb := cross_bound_pos_E ha (o ia) (o ib) hi0 hj0
    calc ∑ m ∈ Finset.range (min i0 (n - j0) + 1), ‖cP a n n (i0 - m) j0 m‖ *
          (gw (a ^ 4) n (o ib) (j0 + m) * gw (a ^ 4) n (o ia) (i0 - m) * ∏ i ∈ S, gw (a ^ 4) n (o i) (J i))
        = (∑ m ∈ Finset.range (min i0 (n - j0) + 1), ‖cP a n n (i0 - m) j0 m‖ *
          (gw (a ^ 4) n (o ia) (i0 - m) * gw (a ^ 4) n (o ib) (j0 + m))) * ∏ i ∈ S, gw (a ^ 4) n (o i) (J i) := by
          rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun m _ => by ring
      _ ≤ (3 ^ n * (gw (a ^ 4) n (o ia) i0 * gw (a ^ 4) n (o ib) j0)) * ∏ i ∈ S, gw (a ^ 4) n (o i) (J i) :=
          mul_le_mul_of_nonneg_right hb hS0
      _ = _ := by ring

/-- **A cabled letter on a basis vector costs `3^n`**, the orientations permuted with the cables. -/
theorem gnormO_crossM_basis (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) (o : Fin (k + 1) → Bool)
    (J : Fin (k + 1) → Fin (n + 1)) :
    gnormO (a ^ 4) n k (fun i => o (letterPermM k l i))
      (((tensorCat a (A_ne_zero_of_norm ha)).crossM a n k l).1 *ᵥ tensM fun i => u a n (J i)) ≤
        3 ^ n * ∏ i, gw (a ^ 4) n (o i) (J i) := by
  obtain ⟨j, hj⟩ : ∃ j, l.natAbs = j + 1 := ⟨l.natAbs - 1, by omega⟩
  have hp : letterPermM k l = Equiv.swap (⟨j, by omega⟩ : Fin (k + 1)) ⟨j + 1, by omega⟩ := by
    unfold letterPermM
    rw [dif_pos hl]
    congr 1 <;> ext <;> simp <;> omega
  have hB : (if 0 < l then a else a⁻¹) = if decide (0 < l) then a else a⁻¹ := by
    by_cases h : 0 < l <;> simp [h]
  have e := gnormO_Xab_basis ha (decide (0 < l)) j (by omega) o J
  unfold TLCat.crossM
  rw [hp, hB, hj, Nat.add_sub_cancel]
  exact e

omit ha in
/-- `letterPermM` is an involution. -/
theorem letterPermM_inv' (l : ℤ) : (letterPermM k l)⁻¹ = letterPermM k l := by
  unfold letterPermM
  split_ifs
  · exact Equiv.swap_inv _ _
  · exact inv_one

/-- **A cabled letter costs at most `3^n` in the orientation-weighted norm**, on every vector q-symmetric on every
cable, the orientations permuted with the cables. -/
theorem gnormO_crossM_le (l : ℤ) (hl : 1 ≤ l.natAbs ∧ l.natAbs ≤ k) (o : Fin (k + 1) → Bool)
    {x : V ℂ (NS n k)} (hx : SymM a x) :
    gnormO (a ^ 4) n k (fun i => o (letterPermM k l i))
      (((tensorCat a (A_ne_zero_of_norm ha)).crossM a n k l).1 *ᵥ x) ≤ 3 ^ n * gnormO (a ^ 4) n k o x := by
  conv_lhs => rw [symM_eq_sum a (A_ne_zero_of_norm ha) hx]
  simp only [mulVec_sum, mulVec_smul]
  refine (gnormO_sum_smul_le _ _ _ _ _).trans ?_
  rw [show gnormO (a ^ 4) n k o x = ∑ J : Fin (k + 1) → Fin (n + 1),
    ‖x (glue fun i => lead n (J i))‖ * ∏ i, gw (a ^ 4) n (o i) (J i) from rfl, Finset.mul_sum]
  refine Finset.sum_le_sum fun J _ => ?_
  calc _ ≤ ‖x (glue fun i => lead n (J i))‖ * (3 ^ n * ∏ i, gw (a ^ 4) n (o i) (J i)) :=
        mul_le_mul_of_nonneg_left (gnormO_crossM_basis ha l hl o J) (norm_nonneg _)
    _ = _ := by ring

/-- **The cabled braid of a valid word costs at most `3^{n |w|}` in the orientation-weighted norm**, the
orientations carried by the word's permutation of the cables: `Γ_{o ∘ π⁻¹}(cable x) ≤ 3^{n |w|} Γ_o(x)`. -/
theorem gnormO_cableM_le : ∀ (w : List ℤ), Valid k w → ∀ (o : Fin (k + 1) → Bool) {x : V ℂ (NS n k)}, SymM a x →
    gnormO (a ^ 4) n k (fun i => o ((wordPermM k w)⁻¹ i))
      (((tensorCat a (A_ne_zero_of_norm ha)).cableM a n k w).1 *ᵥ x) ≤ 3 ^ (n * w.length) * gnormO (a ^ 4) n k o x
  | [], _, o, x, _ => by
    show gnormO (a ^ 4) n k (fun i => o ((1 : Equiv.Perm (Fin (k + 1)))⁻¹ i)) ((1 : M ℂ (NS n k) (NS n k)) *ᵥ x) ≤ _
    rw [one_mulVec, inv_one, List.length_nil, mul_zero, pow_zero, one_mul]; rfl
  | l :: w, hv, o, x, hx => by
    show gnormO (a ^ 4) n k (fun i => o ((wordPermM k w * letterPermM k l)⁻¹ i))
      (((tensorCat a (A_ne_zero_of_norm ha)).cableM a n k w * (tensorCat a (A_ne_zero_of_norm ha)).crossM a n k l).1
        *ᵥ x) ≤ _
    rw [tensorCat_mul_val, ← mulVec_mulVec]
    have e : (fun i => o ((wordPermM k w * letterPermM k l)⁻¹ i)) =
        fun i => (fun i' => o (letterPermM k l i')) ((wordPermM k w)⁻¹ i) := by
      funext i
      rw [_root_.mul_inv_rev, Equiv.Perm.mul_apply, letterPermM_inv']
    rw [e]
    refine (gnormO_cableM_le w hv.tail (fun i' => o (letterPermM k l i'))
      (x := ((tensorCat a (A_ne_zero_of_norm ha)).crossM a n k l).1 *ᵥ x)
      (symM_crossM a (A_ne_zero_of_norm ha) n k l hv.head hx)).trans ?_
    rw [List.length_cons, mul_add, mul_one, pow_add, mul_assoc]
    exact mul_le_mul_of_nonneg_left (gnormO_crossM_le ha l hv.head o hx) (by positivity)

omit ha in
/-- **The cut basis vector** (`u_0` on cable `0`): its norm is `Π_p γ_{o (p + 1)}(J p)`, the cut cable weighing
`γ(0) = 1`. -/
theorem gnormO_tensM_cons (t : ℂ) (o : Fin (k + 1) → Bool) (J : Fin k → Fin (n + 1)) :
    gnormO t n k o (tensM (Fin.cons (u a n 0) fun p => u a n (J p))) = ∏ p, gw t n (o p.succ) (J p) := by
  have e : (Fin.cons (u a n 0) fun p => u a n (J p) : Fin (k + 1) → V ℂ n) =
      fun i => u a n ((Fin.cons (0 : ℕ) fun p => (J p : ℕ) : Fin (k + 1) → ℕ) i) := by
    funext i; refine Fin.cases rfl (fun p => rfl) i
  rw [e, gnormO_tensM_u a t o _ (fun i => Fin.cases (Nat.zero_le _) (fun p => Nat.lt_succ_iff.1 (J p).isLt) i),
    Fin.prod_univ_succ]
  simp [gw_zero]

end Unit

end Norm

/-! ### The cups and caps of an insertion plan in the tensor model -/

section Layout
variable {K : Type*} [Field K] (A : K) (hA : A ≠ 0)

theorem tgtN_eq' (n L : ℕ) : tgtN n L = n * L := by rw [tgtN_eq, mul_comm]

/-- Cable `c` of `L` cables of `n` strands lies inside the `tgtN n L` strands. -/
theorem cabT_le (n : ℕ) {L : ℕ} (c : Fin L) : n * (c : ℕ) + n ≤ tgtN n L := by
  rw [tgtN_eq']
  calc n * (c : ℕ) + n = n * ((c : ℕ) + 1) := by ring
    _ ≤ n * L := Nat.mul_le_mul_left n c.isLt

/-- The bits on cable `c` of `L` cables (`tgtN n L` strands). -/
def cabT {n L : ℕ} (F : Fin (tgtN n L) → Fin 2) (c : Fin L) : Fin n → Fin 2 := win (n * c) (cabT_le n c) F

/-- The bits of `L + 2` cables with cables `m`, `m + 1` removed. -/
def dropT (n m : ℕ) {L : ℕ} (F : Fin (tgtN n (L + 2)) → Fin 2) : Fin (tgtN n L) → Fin 2 :=
  fun p => F ⟨if (p : ℕ) < n * m then p else p + 2 * n, by
    have h1 := p.isLt
    have h2 := tgtN_eq' n L
    have h3 := tgtN_eq' n (L + 2)
    have : n * (L + 2) = n * L + 2 * n := by ring
    split_ifs <;> omega⟩

theorem cabT_dropT (n m : ℕ) {L : ℕ} (F : Fin (tgtN n (L + 2)) → Fin 2) (c : Fin L) :
    cabT (dropT n m F) c = cabT F (skip2 m c) := by
  funext t
  simp only [cabT, win, winIdx, dropT, skip2_val]
  congr 1
  ext
  simp only
  have ht := t.isLt
  by_cases hc : (c : ℕ) < m
  · have : n * ((c : ℕ) + 1) ≤ n * m := Nat.mul_le_mul_left n hc
    have e : n * ((c : ℕ) + 1) = n * c + n := by ring
    rw [if_pos (by omega), if_pos hc]
  · have : n * m ≤ n * c := Nat.mul_le_mul_left n (by omega)
    have e : n * ((c : ℕ) + 2) = n * c + 2 * n := by ring
    rw [if_neg (by omega), if_neg hc, e]; omega

/-- The column of a map from `0` strands. -/
def colV {N : ℕ} (X : (tensorCat A hA).Hom 0 N) : V K N := fun F => X.1 F Fin.elim0

theorem colV_comp {N N' : ℕ} (Y : (tensorCat A hA).Hom N N') (X : (tensorCat A hA).Hom 0 N) :
    colV A hA ((tensorCat A hA).comp Y X) = Y.1 *ᵥ colV A hA X := by
  funext F
  show (Y.1 * X.1) F Fin.elim0 = _
  rw [Matrix.mul_apply]; rfl

theorem colV_id0 (F : Fin 0 → Fin 2) : colV A hA ((tensorCat A hA).id 0) F = 1 := by
  show (1 : M K 0 0) F Fin.elim0 = 1
  rw [Subsingleton.elim F Fin.elim0]; exact Matrix.one_apply_eq _

theorem row_id0 (G : Fin 0 → Fin 2) : ((tensorCat A hA).id 0).1 Fin.elim0 G = 1 := by
  show (1 : M K 0 0) Fin.elim0 G = 1
  rw [Subsingleton.elim G Fin.elim0]; exact Matrix.one_apply_eq _

/-- The cast `eqH` reads the bits through `Fin.cast`. -/
theorem eqH_mulVec {a b : ℕ} (h : a = b) (v : V K a) (F : Fin b → Fin 2) :
    (((tensorCat A hA).eqH h).1 *ᵥ v) F = v (fun p => F (Fin.cast h p)) := by
  subst h
  show ((1 : M K a a) *ᵥ v) F = _
  rw [one_mulVec]; rfl

/-- Glue bits `G` on the first `a` strands to the last `j` bits of `F`. -/
def joinL {a b j : ℕ} (G : Fin a → Fin 2) (F : Fin (b + j) → Fin 2) (p : Fin (a + j)) : Fin 2 :=
  if h : (p : ℕ) < a then G ⟨p, h⟩ else F ⟨p - a + b, by omega⟩

/-- **`x ⊗ id_j` on a vector**: the first `b` bits go through `x`, the last `j` ride along. -/
theorem wrn_mulVec {a b : ℕ} (Y : (tensorCat A hA).Hom a b) : ∀ (j : ℕ) (v : V K (a + j)) (F : Fin (b + j) → Fin 2),
    (((tensorCat A hA).wrn j Y).1 *ᵥ v) F = (Y.1 *ᵥ fun G => v (joinL G F)) (fun p => F ⟨p, by omega⟩)
  | 0, v, F => by
    have e1 : ∀ G : Fin a → Fin 2, joinL G F = G := fun G => by
      funext p; simp [joinL]
    simp only [e1]; rfl
  | j + 1, v, F => by
    show (wrM ((tensorCat A hA).wrn j Y).1 *ᵥ v) F = _
    have hF : F = Fin.snoc (Fin.init F) (F (Fin.last _)) := (Fin.snoc_init_self F).symm
    conv_lhs => rw [hF, wrM_mulVec_snoc, wrn_mulVec Y j]
    congr 1
    · funext G
      simp only [lastSlice]
      congr 1
      funext p
      refine Fin.lastCases ?_ (fun p' => ?_) p
      · simp only [Fin.snoc_last, joinL, Fin.val_last]
        rw [dif_neg (by omega)]; congr 1; ext; simp; omega
      · simp only [Fin.snoc_castSucc, joinL, Fin.val_castSucc]
        split_ifs
        · rfl
        · rfl

/-- The positional cup on a vector: `U` on the two new strands times the vector on the others. -/
theorem cupP_mulVec (N i : ℕ) (hi : i ≤ N) (w : V K N) (H : Fin (N + 2) → Fin 2) :
    (cupP A N i *ᵥ w) H = U A (H ⟨i, by omega⟩) (H ⟨i + 1, by omega⟩) * w (fun j => H (Match.skip N i j)) := by
  simp only [mulVec, dotProduct, Tensor.cupP_apply A N i hi, ite_mul, zero_mul]
  rw [Finset.sum_ite_eq]; simp

/-- **`m` nested cups at the right end**: `U` on the pairs `(C + m - 1 - i, C + m + i)`. -/
theorem cupsG_mulVec (C : ℕ) : ∀ (m : ℕ) (v : V K C) (H : Fin (C + 2 * m) → Fin 2),
    (((tensorCat A hA).cupsG C C m).1 *ᵥ v) H =
      (∏ i : Fin m, U A (H ⟨C + m - 1 - i, by omega⟩) (H ⟨C + m + i, by omega⟩)) * v (fun p => H ⟨p, by omega⟩)
  | 0, v, H => by
    show ((1 : M K C C) *ᵥ v) H = _
    rw [one_mulVec]; simp
  | m + 1, v, H => by
    show ((cupP A (C + 2 * m) (C + m) * ((tensorCat A hA).cupsG C C m).1) *ᵥ v) H = _
    rw [← mulVec_mulVec, cupP_mulVec A _ _ (by omega), cupsG_mulVec C m, Fin.prod_univ_succ]
    have hs : ∀ (q : ℕ) (hq : q < C + 2 * m), (Match.skip (C + 2 * m) (C + m) ⟨q, hq⟩ : ℕ) =
        if q < C + m then q else q + 2 := fun q hq => by
      simp only [Match.skip]; split_ifs <;> simp
    have e1 : ∀ i : Fin m, H (Match.skip (C + 2 * m) (C + m) ⟨C + m - 1 - i, by omega⟩) =
        H ⟨C + (m + 1) - 1 - ((Fin.succ i : Fin (m + 1)) : ℕ), by omega⟩ := fun i => by
      congr 1; ext; rw [hs]; simp only [Fin.val_succ]; split_ifs <;> omega
    have e2 : ∀ i : Fin m, H (Match.skip (C + 2 * m) (C + m) ⟨C + m + i, by omega⟩) =
        H ⟨C + (m + 1) + ((Fin.succ i : Fin (m + 1)) : ℕ), by omega⟩ := fun i => by
      congr 1; ext; rw [hs]; simp only [Fin.val_succ]; split_ifs <;> omega
    have e3 : (fun p : Fin C => H (Match.skip (C + 2 * m) (C + m) ⟨(p : ℕ), by have := p.isLt; omega⟩)) =
        fun p : Fin C => H ⟨(p : ℕ), by have := p.isLt; omega⟩ := by
      funext p; congr 1; ext; rw [hs]; simp only; rw [if_pos (by have := p.isLt; omega)]
    simp only [e1, e2, e3]
    have e4 : H ⟨C + m, by omega⟩ = H ⟨C + (m + 1) - 1 - ((0 : Fin (m + 1)) : ℕ), by omega⟩ := by
      congr 1
    have e5 : H ⟨C + m + 1, by omega⟩ = H ⟨C + (m + 1) + ((0 : Fin (m + 1)) : ℕ), by omega⟩ := by
      congr 1
    rw [e4, e5]; ring

/-- The bare cabled cup at the right end: `v` on the first `P` strands times the nested cup of the two new
cables. -/
theorem cupE_mulVec (n P : ℕ) (v : V K P) (F : Fin (P + n + n) → Fin 2) :
    (((tensorCat A hA).cupE n P).1 *ᵥ v) F =
      v (fun p => F ⟨p, by omega⟩) * nestCup A n (win P (by omega) F) (win (P + n) le_rfl F) := by
  show ((((tensorCat A hA).eqH (by omega : P + 2 * n = P + n + n)).1 * ((tensorCat A hA).cupsG P P n).1) *ᵥ v) F = _
  rw [← mulVec_mulVec, eqH_mulVec, cupsG_mulVec, mul_comm]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  simp only [win, winIdx, Fin.val_rev]
  congr 2; ext; simp; omega

/-- **`Y` inserts the pair function `Φ` after cable `m`** of `L` cables: it puts `Φ` on the two new cables `m`,
`m + 1` and the vector on the others. -/
def InsAt {n : ℕ} (Φ : (Fin n → Fin 2) → (Fin n → Fin 2) → K) (m L : ℕ) (hm : m ≤ L)
    (Y : M K (tgtN n L) (tgtN n (L + 2))) : Prop :=
  ∀ v F, (Y *ᵥ v) F = Φ (cabT F ⟨m, by omega⟩) (cabT F ⟨m + 1, by omega⟩) * v (dropT n m F)

/-- An insertion survives a cable added on the right. -/
theorem InsAt.wrn {n : ℕ} {Φ : (Fin n → Fin 2) → (Fin n → Fin 2) → K} {m L : ℕ} {hm : m ≤ L}
    {Y : (tensorCat A hA).Hom (tgtN n L) (tgtN n (L + 2))} (h : InsAt Φ m L hm Y.1) :
    InsAt Φ m (L + 1) (by omega) ((tensorCat A hA).wrn n Y).1 := by
  intro v F
  show (((tensorCat A hA).wrn n Y).1 *ᵥ (v : V K (tgtN n L + n))) (F : Fin (tgtN n (L + 2) + n) → Fin 2) = _
  rw [wrn_mulVec A hA Y n v F, h]
  have hb := tgtN_eq' n (L + 2)
  have ha := tgtN_eq' n L
  have hmL : n * m ≤ n * L := Nat.mul_le_mul_left n hm
  have e2 : n * (L + 2) = n * L + 2 * n := by ring
  congr 1
  congr 1
  funext p
  simp only [joinL, dropT]
  split_ifs with h1 h2 h3
  · rfl
  · rfl
  · exfalso; omega
  · congr 1; ext; simp only; omega

/-- A map inserting `Φ` on the two new cables at the right end of `tgtN n m` strands inserts it after cable
`m`. -/
theorem insAt_of_end {n m : ℕ} (Φ : (Fin n → Fin 2) → (Fin n → Fin 2) → K)
    (Y : (tensorCat A hA).Hom (tgtN n m) (tgtN n m + n + n))
    (hY : ∀ v F, (Y.1 *ᵥ v) F = v (fun p => F ⟨p, by omega⟩) * Φ (win (tgtN n m) (by omega) F)
      (win (tgtN n m + n) le_rfl F)) :
    InsAt Φ m m le_rfl Y.1 := by
  intro v F
  have hP := tgtN_eq' n m
  show (Y.1 *ᵥ (v : V K (tgtN n m))) (F : Fin (tgtN n m + n + n) → Fin 2) = _
  rw [hY, mul_comm]
  congr 1
  · congr 1 <;> funext t <;> simp only [cabT, win, winIdx] <;> congr 1 <;> ext <;> simp <;> ring_nf <;> omega
  · congr 1; funext p; simp only [dropT]; congr 1; ext; simp only; rw [if_pos (by omega)]

theorem insAt_cupE (n m : ℕ) :
    InsAt (nestCup A n) m m le_rfl ((tensorCat A hA).cupE n (tgtN n m)).1 :=
  insAt_of_end A hA _ _ fun v F => cupE_mulVec A hA n _ v F

/-- **The projected cabled cup at the right end**: the two projectors send the nested cup to `projCup`
(`fsh_mulVec_fsh_mulVec_cup`). -/
theorem cupRP_mulVec (n P : ℕ) (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0) (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0)
    (v : V K P) (F : Fin (P + n + n) → Fin 2) :
    (((tensorCat A hA).cupRP n P).1 *ᵥ v) F =
      v (fun p => F ⟨p, by omega⟩) * projCup A n (win P (by omega) F) (win (P + n) le_rfl F) := by
  show ((((tensorCat A hA).fsh (P + n + n) P n).1 * ((tensorCat A hA).fsh (P + n + n) (P + n) n).1 *
    ((tensorCat A hA).cupE n P).1) *ᵥ v) F = _
  rw [← mulVec_mulVec, ← mulVec_mulVec]
  have e : (((tensorCat A hA).cupE n P).1 *ᵥ v) = fun G => v (fun p => G ⟨p, by omega⟩) *
      nestCup A n (win P (by omega) G) (win (P + n) le_rfl G) := funext fun G => cupE_mulVec A hA n P v G
  rw [e]
  have hφ : ∀ q, P ≤ q → OffWin q n (fun G : Fin (P + n + n) → Fin 2 => v (fun p => G ⟨p, by omega⟩)) :=
    fun q hq G G' hGG' => by
      exact congrArg v (funext fun p => hGG' _ (by have := p.isLt; show ¬ (q ≤ (p : ℕ) ∧ (p : ℕ) < q + n); omega))
  exact fsh_mulVec_fsh_mulVec_cup A hA (by omega) le_rfl le_rfl hΔ hΔ hG (hφ P le_rfl) (hφ (P + n) (by omega)) F

theorem insAt_cupRP (n m : ℕ) (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0) (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0) :
    InsAt (projCup A n) m m le_rfl ((tensorCat A hA).cupRP n (tgtN n m)).1 :=
  insAt_of_end A hA _ _ fun v F => cupRP_mulVec A hA n _ hΔ hG v F

/-- **The bare cabled cup inserted after cable `m`** puts the nested cup on cables `m`, `m + 1`. -/
theorem insAt_insCK (n m L : ℕ) (hm : m ≤ L) : InsAt (nestCup A n) m L hm ((tensorCat A hA).insCK n m L).1 := by
  obtain ⟨j, rfl⟩ : ∃ j, L = m + j := ⟨L - m, by omega⟩
  rw [(tensorCat A hA).insCK_eq n m j]
  have key : ∀ j, InsAt (nestCup A n) m (m + j) (Nat.le_add_right m j) ((tensorCat A hA).insC n m j).1 := by
    intro j
    induction j with
    | zero => exact insAt_cupE A hA n m
    | succ j ih => exact InsAt.wrn A hA ih
  exact key j

/-- **The cups of an insertion plan** are the product over its pairs of the nested cups. -/
theorem cupsOfK_col (n : ℕ) : ∀ plan : List ℕ, Engine.Plat.PlanOK plan → ∀ F,
    colV A hA ((tensorCat A hA).cupsOfK n plan (2 * plan.length)) F =
      pairProd (nestCup A n) plan (2 * plan.length) (cabT F)
  | [], _, F => by
    exact colV_id0 A hA F
  | m :: plan, hp, F => by
    have hm : m ≤ 2 * plan.length := hp.1
    show colV A hA ((tensorCat A hA).comp ((tensorCat A hA).insCK n m (2 * plan.length))
      ((tensorCat A hA).cupsOfK n plan (2 * plan.length))) F = pairProd (nestCup A n) (m :: plan) (2 * plan.length + 2) (cabT F)
    rw [colV_comp, insAt_insCK A hA n m _ hm, cupsOfK_col n plan hp.2, pairProd_cons _ m plan hm]
    congr 1
    congr 1
    funext c
    exact cabT_dropT n m F c

/-- **The projected cabled cup inserted after cable `m`** puts `projCup` on cables `m`, `m + 1`. -/
theorem insAt_insPK (n m L : ℕ) (hm : m ≤ L) (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0)
    (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0) : InsAt (projCup A n) m L hm ((tensorCat A hA).insPK n m L).1 := by
  obtain ⟨j, rfl⟩ : ∃ j, L = m + j := ⟨L - m, by omega⟩
  rw [(tensorCat A hA).insPK_eq n m j]
  have key : ∀ j, InsAt (projCup A n) m (m + j) (Nat.le_add_right m j) ((tensorCat A hA).insP n m j).1 := by
    intro j
    induction j with
    | zero => exact insAt_cupRP A hA n m hΔ hG
    | succ j ih => exact InsAt.wrn A hA ih
  exact key j

/-- **The projected cups of an insertion plan** (the cable projectors after the bare cups) are the product over
its pairs of the projected nested cups `projCup`, at every `A ≠ 0` with `Δ_j ≠ 0` for `j < n` and
`G(n, j) ≠ 0` for `j ≤ n`. -/
theorem PoutC_cupsOfK_col (n : ℕ) (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0) (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0) :
    ∀ plan : List ℕ, Engine.Plat.PlanOK plan → ∀ F,
    colV A hA ((tensorCat A hA).comp ((tensorCat A hA).PoutC n (2 * plan.length))
      ((tensorCat A hA).cupsOfK n plan (2 * plan.length))) F = pairProd (projCup A n) plan (2 * plan.length) (cabT F)
  | [], _, F => by
    show colV A hA ((tensorCat A hA).comp ((tensorCat A hA).id 0) ((tensorCat A hA).id 0)) F = 1
    rw [(tensorCat A hA).comp_id]
    exact colV_id0 A hA F
  | m :: plan, hp, F => by
    have hm : m ≤ 2 * plan.length := hp.1
    show colV A hA ((tensorCat A hA).comp ((tensorCat A hA).PoutC n (2 * plan.length + 2))
      ((tensorCat A hA).comp ((tensorCat A hA).insCK n m (2 * plan.length))
        ((tensorCat A hA).cupsOfK n plan (2 * plan.length)))) F =
      pairProd (projCup A n) (m :: plan) (2 * plan.length + 2) (cabT F)
    rw [← (tensorCat A hA).comp_assoc, (tensorCat A hA).PoutC_insCK n m _ hm, (tensorCat A hA).comp_assoc,
      colV_comp, insAt_insPK A hA n m _ hm hΔ hG, PoutC_cupsOfK_col n hΔ hG plan hp.2, pairProd_cons _ m plan hm]
    congr 1
    congr 1
    funext c
    exact cabT_dropT n m F c

/-! #### The caps are the transposes of the cups -/

theorem wrM_transpose {a b : ℕ} (x : M K a b) : wrM xᵀ = (wrM x)ᵀ := by
  ext f g
  show wrM xᵀ f g = wrM x g f
  simp only [wrM, transpose_apply]
  by_cases h : f (Fin.last _) = g (Fin.last _)
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg fun e => h e.symm]

theorem wrM_neg {a b : ℕ} (x : M K a b) : wrM (-x) = -wrM x := by
  rw [show -x = (-1 : K) • x by simp, wrM_smul]; simp

theorem capEnd_eq_neg_transpose (N : ℕ) : capEnd A N = -(cupEnd A N)ᵀ := by
  ext f g
  show capEnd A N f g = -(cupEnd A N g f)
  simp only [capEnd, cupEnd, C_eq_neg_U]
  by_cases h : f = Fin.init (Fin.init g)
  · rw [if_pos h, if_pos h.symm]
  · rw [if_neg h, if_neg (fun e => h e.symm), neg_zero]

/-- In the tensor model the positional cap is minus the transpose of the positional cup. -/
theorem capP_eq_neg_transpose : ∀ N i, capP A N i = -(cupP A N i)ᵀ
  | 0, i => capEnd_eq_neg_transpose A 0
  | N + 1, i => by
    by_cases h : i ≤ N
    · rw [capP_succ_of_le A N i h, cupP_succ_of_le A N i h, capP_eq_neg_transpose N i, wrM_neg, wrM_transpose]
    · have h1 : capP A (N + 1) i = capEnd A (N + 1) := by simp [capP, h]
      have h2 : cupP A (N + 1) i = cupEnd A (N + 1) := by simp [cupP, h]
      rw [h1, h2, capEnd_eq_neg_transpose]

theorem capsG_eq_transpose (C q : ℕ) : ∀ m,
    ((tensorCat A hA).capsG C q m).1 = (-1 : K) ^ m • (((tensorCat A hA).cupsG C q m).1)ᵀ
  | 0 => by show (1 : M K C C) = (-1 : K) ^ 0 • (1 : M K C C)ᵀ; simp
  | m + 1 => by
    show ((tensorCat A hA).capsG C q m).1 * capP A (C + 2 * m) (q + m) =
      (-1 : K) ^ (m + 1) • (cupP A (C + 2 * m) (q + m) * ((tensorCat A hA).cupsG C q m).1)ᵀ
    rw [capsG_eq_transpose C q m, capP_eq_neg_transpose, Matrix.transpose_mul, Matrix.mul_neg, Matrix.smul_mul,
      pow_succ, mul_neg_one, neg_smul]

theorem eqH_transpose {a b : ℕ} (h : a = b) : (((tensorCat A hA).eqH h).1)ᵀ = ((tensorCat A hA).eqH h.symm).1 := by
  subst h
  show (1 : M K a a)ᵀ = 1
  exact transpose_one

theorem wrn_transpose {a b : ℕ} (X : (tensorCat A hA).Hom a b) (Y : (tensorCat A hA).Hom b a) (c : K)
    (h : Y.1 = c • X.1ᵀ) : ∀ j, ((tensorCat A hA).wrn j Y).1 = c • (((tensorCat A hA).wrn j X).1)ᵀ
  | 0 => h
  | j + 1 => by
    show wrM ((tensorCat A hA).wrn j Y).1 = c • (wrM ((tensorCat A hA).wrn j X).1)ᵀ
    rw [wrn_transpose X Y c h j, wrM_smul, wrM_transpose]

theorem insCap_eq_transpose (n m : ℕ) : ∀ j,
    ((tensorCat A hA).insCap n m j).1 = (-1 : K) ^ n • (((tensorCat A hA).insC n m j).1)ᵀ
  | 0 => by
    have h1 : tgtN n m + n + n = tgtN n m + 2 * n := by omega
    have h2 : tgtN n m + 2 * n = tgtN n m + n + n := by omega
    show ((tensorCat A hA).capsG (tgtN n m) (tgtN n m) n).1 * ((tensorCat A hA).eqH h1).1 =
      (-1 : K) ^ n • (((tensorCat A hA).eqH h2).1 * ((tensorCat A hA).cupsG (tgtN n m) (tgtN n m) n).1)ᵀ
    rw [capsG_eq_transpose]
    set Cg : M K (tgtN n m) (tgtN n m + 2 * n) := ((tensorCat A hA).cupsG (tgtN n m) (tgtN n m) n).1
    set E2 : M K (tgtN n m + 2 * n) (tgtN n m + n + n) := ((tensorCat A hA).eqH h2).1
    have hE : E2ᵀ = ((tensorCat A hA).eqH h1).1 := eqH_transpose A hA h2
    rw [Matrix.transpose_mul, hE, Matrix.smul_mul]
  | j + 1 => wrn_transpose A hA _ _ _ (insCap_eq_transpose n m j) n

theorem insCapK_eq_transpose (n m L : ℕ) (hm : m ≤ L) :
    ((tensorCat A hA).insCapK n m L).1 = (-1 : K) ^ n • (((tensorCat A hA).insCK n m L).1)ᵀ := by
  obtain ⟨j, rfl⟩ : ∃ j, L = m + j := ⟨L - m, by omega⟩
  rw [(tensorCat A hA).insCapK_eq n m j, (tensorCat A hA).insCK_eq n m j]
  exact insCap_eq_transpose A hA n m j

/-- **The caps of an insertion plan** are the product over its pairs of the nested caps `capK`. -/
theorem capsOfK_row (n : ℕ) : ∀ plan : List ℕ, Engine.Plat.PlanOK plan → ∀ G,
    ((tensorCat A hA).capsOfK n plan (2 * plan.length)).1 Fin.elim0 G =
      pairProd (capK A n) plan (2 * plan.length) (cabT G)
  | [], _, G => by
    exact row_id0 A hA G
  | m :: plan, hp, G => by
    have hm : m ≤ 2 * plan.length := hp.1
    show (((tensorCat A hA).capsOfK n plan (2 * plan.length)).1 *
      ((tensorCat A hA).insCapK n m (2 * plan.length)).1) Fin.elim0 G =
      pairProd (capK A n) (m :: plan) (2 * plan.length + 2) (cabT G)
    set r : V K (tgtN n (2 * plan.length)) := fun G' => ((tensorCat A hA).capsOfK n plan (2 * plan.length)).1
      Fin.elim0 G'
    have e : (((tensorCat A hA).capsOfK n plan (2 * plan.length)).1 *
        ((tensorCat A hA).insCapK n m (2 * plan.length)).1) Fin.elim0 G =
        (-1 : K) ^ n * ((((tensorCat A hA).insCK n m (2 * plan.length)).1 *ᵥ r) G) := by
      rw [Matrix.mul_apply, insCapK_eq_transpose A hA n m _ hm]
      show _ = (-1 : K) ^ n * ∑ G', ((tensorCat A hA).insCK n m (2 * plan.length)).1 G G' * r G'
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun G' _ => ?_
      rw [Matrix.smul_apply, Matrix.transpose_apply, smul_eq_mul]
      ring
    rw [e, insAt_insCK A hA n m _ hm, show r (dropT n m G) = _ from capsOfK_row n plan hp.2 (dropT n m G),
      pairProd_cons _ m plan hm, nestCup_eq_capK]
    have e2 : pairProd (capK A n) plan (2 * plan.length) (cabT (dropT n m G)) =
        pairProd (capK A n) plan (2 * plan.length) (cabT G ∘ skip2 m) :=
      congrArg _ (funext fun c => cabT_dropT n m G c)
    rw [e2, ← mul_assoc, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    simp

end Layout

/-! ### The cups and caps of a plat in the cable coordinates -/

section Cables
variable {K : Type*} [Field K] (A : K) (hA : A ≠ 0)

/-- The projected cup at the leading words of two cables: `c_x` when `x + y = n`, else `0` (`projCup_lead`). -/
noncomputable def cupPair (n : ℕ) (x y : Fin (n + 1)) : K := if (x : ℕ) + (y : ℕ) = n then cupCoeff A n x else 0

theorem conjH_comp_eqH {a b c : ℕ} (h : a = b) (P : (tensorCat A hA).End a) (Y : (tensorCat A hA).Hom c a) :
    (tensorCat A hA).comp ((tensorCat A hA).conjH h P) ((tensorCat A hA).comp ((tensorCat A hA).eqH h) Y) =
      (tensorCat A hA).comp ((tensorCat A hA).eqH h) ((tensorCat A hA).comp P Y) := by
  subst h
  simp only [TLCat.conjH, TLCat.eqH_self, (tensorCat A hA).id_comp, (tensorCat A hA).comp_id]

theorem colV_eqH {a b : ℕ} (h : a = b) (Y : (tensorCat A hA).Hom 0 a) (F : Fin b → Fin 2) :
    colV A hA ((tensorCat A hA).comp ((tensorCat A hA).eqH h) Y) F = colV A hA Y (fun p => F (Fin.cast h p)) := by
  rw [colV_comp, eqH_mulVec]

theorem row_eqH {a b : ℕ} (h : a = b) (X : (tensorCat A hA).Hom a 0) (G : Fin b → Fin 2) :
    ((tensorCat A hA).comp X ((tensorCat A hA).eqH h.symm)).1 Fin.elim0 G = X.1 Fin.elim0 (fun p => G (Fin.cast h p)) := by
  subst h
  rw [TLCat.eqH_self, (tensorCat A hA).comp_id]; rfl

/-- The cable coordinates of the `tgtN` layout are those of the `NS` layout. -/
theorem cabT_cast_glue {n k : ℕ} (h : tgtN n (k + 1) = NS n k) (g : Fin (k + 1) → Fin n → Fin 2) :
    cabT (fun p => (glue g : Fin (NS n k) → Fin 2) (Fin.cast h p)) = g := by
  funext c t
  simp only [cabT, win, winIdx]
  rw [← glue_idxM g c t]
  congr 1
  ext
  simp [idxM_val]

/-- **The projected cups of a plan in the cable coordinates**: at the leading words of `J`, the projected cups
`PoutM · cups` are `Π_pairs c_{J a}` over the pairs `(a, b)` with `J a + J b = n` (and `0` if some pair has
`J a + J b ≠ n`); `c_j = (-1)^j A^{n-2j} / G(n, j)` (`cupCoeff`).  At every `A ≠ 0` with `Δ_j ≠ 0` for `j < n` and
`G(n, j) ≠ 0` for `j ≤ n`. -/
theorem projCups_lead {n : ℕ} (hΔ : ∀ j < n, JW.Δ (loopVal A) j ≠ 0) (hG : ∀ j ≤ n, gb (A ^ 4) n j ≠ 0)
    (L k : ℕ) (hL : L = k + 1) (h : tgtN n L = NS n k) (plan : List ℕ) (hp : Engine.Plat.PlanOK plan)
    (hlen : 2 * plan.length = L) (J : Fin (k + 1) → Fin (n + 1)) :
    (((tensorCat A hA).PoutM n k).1 *ᵥ fun F =>
        ((tensorCat A hA).comp ((tensorCat A hA).eqH h) ((tensorCat A hA).cupsOfK n plan L)).1 F Fin.elim0)
      (glue fun i => lead n (J i)) =
      pairProd (cupPair A n) plan L (fun c => J (Fin.cast hL c)) := by
  subst hL
  have e0 : (fun F => ((tensorCat A hA).comp ((tensorCat A hA).eqH h) ((tensorCat A hA).cupsOfK n plan (k + 1))).1
      F Fin.elim0) = colV A hA ((tensorCat A hA).comp ((tensorCat A hA).eqH h) ((tensorCat A hA).cupsOfK n plan (k + 1))) :=
    rfl
  rw [e0, ← colV_comp, ← (tensorCat A hA).conjH_PoutC n k h, conjH_comp_eqH, colV_eqH]
  have e1 := PoutC_cupsOfK_col A hA n hΔ hG plan hp
  rw [hlen] at e1
  rw [e1, cabT_cast_glue]
  have e2 := pairProd_map (projCup A n) (fun x : Fin (n + 1) => lead n x) plan (k + 1) J
  simp only [Function.comp_def] at e2
  rw [e2]
  simp only [Fin.cast_eq_self]
  exact pairProd_congr (fun x y => projCup_lead A hA n hG (Nat.lt_succ_iff.1 x.isLt) (Nat.lt_succ_iff.1 y.isLt))
    plan (k + 1) J

/-- **The caps of a plan against a tensor product of cable vectors**: `Π_pairs cap(v a ⊗ v b)` over the pairs of the
plan (`nestCap`). -/
theorem caps_dot_tensM {n : ℕ} (L k : ℕ) (hL : L = k + 1) (h : tgtN n L = NS n k) (plan : List ℕ)
    (hp : Engine.Plat.PlanOK plan) (hlen : 2 * plan.length = L) (v : Fin (k + 1) → V K n) :
    (fun G => ((tensorCat A hA).comp ((tensorCat A hA).capsOfK n plan L) ((tensorCat A hA).eqH h.symm)).1
        Fin.elim0 G) ⬝ᵥ tensM v = pairProd (nestCap A n) plan L (fun c => v (Fin.cast hL c)) := by
  subst hL
  have e : ∀ G, ((tensorCat A hA).comp ((tensorCat A hA).capsOfK n plan (k + 1)) ((tensorCat A hA).eqH h.symm)).1
      Fin.elim0 G = ((tensorCat A hA).capsOfK n plan (k + 1)).1 Fin.elim0 (fun p => G (Fin.cast h p)) :=
    fun G => row_eqH A hA h _ G
  simp only [dotProduct, e]
  rw [sum_glue]
  have e1 := capsOfK_row A hA n plan hp
  rw [hlen] at e1
  simp only [e1, cabT_cast_glue, tensM_glue, Fin.cast_eq_self]
  rw [sum_pairProd (capK A n) plan (k + 1) hlen.symm v]
  refine pairProd_congr (fun x y => ?_) plan (k + 1) v
  rw [nestCap_eq_sum]
  exact Finset.sum_congr rfl fun f _ => Finset.sum_congr rfl fun g _ => by ring

end Cables

/-! ### On the unit circle: the caps cost `1`, the cups `n + 1` each and the cut cup `1` -/

section Bounds

/-- The summed weight of a cup between cables with weights `w1`, `w2`: `Σ_{x, y} |cupPair(x, y)| w1(x) w2(y)`. -/
noncomputable def cupTheta (a : ℂ) (n : ℕ) (w1 w2 : Fin (n + 1) → ℝ) : ℝ :=
  ∑ x : Fin (n + 1), ∑ y : Fin (n + 1), ‖cupPair a n x y‖ * w1 x * w2 y

theorem cupTheta_nonneg (a : ℂ) (n : ℕ) {w1 w2 : Fin (n + 1) → ℝ} (h1 : ∀ x, 0 ≤ w1 x) (h2 : ∀ x, 0 ≤ w2 x) :
    0 ≤ cupTheta a n w1 w2 :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => mul_nonneg (mul_nonneg (norm_nonneg _) (h1 _)) (h2 _)

variable {a : ℂ} (ha : ‖a‖ = 1)
include ha

/-- **The caps of a plan cost at most `1`**: against a vector q-symmetric on every cable, the caps are at most its
orientation-weighted norm, for an orientation that alternates on the pairs of the plan (`norm_nestCap_u_le`, pair by
pair). -/
theorem norm_caps_dot_le {n : ℕ} (L k : ℕ) (hL : L = k + 1) (h : tgtN n L = NS n k) (plan : List ℕ)
    (hp : Engine.Plat.PlanOK plan) (hlen : 2 * plan.length = L) (o : Fin (k + 1) → Bool)
    (ho : PlanAlt plan L (fun c => o (Fin.cast hL c))) {x : V ℂ (NS n k)} (hx : SymM a x) :
    ‖(fun G => ((tensorCat a (A_ne_zero_of_norm ha)).comp ((tensorCat a (A_ne_zero_of_norm ha)).capsOfK n plan L)
        ((tensorCat a (A_ne_zero_of_norm ha)).eqH h.symm)).1 Fin.elim0 G) ⬝ᵥ x‖ ≤ gnormO (a ^ 4) n k o x := by
  have ha0 := A_ne_zero_of_norm ha
  conv_lhs => rw [symM_eq_sum a ha0 hx]
  rw [dotProduct_sum]
  simp only [dotProduct_smul, smul_eq_mul]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun J _ => ?_
  rw [norm_mul, caps_dot_tensM a ha0 L k hL h plan hp hlen]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  subst hL
  simp only [Fin.cast_eq_self] at ho ⊢
  rw [norm_pairProd]
  have e := pairProd_map (fun x y => ‖nestCap a n x y‖) (fun q : Bool × Fin (n + 1) => u a n q.2) plan (k + 1)
    (fun c => (o c, J c))
  rw [show (fun c => u a n (J c)) = (fun q : Bool × Fin (n + 1) => u a n q.2) ∘ (fun c => (o c, J c)) from rfl, e]
  refine pairProd_le_prod (r := fun q q' : Bool × Fin (n + 1) => q.1 ≠ q'.1) (β := fun q => gw (a ^ 4) n q.1 q.2)
    (fun _ _ => norm_nonneg _) (fun _ => gw_nonneg _ _ _ _) ?_ plan (k + 1) _ ?_
  · rintro ⟨o1, j1⟩ ⟨o2, j2⟩ h12
    cases o1 <;> cases o2 <;> simp only [ne_eq, not_true_eq_false] at h12
    · exact norm_nestCap_u_le ha false n _ _
    · exact norm_nestCap_u_le ha true n _ _
  · exact (planRel_map (· ≠ ·) Prod.fst plan (k + 1) _).1 ho

omit ha in
/-- The summed weight of a cup: only `y = n - x` contributes. -/
theorem cupTheta_eq (n : ℕ) (w1 w2 : Fin (n + 1) → ℝ) :
    cupTheta a n w1 w2 = ∑ x : Fin (n + 1), ‖cupCoeff a n x‖ * w1 x * w2 ⟨n - x, by omega⟩ := by
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [Finset.sum_eq_single ⟨n - x, by omega⟩]
  · rw [cupPair, if_pos (by simp only; have := x.isLt; omega)]
  · intro y _ hy
    rw [cupPair, if_neg (fun e => hy (Fin.ext (by simp only; omega))), norm_zero, zero_mul, zero_mul]
  · simp

/-- **One cup costs `n + 1`** between an up and a down cable (`cup_weight_sum`). -/
theorem cupTheta_gw {n : ℕ} (hG : ∀ j ≤ n, gb (a ^ 4) n j ≠ 0) {b b' : Bool} (hbb' : b ≠ b') :
    cupTheta a n (fun x => gw (a ^ 4) n b x) (fun x => gw (a ^ 4) n b' x) = n + 1 := by
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  rw [cupTheta_eq]
  have hs := cup_weight_sum ha b n hG
  rw [← Fin.sum_univ_eq_sum_range] at hs
  rw [← hs]
  exact Finset.sum_congr rfl fun x _ => by simp only; ring

/-- The weight of the cut cable: the state `u₀`. -/
def cutW (n : ℕ) (x : Fin (n + 1)) : ℝ := if (x : ℕ) = 0 then 1 else 0

/-- **The cut cup costs `1`** (`cut_weight`): the cut cable carries `u₀`, its partner `u_n`. -/
theorem cupTheta_cut {n : ℕ} (b : Bool) : cupTheta a n (cutW n) (fun x => gw (a ^ 4) n b x) = 1 := by
  rw [cupTheta_eq, Finset.sum_eq_single 0 (fun x _ hx => by
    rw [cutW, if_neg (show ¬ ((x : ℕ) = 0) from fun e => hx (Fin.ext e)), mul_zero, zero_mul]) (by simp)]
  simp only [cutW, Fin.val_zero, if_pos, mul_one, Nat.sub_zero]
  exact cut_weight ha n b

/-- The weights of oriented cables. -/
noncomputable def orW (a : ℂ) (n : ℕ) {L : ℕ} (o : Fin L → Bool) (c : Fin L) (x : Fin (n + 1)) : ℝ :=
  gw (a ^ 4) n (o c) x

/-- The weights of oriented cables, cable `0` cut (in the state `u₀`). -/
noncomputable def cutOrW (a : ℂ) (n : ℕ) {L : ℕ} (o : Fin L → Bool) (c : Fin L) (x : Fin (n + 1)) : ℝ :=
  if (c : ℕ) = 0 then cutW n x else gw (a ^ 4) n (o c) x

/-- **A cup costs `n + 1`**: over the pairs of a plan with an alternating orientation, the summed cup weights are at
most `(n + 1)^{#pairs}` (`cup_weight_sum`). -/
theorem cup_pairs_le {n : ℕ} (hG : ∀ j ≤ n, gb (a ^ 4) n j ≠ 0) (plan : List ℕ) (L : ℕ) (o : Fin L → Bool)
    (ho : PlanAlt plan L o) : pairProd (cupTheta a n) plan L (orW a n o) ≤ (n + 1) ^ plan.length := by
  have e := pairProd_map (cupTheta a n) (fun b (x : Fin (n + 1)) => gw (a ^ 4) n b x) plan L o
  rw [show orW a n o = (fun b (x : Fin (n + 1)) => gw (a ^ 4) n b x) ∘ o from rfl, e]
  refine pairProd_le_pow (r := (· ≠ ·)) (fun _ _ => cupTheta_nonneg a n (fun _ => gw_nonneg _ _ _ _)
    (fun _ => gw_nonneg _ _ _ _)) ?_ plan L o ho
  intro b b' hbb'
  exact le_of_eq (cupTheta_gw ha hG hbb')

/-- **The cut cup costs `1`**: over the pairs of a plan with an alternating orientation, the cable `0` carrying
`u₀`, the summed cup weights are at most `(n + 1)^{#pairs - 1}` (`cut_weight` for the pair through cable `0`). -/
theorem cup_pairs_cut_le {n : ℕ} (hG : ∀ j ≤ n, gb (a ^ 4) n j ≠ 0) : ∀ (plan : List ℕ) (L : ℕ) (o : Fin L → Bool),
    2 * plan.length = L → 0 < L → PlanAlt plan L o →
    pairProd (cupTheta a n) plan L (cutOrW a n o) ≤ (n + 1) ^ (plan.length - 1)
  | [], L, _, hlen, hL, _ => by simp at hlen; omega
  | _ :: _, 0, _, _, _, ho => ho.elim
  | _ :: _, 1, _, _, _, ho => ho.elim
  | m :: plan, L + 2, o, hlen, _, ⟨hm, hne, ho⟩ => by
    have hlen' : 2 * plan.length = L := by simp at hlen; omega
    rw [pairProd_cons _ m plan hm, List.length_cons, Nat.add_sub_cancel]
    have hnp : (0 : ℝ) ≤ n + 1 := by positivity
    rcases Nat.eq_zero_or_pos m with rfl | hm0
    · -- the pair through cable `0` is the cut cup
      have e0 : cutOrW a n o ⟨0, by omega⟩ = cutW n := funext fun x => if_pos rfl
      have e1 : cutOrW a n o ⟨0 + 1, by omega⟩ = fun x : Fin (n + 1) => gw (a ^ 4) n (o ⟨0 + 1, by omega⟩) x :=
        funext fun x => by simp [cutOrW]
      have e2 : cutOrW a n o ∘ skip2 0 = orW a n (o ∘ skip2 0) :=
        funext fun c => funext fun x => by simp [cutOrW, orW, skip2_val]
      rw [e0, e1, cupTheta_cut ha, one_mul, e2]
      exact cup_pairs_le ha hG plan L _ ho
    · have e0 : cutOrW a n o ⟨m, by omega⟩ = fun x : Fin (n + 1) => gw (a ^ 4) n (o ⟨m, by omega⟩) x :=
        funext fun x => by simp only [cutOrW]; rw [if_neg (show ¬ (m = 0) by omega)]
      have e1 : cutOrW a n o ⟨m + 1, by omega⟩ = fun x : Fin (n + 1) => gw (a ^ 4) n (o ⟨m + 1, by omega⟩) x :=
        funext fun x => by simp [cutOrW]
      have e2 : cutOrW a n o ∘ skip2 m = cutOrW a n (o ∘ skip2 m) :=
        funext fun c => funext fun x => by
          simp only [Function.comp_apply, cutOrW, skip2_val]
          by_cases hc : (c : ℕ) = 0
          · have hcm : (c : ℕ) < m := by omega
            rw [if_pos (show (if (c : ℕ) < m then (c : ℕ) else (c : ℕ) + 2) = 0 by rw [if_pos hcm]; exact hc),
              if_pos hc]
          · by_cases hcm : (c : ℕ) < m <;> simp [hc, hcm]
      rw [e0, e1, cupTheta_gw ha hG hne, e2]
      have hL0 : 0 < L := by omega
      have hpl : 1 ≤ plan.length := by omega
      calc (n + 1 : ℝ) * pairProd (cupTheta a n) plan L (cutOrW a n (o ∘ skip2 m))
          ≤ (n + 1) * (n + 1) ^ (plan.length - 1) :=
            mul_le_mul_of_nonneg_left (cup_pairs_cut_le hG plan L _ hlen' hL0 ho) hnp
        _ = (n + 1) ^ plan.length := by
            rw [← pow_succ']; congr 1; omega

/-- **The projected cups of a plat, summed with the cut and the orientation weights, cost `(n + 1)^{b - 1}`**:
`Σ_J |Π_pairs cupPair((0, J) a, (0, J) b)| Π_p γ_{o (p + 1)}(J p) ≤ (n + 1)^{#pairs - 1}`, the cable `0` carrying `u₀`,
for an orientation alternating on the pairs of the plan. -/
theorem sum_cups_le {n : ℕ} (hG : ∀ j ≤ n, gb (a ^ 4) n j ≠ 0) (L k : ℕ) (hL : L = k + 1) (plan : List ℕ)
    (hlen : 2 * plan.length = L) (o : Fin (k + 1) → Bool) (ho : PlanAlt plan L (fun c => o (Fin.cast hL c))) :
    ∑ J : Fin k → Fin (n + 1), ‖pairProd (cupPair a n) plan L
        (fun c => (Fin.cons 0 J : Fin (k + 1) → Fin (n + 1)) (Fin.cast hL c))‖ *
      ∏ p, gw (a ^ 4) n (o p.succ) (J p) ≤ (n + 1) ^ (plan.length - 1) := by
  subst hL
  simp only [Fin.cast_eq_self] at ho ⊢
  have key := sum_pairProd (fun x y => ‖cupPair a n x y‖) plan (k + 1) hlen.symm (cutOrW a n o)
  rw [CoeffM.sum_cons] at key
  have e : ∀ (x : Fin (n + 1)) (J : Fin k → Fin (n + 1)),
      pairProd (fun x y => ‖cupPair a n x y‖) plan (k + 1) (Fin.cons x J) *
        ∏ c, cutOrW a n o c ((Fin.cons x J : Fin (k + 1) → Fin (n + 1)) c) =
      cutW n x * (pairProd (fun x y => ‖cupPair a n x y‖) plan (k + 1) (Fin.cons x J) *
        ∏ p, gw (a ^ 4) n (o p.succ) (J p)) := by
    intro x J
    rw [Fin.prod_univ_succ]
    simp only [cutOrW, Fin.val_zero, if_true, Fin.cons_zero, Fin.cons_succ, Fin.val_succ,
      Nat.add_one_ne_zero, if_false]
    ring
  simp only [e] at key
  rw [Fintype.sum_eq_single 0 (fun x hx => by
    rw [Finset.sum_eq_zero fun J _ => by rw [cutW, if_neg (show ¬ ((x : ℕ) = 0) from fun h => hx (Fin.ext h)),
      zero_mul]])] at key
  simp only [cutW, Fin.val_zero, if_true, one_mul] at key
  simp only [norm_pairProd]
  rw [key]
  exact cup_pairs_cut_le ha hG plan (k + 1) o hlen (by omega) ho

end Bounds

/-! ### The orientation of a plat -/

section Orient
open Engine.Plat

/-- **Alternation from the partner map**: an orientation that differs on every cable and its partner under the
cups of a valid plan alternates on the pairs of the plan. -/
theorem planAlt_of_partner : ∀ (plan : List ℕ), PlanOK plan → ∀ (L : ℕ), 2 * plan.length = L →
    ∀ o : Fin L → Bool, (∀ (c : Fin L) (h : planPartner plan c < L), o ⟨planPartner plan c, h⟩ ≠ o c) →
    PlanAlt plan L o
  | [], _, L, hL, _, _ => by simp at hL; exact hL.symm
  | _ :: _, _, 0, hL, _, _ => by simp at hL
  | _ :: _, _, 1, hL, _, _ => by simp at hL
  | m :: plan, hp, L + 2, hL, o, h => by
    have hL' : 2 * plan.length = L := by simp at hL; omega
    have hm : m ≤ L := by have := hp.1; omega
    refine ⟨hm, ?_, ?_⟩
    · have hpm : planPartner (m :: plan) m = m + 1 := by simp [planPartner]
      have h1 := h ⟨m, by omega⟩ (by simp only; rw [hpm]; omega)
      have e : (⟨planPartner (m :: plan) m, by rw [hpm]; omega⟩ : Fin (L + 2)) = ⟨m + 1, by omega⟩ := Fin.ext hpm
      simp only at h1
      rw [e] at h1
      exact fun h2 => h1 h2.symm
    · refine planAlt_of_partner plan hp.2 L hL' _ fun c hc => ?_
      have hv : planPartner (m :: plan) (skip2 m c) = (skip2 m (⟨planPartner plan c, hc⟩ : Fin L) : ℕ) := by
        rw [skip2_val, skip2_val, planPartner_cons_lift]
      have h1 := h (skip2 m c) (by rw [hv]; exact (skip2 m _).isLt)
      have e : (⟨planPartner (m :: plan) (skip2 m c), by rw [hv]; exact (skip2 m _).isLt⟩ : Fin (L + 2)) =
          skip2 m ⟨planPartner plan c, hc⟩ := Fin.ext hv
      rw [e] at h1
      exact h1

/-- **The orientation of a plat**: cable `c` (from `0`) at the bottom runs upward in the walk's orientation
(`upAt`, position `c + 1`). -/
def platOri (P : Engine.Plat) (c : Fin (P.k + 1)) : Bool := upAt P ((c : ℕ) + 1)

theorem decide_lt_ne {x y : ℕ} (h : x ≠ y) : decide (y < x) ≠ decide (x < y) := by
  rcases Nat.lt_or_gt_of_ne h with h1 | h1
  · simp [h1, Nat.lt_asymm h1]
  · simp [h1, Nat.lt_asymm h1]

section
variable (P : Engine.Plat) (hP : IsPlat P)
include hP

theorem orbitMin_ne_partner {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2 * P.b) :
    orbitMin (retMap P) (2 * P.b) s ≠ orbitMin (retMap P) (2 * P.b) (partner P.bot s) := by
  have H := invPair_plat P hP
  intro e
  have hs' := H.a_mem s hs.1 hs.2
  obtain ⟨t, ht⟩ := H.sameOrb_of_orbitMin hs ⟨hs'.1, hs'.2⟩ e
  exact H.bipartite hs t ht

/-- The walk's orientation differs across a cup. -/
theorem upAt_partner_ne {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2 * P.b) : upAt P (partner P.bot s) ≠ upAt P s := by
  have H := invPair_plat P hP
  unfold upAt
  rw [H.a_a s hs.1 hs.2]
  exact decide_lt_ne (orbitMin_ne_partner P hP hs)

/-- The walk's orientation differs across a cap, carried down through the braid (`capRet`). -/
theorem upAt_capRet_ne {s : ℕ} (hs : 1 ≤ s ∧ s ≤ 2 * P.b) : upAt P (capRet P s) ≠ upAt P s := by
  have H := invPair_plat P hP
  have hτ := H.t_mem s hs.1 hs.2
  have e1 : orbitMin (retMap P) (2 * P.b) (partner P.bot (capRet P s)) = orbitMin (retMap P) (2 * P.b) s :=
    H.orbitMin_congr hs ⟨1, rfl⟩
  have e2 : orbitMin (retMap P) (2 * P.b) (partner P.bot s) = orbitMin (retMap P) (2 * P.b) (capRet P s) :=
    H.orbitMin_congr ⟨hτ.1, hτ.2⟩ ⟨1, by show partner P.bot (capRet P (capRet P s)) = _; rw [H.t_t s hs.1 hs.2]⟩
  unfold upAt
  rw [e1, ← e2]
  exact decide_lt_ne (orbitMin_ne_partner P hP hs)

/-- **The orientation alternates on the cups**. -/
theorem platOri_bot : PlanAlt (cupPlan (2 * P.b) P.bot) (2 * P.b)
    (fun c => platOri P (Fin.cast (k_add_one P hP).symm c)) := by
  obtain ⟨-, hok, hlen⟩ := cupPlan_spec hP.2.2.1
  refine planAlt_of_partner _ hok _ hlen _ fun c hc => ?_
  simp only [platOri, Fin.val_cast]
  have e := partner_eq_planPartner hP.2.2.1 c c.isLt
  rw [← e]
  exact upAt_partner_ne P hP ⟨by omega, by omega⟩

/-- **The orientation, carried up through the braid by its permutation, alternates on the caps**. -/
theorem platOri_top : PlanAlt (cupPlan (2 * P.b) P.top) (2 * P.b)
    (fun c => platOri P ((TLC.wordPermM P.k P.word)⁻¹ (Fin.cast (k_add_one P hP).symm c))) := by
  have hv : TLC.Valid P.k P.word := hP.2.1
  have hk := k_add_one P hP
  obtain ⟨-, hok, hlen⟩ := cupPlan_spec hP.2.2.2
  refine planAlt_of_partner _ hok _ hlen _ fun c hc => ?_
  set π := TLC.wordPermM P.k P.word
  set i : Fin (P.k + 1) := π⁻¹ (Fin.cast hk.symm c)
  have hπi : π i = Fin.cast hk.symm c := by simp [i]
  have hthru : thru P.word ((i : ℕ) + 1) = (c : ℕ) + 1 := by rw [thru_perm hv i, hπi]; rfl
  have hpt : partner P.top ((c : ℕ) + 1) = planPartner (cupPlan (2 * P.b) P.top) c + 1 :=
    partner_eq_planPartner hP.2.2.2 c c.isLt
  have hret : capRet P ((i : ℕ) + 1) = ((π⁻¹ (Fin.cast hk.symm ⟨_, hc⟩) : Fin (P.k + 1)) : ℕ) + 1 := by
    unfold capRet
    rw [hthru, hpt]
    exact thruInv_perm hv (Fin.cast hk.symm ⟨_, hc⟩)
  simp only [platOri]
  rw [← hret]
  exact upAt_capRet_ne P hP ⟨by omega, by have := i.isLt; omega⟩

end

end Orient

/-! ### The plat highest-weight terms -/

section Plat
open Engine.Plat

/-- **The terms of the plat highest-weight sum cost `(n + 1)^{b - 1} · 3^{n |w|}` in all.**  For a plat on `2b`
cables and every `a` on the unit circle with `Δ_j ≠ 0` for `j < n` and `G(n, j) ≠ 0` for `j ≤ n`:
`Σ_J |(PoutM · cups)(0ⁿ, lead J)| · |caps(β (u₀ ⊗ u_J))| ≤ (n + 1)^{b - 1} 3^{n |w|}`, the sum over the states
`J` of the cables `1, …, 2b - 1`, cable `0` cut in the state `u₀`.  The caps are at most the orientation-weighted
norm for the walk's orientation carried through the braid (`norm_caps_dot_le`, `platOri_top`), each letter costs
`3^n` (`gnormO_cableM_le`), and the projected cups with those weights cost `(n + 1)^{b - 1}` (`sum_cups_le`,
`platOri_bot`). -/
theorem hw_terms_le (P : Engine.Plat) (hP : IsPlat P) (n : ℕ) {a : ℂ} (ha : ‖a‖ = 1)
    (hΔ : ∀ j < n, JW.Δ (loopVal a) j ≠ 0) (hG : ∀ j ≤ n, gb (a ^ 4) n j ≠ 0) (h : tgtN n (2 * P.b) = NS n P.k) :
    ∑ J : Fin P.k → Fin (n + 1),
      ‖(((tensorCat a (A_ne_zero_of_norm ha)).PoutM n P.k).1 *ᵥ fun F =>
          ((tensorCat a (A_ne_zero_of_norm ha)).comp ((tensorCat a (A_ne_zero_of_norm ha)).eqH h)
            ((tensorCat a (A_ne_zero_of_norm ha)).cupsOfK n (cupPlan (2 * P.b) P.bot) (2 * P.b))).1 F Fin.elim0)
        (glue (Fin.cons (lead n 0) fun p => lead n (J p)))‖ *
      ‖(fun G => ((tensorCat a (A_ne_zero_of_norm ha)).comp
            ((tensorCat a (A_ne_zero_of_norm ha)).capsOfK n (cupPlan (2 * P.b) P.top) (2 * P.b))
            ((tensorCat a (A_ne_zero_of_norm ha)).eqH h.symm)).1 Fin.elim0 G) ⬝ᵥ
        (((tensorCat a (A_ne_zero_of_norm ha)).cableM a n P.k P.word).1 *ᵥ
          tensM (Fin.cons (u a n 0) fun p => u a n (J p)))‖ ≤
      (n + 1) ^ (P.b - 1) * 3 ^ (n * P.word.length) := by
  have ha0 := A_ne_zero_of_norm ha
  have hv : TLC.Valid P.k P.word := hP.2.1
  have hL : 2 * P.b = P.k + 1 := (k_add_one P hP).symm
  obtain ⟨-, hokB, hlenB⟩ := cupPlan_spec hP.2.2.1
  obtain ⟨-, hokT, hlenT⟩ := cupPlan_spec hP.2.2.2
  set o := platOri P
  set W : ℝ := 3 ^ (n * P.word.length)
  have hW : 0 ≤ W := by positivity
  -- the cap and braid factor of each term
  have hcap : ∀ J : Fin P.k → Fin (n + 1),
      ‖(fun G => ((tensorCat a ha0).comp ((tensorCat a ha0).capsOfK n (cupPlan (2 * P.b) P.top) (2 * P.b))
            ((tensorCat a ha0).eqH h.symm)).1 Fin.elim0 G) ⬝ᵥ
        (((tensorCat a ha0).cableM a n P.k P.word).1 *ᵥ tensM (Fin.cons (u a n 0) fun p => u a n (J p)))‖ ≤
      W * ∏ p, gw (a ^ 4) n (o p.succ) (J p) := by
    intro J
    have hx : SymM a (tensM (Fin.cons (u a n 0) fun p => u a n (J p) : Fin (P.k + 1) → V ℂ n)) :=
      symM_tensM a fun i => Fin.cases (isSym_u a ha0 n 0) (fun p => isSym_u a ha0 n (J p)) i
    have h1 := norm_caps_dot_le ha (2 * P.b) P.k hL h _ hokT hlenT (fun i => o ((TLC.wordPermM P.k P.word)⁻¹ i))
      (platOri_top P hP) (symM_cableM a ha0 n P.k P.word hv hx)
    have h2 := gnormO_cableM_le ha P.word hv o hx
    rw [gnormO_tensM_cons] at h2
    exact h1.trans h2
  -- the cup factor of each term
  have hcup : ∀ J : Fin P.k → Fin (n + 1),
      (((tensorCat a ha0).PoutM n P.k).1 *ᵥ fun F =>
          ((tensorCat a ha0).comp ((tensorCat a ha0).eqH h)
            ((tensorCat a ha0).cupsOfK n (cupPlan (2 * P.b) P.bot) (2 * P.b))).1 F Fin.elim0)
        (glue (Fin.cons (lead n 0) fun p => lead n (J p))) =
      pairProd (cupPair a n) (cupPlan (2 * P.b) P.bot) (2 * P.b)
        (fun c => (Fin.cons 0 J : Fin (P.k + 1) → Fin (n + 1)) (Fin.cast hL c)) := by
    intro J
    have e : (Fin.cons (lead n 0) fun p => lead n (J p) : Fin (P.k + 1) → Fin n → Fin 2) =
        fun i => lead n ((Fin.cons 0 J : Fin (P.k + 1) → Fin (n + 1)) i) := by
      funext i; refine Fin.cases rfl (fun p => rfl) i
    rw [e]
    exact projCups_lead a ha0 hΔ hG (2 * P.b) P.k hL h _ hokB hlenB _
  calc _ ≤ ∑ J : Fin P.k → Fin (n + 1), ‖pairProd (cupPair a n) (cupPlan (2 * P.b) P.bot) (2 * P.b)
          (fun c => (Fin.cons 0 J : Fin (P.k + 1) → Fin (n + 1)) (Fin.cast hL c))‖ *
          (W * ∏ p, gw (a ^ 4) n (o p.succ) (J p)) :=
        Finset.sum_le_sum fun J _ => by
          rw [hcup J]; exact mul_le_mul_of_nonneg_left (hcap J) (norm_nonneg _)
    _ = W * ∑ J : Fin P.k → Fin (n + 1), ‖pairProd (cupPair a n) (cupPlan (2 * P.b) P.bot) (2 * P.b)
          (fun c => (Fin.cons 0 J : Fin (P.k + 1) → Fin (n + 1)) (Fin.cast hL c))‖ *
          ∏ p, gw (a ^ 4) n (o p.succ) (J p) := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun J _ => by ring
    _ ≤ W * (n + 1) ^ ((cupPlan (2 * P.b) P.bot).length - 1) :=
        mul_le_mul_of_nonneg_left (sum_cups_le ha hG (2 * P.b) P.k hL _ hlenB o (platOri_bot P hP)) hW
    _ = (n + 1) ^ (P.b - 1) * W := by
        rw [mul_comm, show (cupPlan (2 * P.b) P.bot).length = P.b by omega]

end Plat

end JonesRec.Recon.CoeffP

#print axioms JonesRec.Recon.CoeffP.hw_terms_le
#print axioms JonesRec.Recon.CoeffP.gnormO_cableM_le
#print axioms JonesRec.Recon.CoeffP.gnormO_crossM_le
#print axioms JonesRec.Recon.CoeffP.gnormO_Xab_basis
#print axioms JonesRec.Recon.CoeffP.norm_caps_dot_le
#print axioms JonesRec.Recon.CoeffP.sum_cups_le
#print axioms JonesRec.Recon.CoeffP.projCups_lead
#print axioms JonesRec.Recon.CoeffP.caps_dot_tensM
#print axioms JonesRec.Recon.CoeffP.cupsOfK_col
#print axioms JonesRec.Recon.CoeffP.PoutC_cupsOfK_col
#print axioms JonesRec.Recon.CoeffP.capsOfK_row
#print axioms JonesRec.Recon.CoeffP.platOri_bot
#print axioms JonesRec.Recon.CoeffP.platOri_top
#print axioms JonesRec.Recon.CoeffP.sum_pairProd
