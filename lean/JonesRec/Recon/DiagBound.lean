import JonesRec.Recon.BaseChange
import JonesRec.Recon.LaurentL1

/-!
# Diagram mass: supports and ℓ¹ bounds for stacking over `ℤ[A^±]`

`BaseChange.lean` computes the cut cable as a finitely supported combination of noncrossing diagrams with
coefficients in `ℤ[T;T⁻¹]` (`NCDiag n m →₀ ℤ[T;T⁻¹]`), stacked by `compR d`.  To certify a band and a coefficient
bound for the Jones polynomial, this file controls two quantities of such a combination `X`: the exponent support of
every coefficient, and the total ℓ¹ mass `nrm X = Σ_z l1 (X z)` (`l1` from `LaurentL1.lean`).

* **The predicate.**  `Bd X k B` says every coefficient `X z` is supported in `[-k, k]` and `nrm X ≤ B`.  It is
  closed under sums (`Bd.add`, `Bd.zero`, `Bd.sum`), holds for singles (`Bd.single`), is monotone (`Bd.mono`),
  and scalar multiplication by `r` supported in `[-j, j]` gives `(k + j, l1 r · B)` (`Bd.smul`).  Adding a strand
  does not change the bound (`bd_wrR`); `oneR`, `cupR`, `capR` satisfy `Bd _ 0 1` (`bd_oneR`, `bd_cupR`,
  `bd_capR`).  Every coefficient is bounded by the mass (`l1_le_nrm`).
* **The stacking bound** (`bd_compR`).  If the loop value `d` is supported in `[-2, 2]` with `l1 d ≤ 2`, and every
  pair of diagrams in the supports of `X` and `Y` closes at most `L` loops, then
  `Bd X kX BX → Bd Y kY BY → Bd (compR d X Y) (kX + kY + 2L) (2^L · BX · BY)`.  Proof: expand both sides as double
  sums of singles, apply `compR_single` to each term, and bound each coefficient `X x · Y y · d ^ nloops x y` with
  `SupportedIn.mul'`, `SupportedIn.pow'`, `l1_mul_le`, `l1_pow_le`.
* **Loop counts.**  A cap on top closes at most one loop (`nloops_capP_le_one`, from `nloops_cap_of_reach` /
  `nloops_cap_of_not_reach`); a cup underneath closes at most one, by duality (`nloops_cupP_right_le_one`, via
  `nloops_dual`, `dual_cupP`); an `e`-diagram (cup then cap) underneath closes at most one, because `nloops_assoc`
  together with `nloops_capB` and `nloops_cup` reduces it to a cup underneath (`nloops_eP_right_le_one`).  The
  diagram-level versions for the supports of `cupR`, `capR`, `eR` are `cupR_loops`, `capR_loops`, `eR_loops`
  (with `cupR_mem`, `capR_mem` identifying those supports).
* **Algebra of `compR`.**  Stacking is associative (`compR_assoc`, from `comp_assoc'` and `nloops_assoc`) and has
  `oneR` as right unit (`compR_one_right`, from `comp_idP` and `nloops_idP_right`); these let later files peel
  crossings off a product one at a time.

Mathlib supplies `Finsupp.induction_linear`, `Finsupp.sum_single`, `Finset.sum_mul_sum`, `Finset.sum_comm`,
`Finset.sum_subset`, `Finset.single_le_sum` and `Finset.induction_on`; the loop lemmas (`nloops_*`, `comp_*`) are the
project's matching model (`TL/Match`).  The mass `nrm`, the predicate `Bd` and all the bounds are new.  Headlines:
`bd_compR`, `compR_assoc`, `compR_one_right`, `nloops_eP_right_le_one`, `bd_wrR`, `eR_loops`, `l1_le_nrm`.
-/

namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial

section Loops
variable {α γ : Type*}
theorem nloops_capP_le_one (n i : ℕ) (hi : i ≤ n) (y : Part α (Fin (n + 2))) :
    nloops (capP n i) y ≤ 1 := by
  by_cases h : ∃ v, (y ⊔ pairS (Sum.inr ⟨i, by omega⟩) (Sum.inr ⟨i + 1, by omega⟩))
      (Sum.inr ⟨i, by omega⟩) (Sum.map id (skip n i) v)
  · rw [nloops_cap_of_reach n i hi y h]; exact Nat.zero_le _
  · rw [nloops_cap_of_not_reach n i hi y h]

theorem nloops_cupP_right_le_one (n i : ℕ) (hi : i ≤ n) (x : Part (Fin (n + 2)) γ) :
    nloops x (cupP n i) ≤ 1 := by
  rw [← nloops_dual, dual_cupP]; exact nloops_capP_le_one n i hi _

/-- An `e`-diagram (cup then cap) stacked underneath closes at most one loop. -/
theorem nloops_eP_right_le_one [Finite γ] (m l : ℕ) (hl : l ≤ m) (x : Part (Fin (m + 2)) γ) :
    nloops x (comp (cupP m l) (capP m l)) ≤ 1 := by
  have h := nloops_assoc x (cupP m l) (capP m l)
  rw [nloops_capB m l hl, nloops_cup m l hl] at h
  have := nloops_cupP_right_le_one m l hl x
  omega
end Loops

section CompRAlg
variable {R : Type*} [CommRing R] (d : R)

/-- Stacking over a commutative ring is associative. -/
theorem compR_assoc {n m k l : ℕ} (X : NCDiag k l →₀ R) (Y : NCDiag m k →₀ R) (Z : NCDiag n m →₀ R) :
    compR d (compR d X Y) Z = compR d X (compR d Y Z) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | single x a =>
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add Y Y' hY hY' => simp only [map_add, LinearMap.add_apply, hY, hY']
    | single y b =>
      induction Z using Finsupp.induction_linear with
      | zero => simp
      | add Z Z' hZ hZ' => simp only [map_add, hZ, hZ']
      | single z c =>
        simp only [compR_single]
        have e : dcomp admissible_nc (dcomp admissible_nc x y) z = dcomp admissible_nc x (dcomp admissible_nc y z) :=
          Subtype.ext (comp_assoc' _ _ _)
        rw [e]
        congr 1
        have h := nloops_assoc x.1 y.1 z.1
        simp only [dcomp] at h ⊢
        calc a * b * d ^ nloops x.1 y.1 * c * d ^ nloops (comp x.1 y.1) z.1
            = a * b * c * d ^ (nloops (comp x.1 y.1) z.1 + nloops x.1 y.1) := by rw [pow_add]; ring
          _ = a * b * c * d ^ (nloops x.1 (comp y.1 z.1) + nloops y.1 z.1) := by rw [h]
          _ = a * (b * c * d ^ nloops y.1 z.1) * d ^ nloops x.1 (comp y.1 z.1) := by rw [pow_add]; ring
end CompRAlg

/-- `oneR` is a right unit for stacking. -/
theorem compR_one_right {R : Type*} [CommRing R] (d : R) {n m : ℕ} (X : NCDiag n m →₀ R) :
    compR d X (oneR n) = X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | single x a =>
    rw [oneR, compR_single]
    have e : dcomp admissible_nc x (did admissible_nc n) = x := Subtype.ext (comp_idP n x.1)
    rw [e]; simp [did, nloops_idP_right]

noncomputable def nrm {n m : ℕ} (X : NCDiag n m →₀ ℤ[T;T⁻¹]) : ℕ := ∑ z ∈ X.support, l1 (X z)

/-- `Bd X k B`: every coefficient of `X` is supported in `[-k, k]`, and the ℓ¹ mass of `X` is at most `B`. -/
def Bd {n m : ℕ} (X : NCDiag n m →₀ ℤ[T;T⁻¹]) (k B : ℕ) : Prop :=
  (∀ z, SupportedIn (X z) (-(k : ℤ)) k) ∧ nrm X ≤ B

theorem nrm_eq_sum_of_subset {n m : ℕ} (X : NCDiag n m →₀ ℤ[T;T⁻¹]) {s : Finset (NCDiag n m)}
    (hs : X.support ⊆ s) : nrm X = ∑ z ∈ s, l1 (X z) := by
  refine Finset.sum_subset hs fun z _ hz => ?_
  rw [Finsupp.notMem_support_iff.mp hz]; rfl

theorem Bd.add {n m : ℕ} {X Y : NCDiag n m →₀ ℤ[T;T⁻¹]} {k B B' : ℕ} (hX : Bd X k B) (hY : Bd Y k B') :
    Bd (X + Y) k (B + B') := by
  classical
  refine ⟨fun z => ?_, ?_⟩
  · intro e he
    rw [Finsupp.add_apply] at he
    by_cases h1 : e ∈ (X z).coeff.support
    · exact hX.1 z h1
    · by_cases h2 : e ∈ (Y z).coeff.support
      · exact hY.1 z h2
      · exfalso; rw [Finsupp.mem_support_iff] at he; rw [Finsupp.notMem_support_iff] at h1 h2
        exact he (by rw [AddMonoidAlgebra.coeff_add, Finsupp.add_apply, h1, h2, add_zero])
  · rw [nrm_eq_sum_of_subset _ Finsupp.support_add]
    calc ∑ z ∈ X.support ∪ Y.support, l1 ((X + Y) z)
        ≤ ∑ z ∈ X.support ∪ Y.support, (l1 (X z) + l1 (Y z)) :=
          Finset.sum_le_sum fun z _ => by rw [Finsupp.add_apply]; exact l1_add_le _ _
      _ = nrm X + nrm Y := by
          rw [Finset.sum_add_distrib, ← nrm_eq_sum_of_subset X Finset.subset_union_left,
            ← nrm_eq_sum_of_subset Y Finset.subset_union_right]
      _ ≤ B + B' := Nat.add_le_add hX.2 hY.2

theorem Bd.zero {n m : ℕ} (k B : ℕ) : Bd (0 : NCDiag n m →₀ ℤ[T;T⁻¹]) k B :=
  ⟨fun z e he => by simp at he, by simp [nrm]⟩

theorem Bd.sum {n m : ℕ} {ι : Type*} (s : Finset ι) (f : ι → NCDiag n m →₀ ℤ[T;T⁻¹]) (k : ℕ) (B : ι → ℕ)
    (h : ∀ i ∈ s, Bd (f i) k (B i)) : Bd (∑ i ∈ s, f i) k (∑ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using Bd.zero k 0
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self _ _)).add (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem Bd.single {n m : ℕ} (z : NCDiag n m) {a : ℤ[T;T⁻¹]} {k : ℕ} (ha : SupportedIn a (-(k : ℤ)) k) :
    Bd (Finsupp.single z a) k (l1 a) := by
  classical
  refine ⟨fun z' => ?_, ?_⟩
  · rw [Finsupp.single_apply]; split_ifs
    · exact ha
    · intro e he; simp at he
  · rw [nrm_eq_sum_of_subset _ Finsupp.support_single_subset, Finset.sum_singleton, Finsupp.single_eq_same]

theorem Bd.mono {n m : ℕ} {X : NCDiag n m →₀ ℤ[T;T⁻¹]} {k B k' B' : ℕ} (h : Bd X k B) (hk : k ≤ k')
    (hB : B ≤ B') : Bd X k' B' :=
  ⟨fun z => (h.1 z).mono' (by omega) (by omega), h.2.trans hB⟩

/-- **The stacking bound.** -/
theorem bd_compR {d : ℤ[T;T⁻¹]} (hd : SupportedIn d (-2) 2) (hd1 : l1 d ≤ 2) {n m k : ℕ}
    {X : NCDiag m k →₀ ℤ[T;T⁻¹]} {Y : NCDiag n m →₀ ℤ[T;T⁻¹]} {kX kY BX BY : ℕ} (L : ℕ)
    (hL : ∀ x ∈ X.support, ∀ y ∈ Y.support, nloops x.1 y.1 ≤ L) (hX : Bd X kX BX) (hY : Bd Y kY BY) :
    Bd (JonesRec.Recon.compR d X Y) (kX + kY + 2 * L) (2 ^ L * BX * BY) := by
  have hXY : JonesRec.Recon.compR d X Y = ∑ x ∈ X.support, ∑ y ∈ Y.support,
      Finsupp.single (dcomp admissible_nc x y) (X x * Y y * d ^ nloops x.1 y.1) := by
    conv_lhs => rw [← Finsupp.sum_single X, ← Finsupp.sum_single Y]
    simp only [Finsupp.sum, map_sum, LinearMap.coe_sum, Finset.sum_apply, compR_single]
    exact Finset.sum_comm
  rw [hXY]
  refine (Bd.sum _ _ _ (fun x => ∑ y ∈ Y.support, l1 (X x) * l1 (Y y) * 2 ^ L) fun x hx =>
    Bd.sum _ _ _ _ fun y hy => ?_).mono le_rfl ?_
  · refine (Bd.single _ ?_).mono le_rfl ?_
    · have h1 := ((hX.1 x).mul' (hY.1 y)).mul' (hd.pow' (nloops x.1 y.1))
      refine h1.mono' ?_ ?_ <;> have := hL x hx y hy <;> push_cast <;> nlinarith
    · calc l1 (X x * Y y * d ^ nloops x.1 y.1) ≤ l1 (X x) * l1 (Y y) * l1 d ^ nloops x.1 y.1 :=
            (l1_mul_le _ _).trans (Nat.mul_le_mul ((l1_mul_le _ _)) (l1_pow_le _ _))
        _ ≤ l1 (X x) * l1 (Y y) * 2 ^ L :=
            Nat.mul_le_mul_left _ ((Nat.pow_le_pow_left hd1 _).trans (Nat.pow_le_pow_right (by norm_num) (hL x hx y hy)))
  · calc ∑ x ∈ X.support, ∑ y ∈ Y.support, l1 (X x) * l1 (Y y) * 2 ^ L
        = 2 ^ L * nrm X * nrm Y := by
          rw [nrm, nrm, mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun y _ => by ring
      _ ≤ 2 ^ L * BX * BY := Nat.mul_le_mul (Nat.mul_le_mul_left _ hX.2) hY.2

theorem Bd.smul {n m : ℕ} {X : NCDiag n m →₀ ℤ[T;T⁻¹]} {k B j : ℕ} {r : ℤ[T;T⁻¹]}
    (hr : SupportedIn r (-(j : ℤ)) j) (hX : Bd X k B) : Bd (r • X) (k + j) (l1 r * B) := by
  refine ⟨fun z => ?_, ?_⟩
  · rw [Finsupp.smul_apply, smul_eq_mul]
    exact (hr.mul' (hX.1 z)).mono' (by push_cast; omega) (by push_cast; omega)
  · rw [nrm_eq_sum_of_subset _ Finsupp.support_smul]
    calc ∑ z ∈ X.support, l1 ((r • X) z) ≤ ∑ z ∈ X.support, l1 r * l1 (X z) :=
          Finset.sum_le_sum fun z _ => by rw [Finsupp.smul_apply, smul_eq_mul]; exact l1_mul_le _ _
      _ = l1 r * nrm X := by rw [nrm, Finset.mul_sum]
      _ ≤ l1 r * B := Nat.mul_le_mul_left _ hX.2

/-- Adding a strand does not change the bound. -/
theorem bd_wrR {n m : ℕ} {Z : NCDiag n m →₀ ℤ[T;T⁻¹]} {k B : ℕ} (h : Bd Z k B) : Bd (wrR Z) k B := by
  have : wrR Z = ∑ a ∈ Z.support, Finsupp.single (dwr admissible_nc a) (Z a) := rfl
  rw [this]
  exact (Bd.sum _ _ _ _ fun a _ => Bd.single _ (h.1 a)).mono le_rfl h.2

theorem cupR_mem {n i : ℕ} {y : NCDiag n (n + 2)} (hy : y ∈ (cupR n i : NCDiag n (n + 2) →₀ ℤ[T;T⁻¹]).support) :
    i ≤ n ∧ y.1 = cupP n i := by
  unfold cupR at hy; split_ifs at hy with h
  · exact ⟨h, by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]⟩
  · simp at hy

theorem capR_mem {n i : ℕ} {x : NCDiag (n + 2) n} (hx : x ∈ (capR n i : NCDiag (n + 2) n →₀ ℤ[T;T⁻¹]).support) :
    i ≤ n ∧ x.1 = capP n i := by
  unfold capR at hx; split_ifs at hx with h
  · exact ⟨h, by rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]⟩
  · simp at hx

theorem bd_oneR (n : ℕ) : Bd (oneR n : NCDiag n n →₀ ℤ[T;T⁻¹]) 0 1 := by
  unfold oneR; simpa [l1_one] using Bd.single (did admissible_nc n) supportedIn_one

theorem bd_cupR (n i : ℕ) : Bd (cupR n i : NCDiag n (n + 2) →₀ ℤ[T;T⁻¹]) 0 1 := by
  unfold cupR; split_ifs
  · simpa [l1_one] using Bd.single _ supportedIn_one
  · exact Bd.zero 0 1

theorem bd_capR (n i : ℕ) : Bd (capR n i : NCDiag (n + 2) n →₀ ℤ[T;T⁻¹]) 0 1 := by
  unfold capR; split_ifs
  · simpa [l1_one] using Bd.single _ supportedIn_one
  · exact Bd.zero 0 1

theorem cupR_loops {γ : ℕ} (n i : ℕ) (x : NCDiag (n + 2) γ) :
    ∀ y ∈ (cupR n i : NCDiag n (n + 2) →₀ ℤ[T;T⁻¹]).support, nloops x.1 y.1 ≤ 1 := by
  intro y hy
  unfold cupR at hy; split_ifs at hy with h
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]
    exact nloops_cupP_right_le_one n i h x.1
  · simp at hy

theorem capR_loops {α : ℕ} (n i : ℕ) (y : NCDiag α (n + 2)) :
    ∀ x ∈ (capR n i : NCDiag (n + 2) n →₀ ℤ[T;T⁻¹]).support, nloops x.1 y.1 ≤ 1 := by
  intro x hx
  unfold capR at hx; split_ifs at hx with h
  · rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hx)]
    exact nloops_capP_le_one n i h y.1
  · simp at hx

/-- Any diagram stacked on top of the support of `eR` closes at most one loop. -/
theorem eR_loops (d : ℤ[T;T⁻¹]) (N i : ℕ) (x : NCDiag N N) :
    ∀ y ∈ (eR d N i).support, nloops x.1 y.1 ≤ 1 := by
  intro y hy
  match N, x, y, hy with
  | 0, _, _, hy => simp [eR] at hy
  | 1, _, _, hy => simp [eR] at hy
  | n + 2, x, y, hy =>
    simp only [eR] at hy
    split_ifs at hy with h
    · rw [cupR, dif_pos (by omega), capR, dif_pos (by omega), compR_single] at hy
      rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hy)]
      exact nloops_eP_right_le_one n (i - 1) (by omega) x.1
    · simp at hy

/-- Each coefficient's ℓ¹ norm is at most the mass. -/
theorem l1_le_nrm {n m : ℕ} (X : NCDiag n m →₀ ℤ[T;T⁻¹]) (z : NCDiag n m) : l1 (X z) ≤ nrm X := by
  by_cases hz : z ∈ X.support
  · exact Finset.single_le_sum (f := fun z => l1 (X z)) (fun _ _ => Nat.zero_le _) hz
  · rw [Finsupp.notMem_support_iff.mp hz]; exact Nat.zero_le _

end JonesRec.Recon

#print axioms JonesRec.Recon.nloops_eP_right_le_one
#print axioms JonesRec.Recon.compR_assoc
#print axioms JonesRec.Recon.compR_one_right
#print axioms JonesRec.Recon.bd_compR
#print axioms JonesRec.Recon.Bd.smul
#print axioms JonesRec.Recon.bd_wrR
#print axioms JonesRec.Recon.eR_loops
#print axioms JonesRec.Recon.l1_le_nrm
