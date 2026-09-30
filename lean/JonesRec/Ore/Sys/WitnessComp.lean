import JonesRec.Ore.Sys.Witness
import JonesRec.Ore.DCurvGlue

/-!
# The system route: the kernel-computable rank witness (M7's data layer)

`Sys/Witness.lean` proves C's Lemma 9 for MINCERT's witness matrix `witnessM` (`𝕄 = ∑_{j ≤ d+1} e_j s_j
(D(x_j)/D(x₀)) Λᵏ T_j`), a noncomputable `Matrix (Incr k n) (Incr k n) K`: its index type enumerates all `nᵏ`
functions (`12¹¹` at `k = 11`) and its entries are determinants.  This file computes the same matrix as a list
matrix that the kernel can evaluate (`decide +kernel`) and proves it equal to `𝕄` after re-indexing; the certificate
of nonsingularity is a list matrix `B` with `𝕄 B = 1`, checked on lists.

* **List matrices** (`lget`, `toMat`, `Shape`, `mulL` with zero-skipping row combinations, `addL`, `smulL`, `idL`,
  `zeroL`) and their matrix meaning (`toMat_mulL`, …); **`det_toMat_ne_zero_of_mulL`**.
* **Coefficient lists** (`polyL`, `ptsL` = the points `x₀ gʲ` by repeated multiplication, `mulLin`, `orbEL` =
  the coefficients of `∏_{i ≤ d} (X - gⁱ)`, `coeff_orbE_eq`).
* **The `k`-subsets** `subsL k n = (sublistsLen k (range n)).reverse` (increasing lists, MINCERT's lexicographic
  order) and **`incrEquiv k n : Fin (subsL k n).length ≃ Incr k n`** (`toL_incrEquiv`): the kernel never enumerates
  `Incr k n`.
* **The sparse compound**: `wedgeEntryL`, the entries of `Λᵏ` of a companion matrix on index lists
  (**`det_shiftMat_eq_wedgeEntryL`**, from `Sys/Wedge.lean`'s `det_shiftMat_submatrix_of_lt/last`), `compL`.
* **`witnessML`**: `𝕄` by one accumulation loop (`witLoop`: `V ← Λᵏ C(x_j) V`, `s ← s den(x_j)/num(x_j)`), from
  evaluation functions of `r_l`, `num`, `den`, `D` and a field inverse; **`toMat_witnessML`** (`witnessML` is
  `witnessM` re-indexed by `incrEquiv`, via `wedgeMat_mul`) and **`det_witnessM_ne_zero_of_mulL`** (the hypothesis
  `hM` of `no_solution_of_witness` from `𝕄 B = 1` on lists).
* Over `𝔽_p`: `powAux` (binary powers), **`invZ`** (`a ↦ a^(p-2)`, `invZ_eq_inv` for `2 < p < 2⁶⁴`),
  `forall_pts`, `pow_inj_of_ptsL` (the hypothesis `hg` of the witness from the list `g, g², …, g^d`).

Kernel cost: one step of the loop costs `O(m² k)` for the compound entries plus `O(m · (n - k + 1) · m)` for the
product (rows of `Λᵏ C` have at most `n - k + 1` nonzero entries; zero coefficients are skipped), so `𝕄` costs
`O(d m² (k + n))` and the check `𝕄 B = 1` costs `O(m³)`, with `m = C(n, k)`.
-/

namespace JonesRec.Ore.Sys

open Polynomial Matrix JonesRec.Ore

/-! ## List matrices -/

section ListMat

variable {R : Type*} [CommRing R]

/-- The entry `(i, j)` of a list matrix (`0` outside). -/
def lget (A : List (List R)) (i j : ℕ) : R := (A.getD i []).getD j 0

/-- The `m × m` matrix of a list matrix. -/
def toMat (m : ℕ) (A : List (List R)) : Matrix (Fin m) (Fin m) R := Matrix.of fun i j => lget A i j

/-- `m` rows, each of length `m`. -/
def Shape (m : ℕ) (A : List (List R)) : Prop := A.length = m ∧ ∀ row ∈ A, row.length = m

/-- Entrywise sum of two vectors (truncated to the shorter). -/
def vadd : List R → List R → List R
  | a :: u, b :: v => (a + b) :: vadd u v
  | _, _ => []

/-- A scalar multiple of a vector. -/
def vsmul (a : R) (v : List R) : List R := v.map (a * ·)

lemma length_vadd : ∀ u v : List R, (vadd u v).length = min u.length v.length
  | [], _ => by simp [vadd]
  | _ :: _, [] => by simp [vadd]
  | a :: u, b :: v => by simp [vadd, length_vadd u v, Nat.succ_min_succ]

lemma getD_vadd : ∀ (u v : List R), u.length = v.length → ∀ j, (vadd u v).getD j 0 = u.getD j 0 + v.getD j 0
  | [], [], _, j => by simp [vadd]
  | a :: u, b :: v, h, j => by
    cases j with
    | zero => simp [vadd]
    | succ j => simp only [vadd, List.getD_cons_succ]; exact getD_vadd u v (by simpa using h) j
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h

lemma getD_vsmul (a : R) (v : List R) (j : ℕ) : (vsmul a v).getD j 0 = a * v.getD j 0 := by
  rw [vsmul]
  by_cases hj : j < v.length
  · rw [List.getD_eq_getElem _ _ (by simpa using hj), List.getD_eq_getElem _ _ hj, List.getElem_map]
  · rw [List.getD_eq_default _ _ (by simpa using hj), List.getD_eq_default _ _ (by omega), mul_zero]

/-- The sum of two list matrices. -/
def addL (A B : List (List R)) : List (List R) := List.zipWith vadd A B

/-- A scalar multiple of a list matrix. -/
def smulL (a : R) (A : List (List R)) : List (List R) := A.map (vsmul a)

/-- The identity. -/
def idL (m : ℕ) : List (List R) := (List.range m).map fun i => (List.range m).map fun j => if i = j then 1 else 0

/-- The zero matrix. -/
def zeroL (m : ℕ) : List (List R) := List.replicate m (List.replicate m 0)

lemma getD_map_of_lt {α β : Type*} (f : α → β) (l : List α) (d : β) (d' : α) {i : ℕ} (hi : i < l.length) :
    (l.map f).getD i d = f (l.getD i d') := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getD_eq_getElem _ _ hi]

lemma getD_range_map {α : Type*} (f : ℕ → α) (d : α) {m i : ℕ} (hi : i < m) :
    ((List.range m).map f).getD i d = f i := by
  rw [List.getD_eq_getElem _ _ (by simpa using hi), List.getElem_map, List.getElem_range]

lemma getD_zipWith_vadd {A B : List (List R)} {i : ℕ} (hA : i < A.length) (hB : i < B.length) :
    (addL A B).getD i [] = vadd (A.getD i []) (B.getD i []) := by
  rw [addL, List.getD_eq_getElem _ _ (by rw [List.length_zipWith]; omega), List.getElem_zipWith,
    List.getD_eq_getElem _ _ hA, List.getD_eq_getElem _ _ hB]

lemma shape_addL {m : ℕ} {A B : List (List R)} (hA : Shape m A) (hB : Shape m B) : Shape m (addL A B) := by
  refine ⟨by rw [addL, List.length_zipWith, hA.1, hB.1, min_self], fun row hrow => ?_⟩
  obtain ⟨i, hi, hrow⟩ := List.getElem_of_mem hrow
  have hi' : i < A.length ∧ i < B.length := by
    simp only [addL, List.length_zipWith] at hi; omega
  have e := getD_zipWith_vadd hi'.1 hi'.2
  rw [List.getD_eq_getElem _ _ hi, hrow] at e
  rw [e, length_vadd, List.getD_eq_getElem _ _ hi'.1, List.getD_eq_getElem _ _ hi'.2,
    hA.2 _ (List.getElem_mem _), hB.2 _ (List.getElem_mem _), min_self]

lemma toMat_addL {m : ℕ} {A B : List (List R)} (hA : Shape m A) (hB : Shape m B) :
    toMat m (addL A B) = toMat m A + toMat m B := by
  ext i j
  have hiA : (i : ℕ) < A.length := by rw [hA.1]; exact i.isLt
  have hiB : (i : ℕ) < B.length := by rw [hB.1]; exact i.isLt
  have hrA : A.getD i [] ∈ A := by rw [List.getD_eq_getElem _ _ hiA]; exact List.getElem_mem _
  have hrB : B.getD i [] ∈ B := by rw [List.getD_eq_getElem _ _ hiB]; exact List.getElem_mem _
  rw [Matrix.add_apply, toMat, toMat, toMat, of_apply, of_apply, of_apply, lget, lget, lget, getD_zipWith_vadd hiA hiB,
    getD_vadd _ _ (by rw [hA.2 _ hrA, hB.2 _ hrB])]

lemma shape_smulL {m : ℕ} {A : List (List R)} (a : R) (hA : Shape m A) : Shape m (smulL a A) := by
  refine ⟨by rw [smulL, List.length_map, hA.1], fun row hrow => ?_⟩
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hrow
  rw [vsmul, List.length_map, hA.2 r hr]

lemma toMat_smulL {m : ℕ} {A : List (List R)} (a : R) (hA : Shape m A) :
    toMat m (smulL a A) = a • toMat m A := by
  ext i j
  have hi : (i : ℕ) < A.length := by rw [hA.1]; exact i.isLt
  rw [Matrix.smul_apply, toMat, toMat, of_apply, of_apply, lget, lget, smulL, getD_map_of_lt _ _ _ [] hi, getD_vsmul,
    smul_eq_mul]

lemma shape_idL (m : ℕ) : Shape m (idL m : List (List R)) := by
  refine ⟨by rw [idL, List.length_map, List.length_range], fun row hrow => ?_⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hrow
  rw [List.length_map, List.length_range]

lemma toMat_idL (m : ℕ) : toMat m (idL m : List (List R)) = 1 := by
  ext i j
  rw [toMat, of_apply, lget, idL, getD_range_map _ _ i.isLt, getD_range_map _ _ j.isLt, Matrix.one_apply]
  simp only [Fin.val_inj]

lemma shape_zeroL (m : ℕ) : Shape m (zeroL m : List (List R)) := by
  refine ⟨by rw [zeroL, List.length_replicate], fun row hrow => ?_⟩
  rw [zeroL] at hrow
  rw [List.eq_of_mem_replicate hrow, List.length_replicate]

lemma toMat_zeroL (m : ℕ) : toMat m (zeroL m : List (List R)) = 0 := by
  ext i j
  simp [toMat, lget, zeroL, List.getD_eq_getElem?_getD]

variable [DecidableEq R]

/-- `acc + ∑_l row[l] • B[l]`, skipping zero coefficients (a row of a product). -/
def lincomb : List R → List (List R) → List R → List R
  | a :: as, b :: bs, acc => lincomb as bs (if a = 0 then acc else vadd acc (vsmul a b))
  | _, _, acc => acc

lemma length_lincomb : ∀ (row : List R) (B : List (List R)) (acc : List R), (∀ b ∈ B, b.length = acc.length) →
    (lincomb row B acc).length = acc.length
  | a :: as, b :: bs, acc, hB => by
    rw [lincomb, length_lincomb as bs _ ?_]
    · split_ifs
      · rfl
      · rw [length_vadd, vsmul, List.length_map, hB b List.mem_cons_self, min_self]
    · intro b' hb'
      rw [hB b' (List.mem_cons_of_mem _ hb')]
      split_ifs
      · rfl
      · rw [length_vadd, vsmul, List.length_map, hB b List.mem_cons_self, min_self]
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl

lemma getD_lincomb : ∀ (row : List R) (B : List (List R)) (acc : List R), (∀ b ∈ B, b.length = acc.length) →
    row.length = B.length → ∀ j, (lincomb row B acc).getD j 0 =
      acc.getD j 0 + ∑ l ∈ Finset.range row.length, row.getD l 0 * (B.getD l []).getD j 0
  | [], _, acc, _, _, j => by simp [lincomb]
  | a :: as, b :: bs, acc, hB, hlen, j => by
    have hb : b.length = acc.length := hB b List.mem_cons_self
    set acc' := (if a = 0 then acc else vadd acc (vsmul a b)) with hacc'
    have hlen' : acc'.length = acc.length := by
      rw [hacc']; split_ifs
      · rfl
      · rw [length_vadd, vsmul, List.length_map, hb, min_self]
    have hacc : acc'.getD j 0 = acc.getD j 0 + a * b.getD j 0 := by
      rw [hacc']; split_ifs with ha
      · rw [ha, zero_mul, add_zero]
      · rw [getD_vadd _ _ (by rw [vsmul, List.length_map, hb]), getD_vsmul]
    rw [lincomb, getD_lincomb as bs acc' (fun b' hb' => by rw [hB b' (List.mem_cons_of_mem _ hb'), hlen'])
      (by simpa using hlen) j, hacc, List.length_cons, Finset.sum_range_succ']
    simp only [List.getD_cons_succ, List.getD_cons_zero]
    ring
  | _ :: _, [], _, _, hlen, _ => by simp at hlen

/-- The product of two list matrices (rows of `A` combine the rows of `B`). -/
def mulL (m : ℕ) (A B : List (List R)) : List (List R) := A.map fun row => lincomb row B (List.replicate m 0)

lemma shape_mulL {m : ℕ} {A B : List (List R)} (hA : Shape m A) (hB : Shape m B) : Shape m (mulL m A B) := by
  refine ⟨by rw [mulL, List.length_map, hA.1], fun row hrow => ?_⟩
  obtain ⟨r, -, rfl⟩ := List.mem_map.1 hrow
  rw [length_lincomb _ _ _ fun b hb => by rw [hB.2 b hb, List.length_replicate], List.length_replicate]

lemma toMat_mulL {m : ℕ} {A B : List (List R)} (hA : Shape m A) (hB : Shape m B) :
    toMat m (mulL m A B) = toMat m A * toMat m B := by
  ext i j
  have hi : (i : ℕ) < A.length := by rw [hA.1]; exact i.isLt
  have hrow : A.getD i [] ∈ A := by rw [List.getD_eq_getElem _ _ hi]; exact List.getElem_mem hi
  rw [toMat, of_apply, lget, mulL, getD_map_of_lt _ _ _ [] hi,
    getD_lincomb _ _ _ (fun b hb => by rw [hB.2 b hb, List.length_replicate]) (by rw [hA.2 _ hrow, hB.1]),
    hA.2 _ hrow, mul_apply, ← Fin.sum_univ_eq_sum_range]
  have h0 : (List.replicate m (0 : R)).getD j 0 = 0 := by
    rw [List.getD_eq_getElem?_getD]; simp
  rw [h0, zero_add]
  rfl

/-- **A list certificate of invertibility**: `A B = 1` as list matrices gives `det (toMat A) ≠ 0`. -/
theorem det_toMat_ne_zero_of_mulL {K : Type*} [Field K] [DecidableEq K] {m : ℕ} {A B : List (List K)}
    (hA : Shape m A) (hB : Shape m B) (h : mulL m A B = idL m) : (toMat m A).det ≠ 0 := by
  apply det_ne_zero_of_mul_eq_one (B := toMat m B)
  rw [← toMat_mulL hA hB, h, toMat_idL]

end ListMat

/-! ## Coefficient lists: `∏ (X - gⁱ)` and the orbit points -/

lemma prod_range_map_list {M : Type*} [CommMonoid M] (G : ℕ → M) :
    ∀ N : ℕ, ((List.range N).map G).prod = ∏ i ∈ Finset.range N, G i
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.prod_append, prod_range_map_list G N, Finset.prod_range_succ]
    simp

lemma sum_range_map_list {M : Type*} [AddCommMonoid M] (G : ℕ → M) :
    ∀ N : ℕ, ((List.range N).map G).sum = ∑ i ∈ Finset.range N, G i
  | 0 => by simp
  | N + 1 => by
    rw [List.range_succ, List.map_append, List.sum_append, sum_range_map_list G N, Finset.sum_range_succ]
    simp

section ListPolyK

variable {R : Type*} [CommRing R]

/-- The polynomial with coefficient list `l` (constant term first), over any commutative ring. -/
noncomputable def polyL : List R → R[X]
  | [] => 0
  | c :: l => C c + X * polyL l

lemma coeff_polyL (l : List R) (i : ℕ) : (polyL l).coeff i = l.getD i 0 := by
  induction l generalizing i with
  | nil => simp [polyL]
  | cons c l ih =>
    cases i with
    | zero => rw [polyL, coeff_add, coeff_C_zero, coeff_X_mul_zero, add_zero]; rfl
    | succ i => rw [polyL, coeff_add, coeff_C_succ, Polynomial.coeff_X_mul, ih, zero_add]; rfl

/-- `x, x g, …, x g^{N-1}` (computed by repeated multiplication). -/
def ptsL (g : R) : R → ℕ → List R
  | _, 0 => []
  | x, N + 1 => x :: ptsL g (x * g) N

lemma ptsL_eq (g : R) : ∀ (x : R) (N : ℕ), ptsL g x N = (List.range N).map fun i => x * g ^ i
  | x, 0 => rfl
  | x, N + 1 => by
    rw [ptsL, ptsL_eq g (x * g) N, List.range_succ_eq_map, List.map_cons, List.map_map, pow_zero, mul_one]
    congr 1
    refine List.map_congr_left fun i _ => ?_
    simp only [Function.comp_apply, pow_succ']
    ring

lemma getD_ptsL (g x : R) {N j : ℕ} (hj : j < N) : (ptsL g x N).getD j 0 = x * g ^ j := by
  rw [ptsL_eq, getD_range_map _ _ hj]

lemma mem_ptsL {g x y : R} {N : ℕ} : y ∈ ptsL g x N ↔ ∃ j < N, y = x * g ^ j := by
  rw [ptsL_eq, List.mem_map]
  constructor
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, List.mem_range.1 hj, rfl⟩
  · rintro ⟨j, hj, rfl⟩; exact ⟨j, List.mem_range.2 hj, rfl⟩

/-- `(prev :: l) - c · l`, entrywise (the coefficients of `polyL (prev :: l)`-shifted times `X - c`). -/
def mulLinAux (c : R) : R → List R → List R
  | p, [] => [p]
  | p, a :: l => (p - c * a) :: mulLinAux c a l

/-- The coefficient list of `polyL l * (X - C c)`. -/
def mulLin (c : R) (l : List R) : List R := mulLinAux c 0 l

lemma getD_mulLinAux (c : R) : ∀ (p : R) (l : List R) (i : ℕ),
    (mulLinAux c p l).getD i 0 = (p :: l).getD i 0 - c * l.getD i 0
  | p, [], i => by cases i <;> simp [mulLinAux]
  | p, a :: l, 0 => by simp [mulLinAux]
  | p, a :: l, i + 1 => by rw [mulLinAux, List.getD_cons_succ, getD_mulLinAux c a l i]; rfl

lemma polyL_mulLin (c : R) (l : List R) : polyL (mulLin c l) = polyL l * (X - C c) := by
  ext i
  rw [coeff_polyL, mulLin, getD_mulLinAux, mul_sub, coeff_sub, coeff_mul_C, coeff_polyL]
  cases i with
  | zero => simp [mul_comm]
  | succ i => rw [coeff_mul_X, coeff_polyL, List.getD_cons_succ, mul_comm]

lemma polyL_foldl_mulLin : ∀ (L acc : List R),
    polyL (L.foldl (fun acc c => mulLin c acc) acc) = polyL acc * (L.map fun c => X - C c).prod
  | [], acc => by simp
  | c :: L, acc => by
    rw [List.foldl_cons, polyL_foldl_mulLin L, polyL_mulLin, List.map_cons, List.prod_cons, mul_assoc]

/-- The coefficient list of `orbE g d = ∏_{i ≤ d} (X - gⁱ)`. -/
def orbEL (g : R) (d : ℕ) : List R := (ptsL g 1 (d + 1)).foldl (fun acc c => mulLin c acc) [1]

lemma coeff_orbE_eq {K : Type*} [Field K] (g : K) (d j : ℕ) : (orbE g d).coeff j = (orbEL g d).getD j 0 := by
  rw [← coeff_polyL, orbEL, polyL_foldl_mulLin, ptsL_eq, List.map_map, prod_range_map_list, orbE]
  simp [polyL]

end ListPolyK

/-! ## The `k`-subsets as lists, and their equivalence with `Incr k n` -/

section Subsets

/-- **The `k`-subsets of `{0, …, n-1}`**, as increasing lists (MINCERT's lexicographic order). -/
def subsL (k n : ℕ) : List (List ℕ) := (List.sublistsLen k (List.range n)).reverse

/-- An increasing tuple as a list. -/
def toL {k n : ℕ} (I : Incr k n) : List ℕ := List.ofFn fun a => (I.1 a : ℕ)

variable {k n : ℕ}

lemma toL_injective : Function.Injective (toL : Incr k n → List ℕ) := by
  intro I J h
  apply Subtype.ext
  funext a
  exact Fin.ext (congrFun (List.ofFn_injective h) a)

lemma length_toL (I : Incr k n) : (toL I).length = k := List.length_ofFn

lemma getD_toL (I : Incr k n) (a : Fin k) : (toL I).getD a 0 = I.1 a := by
  rw [toL, List.getD_eq_getElem _ _ (by simp), List.getElem_ofFn]

lemma toL_mem_subsL (I : Incr k n) : toL I ∈ subsL k n := by
  rw [subsL, List.mem_reverse, List.mem_sublistsLen]
  refine ⟨List.sublist_of_subperm_of_pairwise (r := (· < ·)) (List.subperm_of_subset ?_ ?_) ?_
    List.pairwise_lt_range, length_toL I⟩
  · exact (List.pairwise_ofFn.2 fun a b hab => show (I.1 a : ℕ) < I.1 b from I.2 hab).nodup
  · intro x hx
    obtain ⟨a, rfl⟩ := List.mem_ofFn.1 hx
    exact List.mem_range.2 (I.1 a).isLt
  · exact List.pairwise_ofFn.2 fun a b hab => show (I.1 a : ℕ) < I.1 b from I.2 hab

lemma exists_toL_eq {s : List ℕ} (hs : s ∈ subsL k n) : ∃ I : Incr k n, toL I = s := by
  rw [subsL, List.mem_reverse, List.mem_sublistsLen] at hs
  obtain ⟨hsub, hlen⟩ := hs
  have hpw : s.Pairwise (· < ·) := List.pairwise_lt_range.sublist hsub
  have hlt : ∀ x ∈ s, x < n := fun x hx => List.mem_range.1 (hsub.subset hx)
  refine ⟨⟨fun a => ⟨s[(a : ℕ)]'(by omega), hlt _ (List.getElem_mem _)⟩, fun a b hab => ?_⟩, ?_⟩
  · exact List.pairwise_iff_getElem.1 hpw _ _ (by omega) (by omega) hab
  · apply List.ext_getElem (by rw [length_toL, hlen])
    intro i h1 h2
    simp [toL]

lemma nodup_subsL : (subsL k n).Nodup := List.nodup_reverse.2 (List.nodup_sublistsLen k List.nodup_range)

/-- The position of an increasing tuple in `subsL`. -/
def posOf (I : Incr k n) : Fin (subsL k n).length :=
  ⟨(subsL k n).idxOf (toL I), List.idxOf_lt_length_iff.2 (toL_mem_subsL I)⟩

lemma posOf_bijective : Function.Bijective (posOf : Incr k n → Fin (subsL k n).length) := by
  refine ⟨fun I J h => toL_injective ?_, fun i => ?_⟩
  · have := congrArg Fin.val h
    simp only [posOf] at this
    exact (List.idxOf_inj (toL_mem_subsL I)).1 this
  · obtain ⟨I, hI⟩ := exists_toL_eq (List.get_mem (subsL k n) i)
    exact ⟨I, Fin.ext (by simp only [posOf, hI]; exact List.get_idxOf nodup_subsL i)⟩

/-- **The enumeration** `Fin (subsL k n).length ≃ Incr k n` (the inverse of the position map). -/
noncomputable def incrEquiv (k n : ℕ) : Fin (subsL k n).length ≃ Incr k n :=
  (Equiv.ofBijective _ posOf_bijective).symm

lemma toL_incrEquiv (i : Fin (subsL k n).length) : toL (incrEquiv k n i) = (subsL k n).get i := by
  set I := incrEquiv k n i with hI
  have h : posOf I = i := (Equiv.ofBijective _ posOf_bijective).apply_symm_apply i
  rw [← h, posOf]
  exact (List.idxOf_get _).symm

end Subsets

/-! ## The entries of `Λᵏ C` for a companion matrix, on index lists (the sparse compound) -/

section Compound

variable {R : Type*} [CommRing R]

/-- `(Λᵏ C)_{I,J}`, `k = k' + 1`, for the companion `shiftMat ℓ` (rows `e_{i+1}`, last row `ℓ`), on increasing
index lists: `[J = I + 1]` if `n - 1 ∉ I`; else `∑_b (-1)^(k'+b) ℓ_{J_b} [J ∖ J_b = (I ∖ {n-1}) + 1]`
(`det_shiftMat_submatrix_of_lt`, `det_shiftMat_submatrix_of_last`). -/
def wedgeEntryL (k' n : ℕ) (ℓ : ℕ → R) (I J : List ℕ) : R :=
  if I.getD k' 0 + 1 = n then
    ((List.range (k' + 1)).map fun b =>
      (-1) ^ (k' + b) * ℓ (J.getD b 0) * (if J.eraseIdx b = I.dropLast.map (· + 1) then 1 else 0)).sum
  else if J = I.map (· + 1) then 1 else 0

lemma ofFn_eraseIdx {α : Type*} {k' : ℕ} (f : Fin (k' + 1) → α) (b : Fin (k' + 1)) :
    (List.ofFn f).eraseIdx b = List.ofFn (f ∘ b.succAbove) := by
  apply List.ext_getElem
  · rw [List.length_eraseIdx_of_lt (by rw [List.length_ofFn]; exact b.isLt), List.length_ofFn, List.length_ofFn]
    rfl
  · intro i h1 h2
    rw [List.getElem_eraseIdx, List.getElem_ofFn]
    simp only [List.getElem_ofFn, Function.comp_apply]
    split_ifs with h
    · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; rfl
    · have := b.isLt
      rw [Fin.succAbove_of_le_castSucc _ _ (by simp [Fin.le_def]; omega)]; rfl

lemma ofFn_dropLast {α : Type*} {k' : ℕ} (f : Fin (k' + 1) → α) :
    (List.ofFn f).dropLast = List.ofFn (f ∘ Fin.castSucc) := by
  rw [List.ofFn_succ', List.concat_eq_append, List.dropLast_concat]; rfl

/-- **The sparse compound is the compound**: `det (shiftMat ℓ)_{I,J} = wedgeEntryL ℓ (toL I) (toL J)`. -/
theorem det_shiftMat_eq_wedgeEntryL {k' n : ℕ} (ℓ : ℕ → R) (I J : Incr (k' + 1) n) :
    ((shiftMat (fun j : Fin n => ℓ j)).submatrix I.1 J.1).det = wedgeEntryL k' n ℓ (toL I) (toL J) := by
  classical
  have hlast : (toL I).getD k' 0 = I.1 (Fin.last k') := getD_toL I (Fin.last k')
  rw [wedgeEntryL, hlast]
  by_cases hI : (I.1 (Fin.last k') : ℕ) + 1 = n
  · rw [if_pos hI, det_shiftMat_submatrix_of_last _ I J hI, sum_range_map_list, ← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [getD_toL J b]
    congr 1
    rw [toL, toL, ofFn_eraseIdx, ofFn_dropLast, List.map_ofFn]
    apply if_congr _ rfl rfl
    rw [List.ofFn_inj, funext_iff]
    simp only [Function.comp_apply]
  · have hlt : ∀ a, (I.1 a : ℕ) + 1 < n := by
      intro a
      have h1 : I.1 a ≤ I.1 (Fin.last k') := I.2.monotone (Fin.le_last a)
      have h2 := (I.1 (Fin.last k')).isLt
      rw [Fin.le_def] at h1
      omega
    rw [if_neg hI, det_shiftMat_submatrix_of_lt _ I J hlt]
    apply if_congr _ rfl rfl
    rw [toL, toL, List.map_ofFn, List.ofFn_inj, funext_iff]
    rfl

end Compound

/-! ## The computable witness matrix -/

section Witness

variable {K : Type*} [CommRing K] [DecidableEq K]

/-- `Λᵏ` of the companion `shiftMat ℓ` (`k = k' + 1`) as a list matrix over the index list `L`. -/
def compL (k' n : ℕ) (L : List (List ℕ)) (ℓ : ℕ → K) : List (List K) :=
  L.map fun I => L.map fun J => wedgeEntryL k' n ℓ I J

omit [DecidableEq K] in
lemma shape_compL (k' n : ℕ) (L : List (List ℕ)) (ℓ : ℕ → K) : Shape L.length (compL k' n L ℓ) := by
  refine ⟨by rw [compL, List.length_map], fun row hrow => ?_⟩
  obtain ⟨I, -, rfl⟩ := List.mem_map.1 hrow
  rw [List.length_map]

omit [DecidableEq K] in
lemma toMat_compL (k' n : ℕ) (ℓ : ℕ → K) :
    toMat (subsL (k' + 1) n).length (compL k' n (subsL (k' + 1) n) ℓ) =
      (wedgeMat (shiftMat fun j : Fin n => ℓ j) (k' + 1)).submatrix (incrEquiv (k' + 1) n)
        (incrEquiv (k' + 1) n) := by
  ext i j
  rw [toMat, of_apply, lget, compL, getD_map_of_lt _ _ _ [] i.isLt, getD_map_of_lt _ _ _ [] j.isLt,
    submatrix_apply, wedgeMat_apply, det_shiftMat_eq_wedgeEntryL, toL_incrEquiv, toL_incrEquiv,
    List.getD_eq_getElem _ _ i.isLt, List.getD_eq_getElem _ _ j.isLt]
  rfl

/-- The last row `ℓ_l = -r_l(x)/r_n(x)` (`l < n`) of the row companion at `x`, as a list (computed once per point:
the kernel then shares its entries between the entries of `Λᵏ C(x)`). -/
def lvec (n : ℕ) (rv : ℕ → K → K) (iv : K → K) (x : K) : List K :=
  (List.range n).map fun l => -(rv l x * iv (rv n x))

/-- **The accumulation loop** of the witness: at step `j` (point `x = x₀ gʲ`, `s = s_j`, `V = Λᵏ T_j`) it adds
`e_j s_j (D(x_j) / D(x₀)) V` to `acc` and moves to `V ← Λᵏ C(x_j) V`, `s ← s · den(x_j) / num(x_j)`. -/
def witLoop (k' n : ℕ) (L : List (List ℕ)) (rv : ℕ → K → K) (numv denv Dv iv : K → K) (g D0i : K)
    (eL : List K) : ℕ → ℕ → K → K → List (List K) → List (List K) → List (List K)
  | 0, _, _, _, _, acc => acc
  | fuel + 1, j, x, s, V, acc =>
    witLoop k' n L rv numv denv Dv iv g D0i eL fuel (j + 1) (x * g) (s * (denv x * iv (numv x)))
      (mulL L.length (compL k' n L fun l => (lvec n rv iv x).getD l 0) V)
      (addL acc (smulL (eL.getD j 0 * s * (Dv x * D0i)) V))

/-- **The computable witness matrix** `𝕄` (MINCERT_FORMAT.md §5.4) over the index list `subsL (k' + 1) n`, from
evaluation functions `rv l y = r_l(y)`, `numv`, `denv`, `Dv` and a field inverse `iv`. -/
def witnessML (k' n : ℕ) (rv : ℕ → K → K) (numv denv Dv iv : K → K) (g x₀ : K) (d : ℕ) : List (List K) :=
  witLoop k' n (subsL (k' + 1) n) rv numv denv Dv iv g (iv (Dv x₀)) (orbEL g d) (d + 2) 0 x₀ 1
    (idL (subsL (k' + 1) n).length) (zeroL (subsL (k' + 1) n).length)

end Witness

section WitnessField

variable {K : Type*} [Field K] [DecidableEq K]

variable {k' n : ℕ} {rv : ℕ → K → K} {numv denv Dv iv : K → K} {g x₀ : K} {d : ℕ}
  {r : ℕ → K[X]} {num den D : K[X]}

/-- The `j`-th term of `witnessM`. -/
private noncomputable abbrev wTerm (r : ℕ → K[X]) (n k : ℕ) (num den D : K[X]) (g x₀ : K) (d j : ℕ) :
    Matrix (Incr k n) (Incr k n) K :=
  ((orbE g d).coeff j * orbS num den g x₀ j * (D.eval (x₀ * g ^ j) / D.eval x₀)) • wedgeMat (orbT r n g x₀ j) k

lemma witLoop_spec (hiv : ∀ a, iv a = a⁻¹) (hrv : ∀ l y, rv l y = (r l).eval y)
    (hnum : ∀ y, numv y = num.eval y) (hden : ∀ y, denv y = den.eval y) (hDv : ∀ y, Dv y = D.eval y) :
    ∀ (fuel j : ℕ) (x s : K) (V acc : List (List K)), x = x₀ * g ^ j → s = orbS num den g x₀ j →
      Shape (subsL (k' + 1) n).length V →
      toMat _ V = (wedgeMat (orbT r n g x₀ j) (k' + 1)).submatrix (incrEquiv _ _) (incrEquiv _ _) →
      Shape (subsL (k' + 1) n).length acc →
      toMat _ acc = (∑ i ∈ Finset.range j, wTerm r n (k' + 1) num den D g x₀ d i).submatrix
        (incrEquiv _ _) (incrEquiv _ _) →
      Shape (subsL (k' + 1) n).length
          (witLoop k' n (subsL (k' + 1) n) rv numv denv Dv iv g (iv (Dv x₀)) (orbEL g d) fuel j x s V acc) ∧
        toMat _ (witLoop k' n (subsL (k' + 1) n) rv numv denv Dv iv g (iv (Dv x₀)) (orbEL g d) fuel j x s V acc) =
          (∑ i ∈ Finset.range (j + fuel), wTerm r n (k' + 1) num den D g x₀ d i).submatrix
            (incrEquiv _ _) (incrEquiv _ _)
  | 0, j, x, s, V, acc, _, _, _, _, hacc, hacc' => ⟨hacc, hacc'⟩
  | fuel + 1, j, x, s, V, acc, hx, hs, hV, hV', hacc, hacc' => by
    rw [witLoop]
    have hW := shape_compL (K := K) k' n (subsL (k' + 1) n) fun l => (lvec n rv iv x).getD l 0
    have hc : (orbEL g d).getD j 0 * s * (Dv x * iv (Dv x₀)) =
        (orbE g d).coeff j * orbS num den g x₀ j * (D.eval (x₀ * g ^ j) / D.eval x₀) := by
      rw [coeff_orbE_eq, hs, hDv, hDv, hiv, hx, div_eq_mul_inv]
    have h := witLoop_spec hiv hrv hnum hden hDv fuel (j + 1) (x * g) (s * (denv x * iv (numv x)))
      (mulL (subsL (k' + 1) n).length (compL k' n (subsL (k' + 1) n) fun l => (lvec n rv iv x).getD l 0) V)
      (addL acc (smulL ((orbEL g d).getD j 0 * s * (Dv x * iv (Dv x₀))) V))
      (by rw [hx, pow_succ, mul_assoc]) ?_ (shape_mulL hW hV) ?_ (shape_addL hacc (shape_smulL _ hV)) ?_
    · rw [show j + 1 + fuel = j + (fuel + 1) by ring] at h
      exact h
    · rw [hs, orbS, hden, hnum, hiv, hx, div_eq_mul_inv]
    · have hrow : rowComp (fun l => (r l).eval x) n = shiftMat fun j : Fin n => (lvec n rv iv x).getD j 0 := by
        rw [rowComp_eq_shiftMat]
        exact congrArg shiftMat (funext fun l => by
          rw [lvec, getD_range_map _ _ l.isLt]; simp only [hrv, hiv, div_eq_mul_inv])
      rw [toMat_mulL hW hV, hV', toMat_compL, submatrix_mul_equiv, ← wedgeMat_mul, orbT, ← hx, hrow]
    · rw [toMat_addL hacc (shape_smulL _ hV), toMat_smulL _ hV, hacc', hV', hc, Finset.sum_range_succ]
      rfl

theorem shape_witnessML (hiv : ∀ a, iv a = a⁻¹) (hrv : ∀ l y, rv l y = (r l).eval y)
    (hnum : ∀ y, numv y = num.eval y) (hden : ∀ y, denv y = den.eval y) (hDv : ∀ y, Dv y = D.eval y) :
    Shape (subsL (k' + 1) n).length (witnessML k' n rv numv denv Dv iv g x₀ d) :=
  (witLoop_spec (k' := k') (n := n) (rv := rv) (numv := numv) (denv := denv) (Dv := Dv) (iv := iv) (g := g)
    (x₀ := x₀) (d := d) (r := r) (num := num) (den := den) (D := D) hiv hrv hnum hden hDv (d + 2) 0 x₀ 1 _ _
    (by simp) rfl (shape_idL _) (by rw [toMat_idL, orbT, wedgeMat_one, submatrix_one_equiv]) (shape_zeroL _)
    (by rw [toMat_zeroL, Finset.range_zero, Finset.sum_empty, submatrix_zero]; rfl)).1

/-- **The computable witness is MINCERT's `𝕄`**, re-indexed by `incrEquiv`. -/
theorem toMat_witnessML (hiv : ∀ a, iv a = a⁻¹) (hrv : ∀ l y, rv l y = (r l).eval y)
    (hnum : ∀ y, numv y = num.eval y) (hden : ∀ y, denv y = den.eval y) (hDv : ∀ y, Dv y = D.eval y) :
    toMat _ (witnessML k' n rv numv denv Dv iv g x₀ d) =
      (witnessM r n (k' + 1) num den D g x₀ d).submatrix (incrEquiv _ _) (incrEquiv _ _) := by
  have h := (witLoop_spec (k' := k') (n := n) (rv := rv) (numv := numv) (denv := denv) (Dv := Dv) (iv := iv)
    (g := g) (x₀ := x₀) (d := d) (r := r) (num := num) (den := den) (D := D) hiv hrv hnum hden hDv (d + 2) 0 x₀ 1
    _ _
    (by simp) rfl (shape_idL _) (by rw [toMat_idL, orbT, wedgeMat_one, submatrix_one_equiv]) (shape_zeroL _)
    (by rw [toMat_zeroL, Finset.range_zero, Finset.sum_empty, submatrix_zero]; rfl)).2
  rw [witnessML, h, zero_add, witnessM]

/-- **The witness certificate**: a list matrix `B` with `𝕄 B = 1` (checked on lists) makes `𝕄` nonsingular. -/
theorem det_witnessM_ne_zero_of_mulL (hiv : ∀ a, iv a = a⁻¹) (hrv : ∀ l y, rv l y = (r l).eval y)
    (hnum : ∀ y, numv y = num.eval y) (hden : ∀ y, denv y = den.eval y) (hDv : ∀ y, Dv y = D.eval y)
    (B : List (List K)) (hB : Shape (subsL (k' + 1) n).length B)
    (h : mulL (subsL (k' + 1) n).length (witnessML k' n rv numv denv Dv iv g x₀ d) B =
      idL (subsL (k' + 1) n).length) :
    (witnessM r n (k' + 1) num den D g x₀ d).det ≠ 0 := by
  have := det_toMat_ne_zero_of_mulL (shape_witnessML hiv hrv hnum hden hDv) hB h
  rwa [toMat_witnessML hiv hrv hnum hden hDv, det_submatrix_equiv_self] at this

end WitnessField

/-! ## Over `𝔽_p`: inverses by Fermat, and the pointwise checks -/

section ZModP

/-- `acc · bᵉ` by binary exponentiation with `fuel` bits (kernel-friendly). -/
def powAux {M : Type*} [Monoid M] : ℕ → M → ℕ → M → M
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc => powAux fuel (b * b) (e / 2) (if e % 2 = 1 then acc * b else acc)

lemma powAux_eq {M : Type*} [CommMonoid M] : ∀ (fuel : ℕ) (b : M) (e : ℕ) (acc : M), e < 2 ^ fuel →
    powAux fuel b e acc = acc * b ^ e
  | 0, b, e, acc, h => by
    rw [pow_zero] at h
    rw [powAux, show e = 0 by omega, pow_zero, mul_one]
  | fuel + 1, b, e, acc, h => by
    rw [powAux, powAux_eq fuel (b * b) (e / 2) _ (by rw [pow_succ] at h; omega)]
    have he : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    split_ifs with h2
    · have hb : b ^ e = (b * b) ^ (e / 2) * b := by
        conv_lhs => rw [he, h2, pow_add, pow_mul, pow_one, sq]
      rw [hb, mul_assoc, mul_comm b]
    · have h2' : e % 2 = 0 := by omega
      have hb : b ^ e = (b * b) ^ (e / 2) := by
        conv_lhs => rw [he, h2', add_zero, pow_mul, sq]
      rw [hb]

/-- The inverse in `ZMod p` by Fermat, `a ↦ a^(p-2)` (valid for primes `p > 2`, `p < 2⁶⁴`). -/
def invZ (p : ℕ) (a : ZMod p) : ZMod p := powAux 64 a (p - 2) 1

theorem invZ_eq_inv {p : ℕ} [Fact p.Prime] (hp : 2 < p) (hp64 : p < 2 ^ 64) (a : ZMod p) : invZ p a = a⁻¹ := by
  rw [invZ, powAux_eq 64 a (p - 2) 1 (by omega), one_mul]
  by_cases ha : a = 0
  · rw [ha, _root_.inv_zero]
    exact zero_pow (by omega)
  · have h1 : a * a ^ (p - 2) = 1 := by
      rw [← pow_succ', show p - 2 + 1 = p - 1 by omega, ZMod.pow_card_sub_one_eq_one ha]
    exact eq_inv_of_mul_eq_one_right h1

/-- From `∀ y ∈ ptsL`, the points `x₀ gʲ`, `j < N`. -/
lemma forall_pts {R : Type*} [CommRing R] {P : R → Prop} {g x₀ : R} {N : ℕ} (h : ∀ y ∈ ptsL g x₀ N, P y) :
    ∀ j < N, P (x₀ * g ^ j) :=
  fun j hj => h _ (mem_ptsL.2 ⟨j, hj, rfl⟩)

/-- `g⁰, …, g^d` are distinct from the check `gⁱ ≠ 1` (`1 ≤ i ≤ d`) on the list `g, g², …, g^d`. -/
lemma pow_inj_of_ptsL {K : Type*} [Field K] {g : K} {d : ℕ} (hg0 : g ≠ 0) (h : ∀ y ∈ ptsL g g d, y ≠ 1) :
    ∀ i j, i ≤ d → j ≤ d → g ^ i = g ^ j → i = j :=
  pow_inj_of_pow_ne_one hg0 fun i hi hid => by
    have := forall_pts h (i - 1) (by omega)
    rwa [← pow_succ', show i - 1 + 1 = i by omega] at this

end ZModP

end JonesRec.Ore.Sys
