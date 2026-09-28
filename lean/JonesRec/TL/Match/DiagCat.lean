import JonesRec.TL.Cat
import JonesRec.TL.Match.Relations

/-!
# The matchings model, V: the Temperley–Lieb category of an admissible family of diagrams

A family `S n m ⊆ Part (Fin n) (Fin m)` is **admissible** when it contains the identities, cups and caps and is
closed under stacking and `wrP`. For such a family, `diagCat hS δ : TLCat K` has
`Hom n m := Diag S n m →₀ K` (the free module on the diagrams of the family), composition
`single x a ∘ single y b = single (x ∘ y) (a b δ ^ nloops x y)` (loops ↦ `δ`), `wr` the linear extension of
`wrP`, the cup and cap at `i ≤ n` the corresponding diagram (and `0` at `i > n`, a range `Cat.lean` never uses),
and closure `tr (single p a) = a δ ^ ncl p`. Every field is the partition-level statement of `Part.lean`,
`Gens.lean` or `Relations.lean`, extended linearly; the only arithmetic is `pow_add`.

Instances: the non-crossing perfect matchings (`matchCat`, `Match.lean`), the diagrams reachable from the
generators (`NC.lean`, the same family), and all partitions (`partCat`), which satisfies every axiom as well:
the `TLCat` axioms do not see planarity, and nothing here claims they are complete.
-/

namespace JonesRec
namespace TLC
namespace Match

open Function

/-- A family of diagrams containing the generators and closed under `comp` and `wr`. -/
structure Admissible (S : ∀ n m : ℕ, Part (Fin n) (Fin m) → Prop) : Prop where
  id : ∀ n, S n n (idP n)
  cup : ∀ n i, i ≤ n → S n (n + 2) (cupP n i)
  cap : ∀ n i, i ≤ n → S (n + 2) n (capP n i)
  comp : ∀ {n m k : ℕ} {x : Part (Fin m) (Fin k)} {y : Part (Fin n) (Fin m)},
    S m k x → S n m y → S n k (JonesRec.TLC.Match.comp x y)
  wr : ∀ {n m : ℕ} {p : Part (Fin n) (Fin m)}, S n m p → S (n + 1) (m + 1) (wrP p)

/-- The diagrams of a family. -/
abbrev Diag (S : ∀ n m : ℕ, Part (Fin n) (Fin m) → Prop) (n m : ℕ) : Type :=
  {p : Part (Fin n) (Fin m) // S n m p}

section cat
variable {S : ∀ n m : ℕ, Part (Fin n) (Fin m) → Prop} (hS : Admissible S)

def dcomp {n m k : ℕ} (x : Diag S m k) (y : Diag S n m) : Diag S n k := ⟨comp x.1 y.1, hS.comp x.2 y.2⟩
def did (n : ℕ) : Diag S n n := ⟨idP n, hS.id n⟩
def dwr {n m : ℕ} (x : Diag S n m) : Diag S (n + 1) (m + 1) := ⟨wrP x.1, hS.wr x.2⟩

variable {K : Type*} [Field K] (δ : K)

noncomputable def compD {n m k : ℕ} :
    (Diag S m k →₀ K) →ₗ[K] (Diag S n m →₀ K) →ₗ[K] (Diag S n k →₀ K) :=
  Finsupp.lsum K fun x => LinearMap.toSpanSingleton K _
    (Finsupp.lsum K fun y => δ ^ nloops x.1 y.1 • Finsupp.lsingle (dcomp hS x y))

theorem compD_single {n m k : ℕ} (x : Diag S m k) (y : Diag S n m) (a b : K) :
    compD hS δ (Finsupp.single x a) (Finsupp.single y b) =
      Finsupp.single (dcomp hS x y) (a * b * δ ^ nloops x.1 y.1) := by
  simp only [compD, Finsupp.lsum_single, LinearMap.toSpanSingleton_apply, LinearMap.smul_apply,
    Finsupp.lsingle_apply, Finsupp.smul_single]
  congr 1
  simp only [smul_eq_mul]; ring

theorem compD_assoc {n m k l : ℕ} (X : Diag S k l →₀ K) (Y : Diag S m k →₀ K) (Z : Diag S n m →₀ K) :
    compD hS δ (compD hS δ X Y) Z = compD hS δ X (compD hS δ Y Z) := by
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
        simp only [compD_single]
        have e : dcomp hS (dcomp hS x y) z = dcomp hS x (dcomp hS y z) := Subtype.ext (comp_assoc' _ _ _)
        rw [e]
        congr 1
        have h := nloops_assoc x.1 y.1 z.1
        simp only [dcomp] at h ⊢
        calc a * b * δ ^ nloops x.1 y.1 * c * δ ^ nloops (comp x.1 y.1) z.1
            = a * b * c * δ ^ (nloops (comp x.1 y.1) z.1 + nloops x.1 y.1) := by rw [pow_add]; ring
          _ = a * b * c * δ ^ (nloops x.1 (comp y.1 z.1) + nloops y.1 z.1) := by rw [h]
          _ = a * (b * c * δ ^ nloops y.1 z.1) * δ ^ nloops x.1 (comp y.1 z.1) := by rw [pow_add]; ring

noncomputable def wrD {n m : ℕ} : (Diag S n m →₀ K) →ₗ[K] (Diag S (n + 1) (m + 1) →₀ K) :=
  Finsupp.lmapDomain K K (dwr hS)

noncomputable def cupD (n i : ℕ) : Diag S n (n + 2) →₀ K :=
  if h : i ≤ n then Finsupp.single ⟨cupP n i, hS.cup n i h⟩ 1 else 0
noncomputable def capD (n i : ℕ) : Diag S (n + 2) n →₀ K :=
  if h : i ≤ n then Finsupp.single ⟨capP n i, hS.cap n i h⟩ 1 else 0

/-- The closure: a diagram closes up to `ncl` loops. -/
noncomputable def trD (n : ℕ) : (Diag S n n →₀ K) →ₗ[K] K :=
  Finsupp.linearCombination K (fun p => δ ^ ncl p.1)

theorem trD_single (n : ℕ) (p : Diag S n n) (a : K) : trD δ n (Finsupp.single p a) = a * δ ^ ncl p.1 := by
  simp [trD, Finsupp.linearCombination_single]

theorem wrD_single {n m : ℕ} (p : Diag S n m) (a : K) :
    wrD hS (Finsupp.single p a) = Finsupp.single (dwr hS p) a := by
  simp [wrD, Finsupp.mapDomain_single]

end cat

section assemble
variable {S : ∀ n m : ℕ, Part (Fin n) (Fin m) → Prop} (hS : Admissible S)
variable {K : Type*} [Field K] (δ : K)

theorem compD_id_left {n m : ℕ} (X : Diag S n m →₀ K) : compD hS δ (Finsupp.single (did hS m) 1) X = X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, hX, hX']
  | single y b =>
    rw [compD_single]
    have e : dcomp hS (did hS m) y = y := Subtype.ext (idP_comp m y.1)
    rw [e]; simp [did, nloops_idP_left]

theorem compD_id_right {n m : ℕ} (X : Diag S n m →₀ K) : compD hS δ X (Finsupp.single (did hS n) 1) = X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | single x a =>
    rw [compD_single]
    have e : dcomp hS x (did hS n) = x := Subtype.ext (comp_idP n x.1)
    rw [e]; simp [did, nloops_idP_right]

theorem wrD_compD {n m k : ℕ} (X : Diag S m k →₀ K) (Y : Diag S n m →₀ K) :
    wrD hS (compD hS δ X Y) = compD hS δ (wrD hS X) (wrD hS Y) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | single x a =>
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add Y Y' hY hY' => simp only [map_add, hY, hY']
    | single y b =>
      rw [compD_single, wrD_single, wrD_single, wrD_single, compD_single]
      have e : dwr hS (dcomp hS x y) = dcomp hS (dwr hS x) (dwr hS y) := Subtype.ext (wrP_comp x.1 y.1).symm
      rw [e]; simp only [dwr, nloops_wrP]

theorem trD_compD_comm {n m : ℕ} (X : Diag S m n →₀ K) (Y : Diag S n m →₀ K) :
    trD δ n (compD hS δ X Y) = trD δ m (compD hS δ Y X) := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | single x a =>
    induction Y using Finsupp.induction_linear with
    | zero => simp
    | add Y Y' hY hY' => simp only [map_add, LinearMap.add_apply, hY, hY']
    | single y b =>
      rw [compD_single, compD_single, trD_single, trD_single]
      have h := cyclic x.1 y.1
      simp only [dcomp]
      calc a * b * δ ^ nloops x.1 y.1 * δ ^ ncl (comp x.1 y.1)
          = a * b * δ ^ (nloops x.1 y.1 + ncl (comp x.1 y.1)) := by rw [pow_add]; ring
        _ = a * b * δ ^ (nloops y.1 x.1 + ncl (comp y.1 x.1)) := by rw [h]
        _ = b * a * δ ^ nloops y.1 x.1 * δ ^ ncl (comp y.1 x.1) := by rw [pow_add]; ring

theorem trD_wrD (n : ℕ) (X : Diag S n n →₀ K) : trD δ (n + 1) (wrD hS X) = δ * trD δ n X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, hX, hX', mul_add]
  | single p a => rw [wrD_single, trD_single, trD_single]; simp only [dwr, ncl_wrP, pow_succ]; ring

theorem cupD_of_le (n i : ℕ) (h : i ≤ n) :
    (cupD hS n i : Diag S n (n + 2) →₀ K) = Finsupp.single ⟨cupP n i, hS.cup n i h⟩ 1 := by
  simp [cupD, h]
theorem capD_of_le (n i : ℕ) (h : i ≤ n) :
    (capD hS n i : Diag S (n + 2) n →₀ K) = Finsupp.single ⟨capP n i, hS.cap n i h⟩ 1 := by
  simp [capD, h]

theorem trD_wr_e (n : ℕ) (X : Diag S (n + 1) (n + 1) →₀ K) :
    trD δ (n + 2) (compD hS δ (wrD hS X) (compD hS δ (cupD hS n n) (capD hS n n))) = trD δ (n + 1) X := by
  induction X using Finsupp.induction_linear with
  | zero => simp
  | add X X' hX hX' => simp only [map_add, LinearMap.add_apply, hX, hX']
  | single p a =>
    rw [cupD_of_le hS n n le_rfl, capD_of_le hS n n le_rfl, compD_single, wrD_single, compD_single,
      trD_single, trD_single]
    have h := tr_wr_e_count n p.1
    simp only [dcomp, dwr, nloops_cup n n le_rfl, pow_zero, mul_one] at h ⊢
    rw [← h, pow_add]; ring

/-- **The diagram category of an admissible family.** -/
noncomputable def diagCat : TLCat K where
  Hom n m := Diag S n m →₀ K
  comp x y := compD hS δ x y
  id n := Finsupp.single (did hS n) 1
  wr x := wrD hS x
  cup n i := cupD hS n i
  cap n i := capD hS n i
  δ := δ
  tr n := trD δ n
  comp_assoc x y z := compD_assoc hS δ x y z
  id_comp x := compD_id_left hS δ x
  comp_id x := compD_id_right hS δ x
  comp_add_left x y z := by simp only [map_add, LinearMap.add_apply]
  comp_add_right x y z := by simp only [map_add]
  comp_smul_left c x z := by simp only [map_smul, LinearMap.smul_apply]
  comp_smul_right c x z := by simp only [map_smul]
  wr_comp x y := wrD_compD hS δ x y
  wr_id n := by rw [wrD_single]; congr 1; exact Subtype.ext (wrP_idP n)
  wr_add x y := map_add _ x y
  wr_smul c x := map_smul _ c x
  wr_cup n i h := by
    rw [cupD_of_le hS n i h, cupD_of_le hS (n + 1) i (by omega), wrD_single]
    congr 1; exact Subtype.ext (wrP_cupP n i h)
  wr_cap n i h := by
    rw [capD_of_le hS n i h, capD_of_le hS (n + 1) i (by omega), wrD_single]
    congr 1; exact Subtype.ext (wrP_capP n i h)
  loop n i h := by
    rw [capD_of_le hS n i h, cupD_of_le hS n i h, compD_single, Finsupp.smul_single]
    simp only [loop_nloops n i h, pow_one, one_mul, smul_eq_mul, mul_one]
    congr 1; exact Subtype.ext (loop_comp n i h)
  zig n i h := by
    rw [capD_of_le hS (n + 1) i (by omega), cupD_of_le hS (n + 1) (i + 1) (by omega), compD_single]
    simp only [zig_nloops' n i h, pow_zero, mul_one]
    congr 1; exact Subtype.ext (zig_comp n i h)
  zag n i h := by
    rw [capD_of_le hS (n + 1) (i + 1) (by omega), cupD_of_le hS (n + 1) i (by omega), compD_single]
    simp only [zag_nloops n i h, pow_zero, mul_one]
    congr 1; exact Subtype.ext (zag_comp n i h)
  cap_cap n i k h := by
    rw [capD_of_le hS n i (by omega), capD_of_le hS (n + 2) (i + 2 + k) (by omega), capD_of_le hS n (i + k) h,
      capD_of_le hS (n + 2) i (by omega), compD_single, compD_single]
    simp only [nloops_capB _ _ (show i + 2 + k ≤ n + 2 by omega), nloops_capB _ _ (show i ≤ n + 2 by omega)]
    congr 1; exact Subtype.ext (cap_cap_comp n i k h)
  cup_cup n i k h := by
    rw [cupD_of_le hS (n + 2) (i + 2 + k) (by omega), cupD_of_le hS n i (by omega),
      cupD_of_le hS (n + 2) i (by omega), cupD_of_le hS n (i + k) h, compD_single, compD_single]
    simp only [nloops_cup _ _ (show i + 2 + k ≤ n + 2 by omega), nloops_cup _ _ (show i ≤ n + 2 by omega)]
    congr 1; exact Subtype.ext (cup_cup_comp n i k h)
  cap_cup n i k h := by
    rw [capD_of_le hS (n + 2) (i + 2 + k) (by omega), cupD_of_le hS (n + 2) i (by omega),
      cupD_of_le hS n i (by omega), capD_of_le hS n (i + k) h, compD_single, compD_single]
    simp only [cap_cup_nloops n i k h, nloops_cup _ _ (show i ≤ n by omega)]
    congr 1; exact Subtype.ext (cap_cup_comp n i k h)
  cup_cap n i k h := by
    rw [capD_of_le hS (n + 2) i (by omega), cupD_of_le hS (n + 2) (i + 2 + k) (by omega),
      cupD_of_le hS n (i + k) h, capD_of_le hS n i (by omega), compD_single, compD_single]
    simp only [cup_cap_nloops n i k h, nloops_cup _ _ h]
    congr 1; exact Subtype.ext (cup_cap_comp n i k h)
  tr_comp x y := trD_compD_comm hS δ x y
  tr_zero := by rw [trD_single]; simp [did, ncl_idP_zero]
  tr_wr n x := trD_wrD hS δ n x
  tr_wr_e n x := trD_wr_e hS δ n x

end assemble

/-! ### Sanity instance: all partitions -/

/-- Every partition diagram: the family is admissible for free. -/
theorem admissible_top : Admissible (fun _ _ _ => True) where
  id _ := trivial
  cup _ _ _ := trivial
  cap _ _ _ := trivial
  comp _ _ := trivial
  wr _ := trivial

section partition
variable {K : Type*} [Field K]

/-- **The partition category** (all set partitions of the boundary, stacking with loops ↦ `δ`). It satisfies
every axiom of `TLCat`, so the axioms do not see planarity: `TLCat` is not claimed to be complete. -/
noncomputable def partCat (δ : K) : TLCat K := diagCat admissible_top δ

end partition

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.Match.diagCat
#print axioms JonesRec.TLC.Match.partCat
