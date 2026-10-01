import JonesRec.Holonomic.BoundaryResidueSubstitution
import JonesRec.Holonomic.AffineBoundary
import JonesRec.Holonomic.LatticeBoundaryClosure

namespace JonesRec.Holonomic
variable {r : ℕ}

def splitCoordinates (j : Fin (r+1)) : Index r × ℤ ≃ Index (r+1) :=
  (Equiv.prodComm _ _).trans (Fin.insertNthEquiv (fun _ : Fin (r+1) => ℤ) j)

@[simp] theorem splitCoordinates_apply (j : Fin (r+1)) (p : Index r × ℤ) :
    splitCoordinates j p = j.insertNth p.2 p.1 := rfl

def coordinate (i : Fin r) : AffineIndex r := ⟨0,fun j => if i=j then 1 else 0⟩

@[simp] theorem coordinate_eval (i : Fin r) (n : Index r) : (coordinate i).eval n = n i := by
  simp [coordinate,AffineIndex.eval,AffineIndex.linear]

/-- Move any selected internal coordinate to the last coordinate, retaining
external coordinate zero. This is an actual affine source substitution. -/
def splitAffine (j : Fin (r+1)) : Fin (r+2) → AffineIndex (r+2) :=
  Fin.cons (coordinate (Fin.castSucc 0))
    (j.insertNth (coordinate (Fin.last (r+1)))
      (fun i : Fin r => coordinate (Fin.castSucc i.succ)))

theorem splitAffine_eval (j : Fin (r+1)) (n : ℤ) (k : Index r) (z : ℤ) :
    (fun i => (splitAffine j i).eval (Fin.snoc (Fin.cons n k) z)) =
      Fin.cons n (j.insertNth z k) := by
  funext i
  refine Fin.cases ?_ (fun i => ?_) i
  · simp [splitAffine]
  · refine Fin.succAboveCases j ?_ (fun i => ?_) i
    · simp [splitAffine]
    · simp [splitAffine,←Fin.castSucc_succ]

def dropInternal (a : AffineIndex (r+2)) (j : Fin (r+1)) : AffineIndex (r+1) :=
  ⟨a.constant,Fin.cons (a.coeff 0) (fun i => a.coeff (j.succAbove i).succ)⟩

theorem eval_splitInternal (a : AffineIndex (r+2)) (j : Fin (r+1))
    (n : ℤ) (k : Index r) (z : ℤ) :
    a.eval (Fin.cons n (j.insertNth z k)) =
      a.coeff j.succ*z + (dropInternal a j).eval (Fin.cons n k) := by
  have he : ∑ i : Fin (r+2), a.coeff i * (Fin.cons n (j.insertNth z k) : Index (r+2)) i =
      a.coeff 0*n + (a.coeff j.succ*z +
        ∑ i : Fin r, a.coeff (j.succAbove i).succ*k i) := by
    rw [Fin.sum_univ_succ]
    simp only [Fin.cons_zero,Fin.cons_succ]
    rw [Fin.sum_univ_succAbove _ j]
    simp only [Fin.insertNth_apply_same,Fin.insertNth_apply_succAbove]
  simp only [AffineIndex.eval,AffineIndex.linear,he]
  simp [dropInternal,Fin.sum_univ_succ]
  ring

/-- Exact boundary summation in a selected arbitrary internal coordinate. -/
theorem finsum_internal_defect {K : Type*} [Field K]
    (v : K) (W : Seq (r+2) K) (a : AffineIndex (r+2)) (j : Fin (r+1))
    (hs : a.coeff j.succ ≠ 0) (lower offset : ℤ) (hl : lower ≤ offset) (n : ℕ)
    (hf : Function.HasFiniteSupport (fun k : Index (r+1) =>
      W (Fin.cons (n:ℤ) k) * numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset)) :
    (∑ᶠ k : Index (r+1), W (Fin.cons (n:ℤ) k) *
      numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset) =
    ∑ l ∈ Finset.range (offset-lower).toNat, ∑ᶠ k : Index r,
      if a.coeff j.succ ∣ -offset+(l:ℤ)-(dropInternal a j).eval (Fin.cons (n:ℤ) k) then
        W (Fin.cons (n:ℤ) (j.insertNth
          ((-offset+(l:ℤ)-(dropInternal a j).eval (Fin.cons (n:ℤ) k))/a.coeff j.succ) k)) *
          QSeries.qfac v l else 0 := by
  classical
  rw [← finsum_comp_equiv (splitCoordinates j)]
  simp only [splitCoordinates_apply,eval_splitInternal]
  exact finsum_numeratorDefect_lattice_of_finiteSupport v
    (fun p : Index r × ℤ => W (Fin.cons (n:ℤ) (j.insertNth p.2 p.1)))
    (a.coeff j.succ) (fun k => (dropInternal a j).eval (Fin.cons (n:ℤ) k))
    lower offset hs hl (by
      simpa only [Function.comp_def,splitCoordinates_apply,eval_splitInternal] using
        hf.fun_comp_of_injective (splitCoordinates j).injective)

end JonesRec.Holonomic
#print axioms JonesRec.Holonomic.finsum_internal_defect

namespace JonesRec.Holonomic
open PolynomialOreAction
variable {K : Type*} [Field K] {r : ℕ}
noncomputable section

/-- A boundary strip with any nonzero internal slope has a recurrence by
strictly lower-dimensional affine-source recurrence induction. -/
theorem internal_atom_hasRecurrence
    (v : K) (hv : v ≠ 0)
    (hq : ∀ m : ℤ, 0 ≤ m → QSeries.qn v (m+1) ≠ 0)
    (M : ℕ) (hM : 0 < M) (W : Seq (r+2) K)
    (a : AffineIndex (r+2)) (j : Fin (r+1)) (hs : a.coeff j.succ ≠ 0)
    (lower offset : ℤ) (hl : lower ≤ offset)
    (hf : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index (r+1) =>
      W (Fin.cons (n:ℤ) k) * numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset))
    (hsub : ∀ (b : Fin (r+2) → AffineIndex (r+1)) (L : ℕ), 0 < L →
      (∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        W (fun i => (b i).eval (Fin.cons (n:ℤ) k)))) →
      HasRecurrence (v^L) (pow_ne_zero L hv)
        (fun n : ℕ => ∑ᶠ k : Index r, W (fun i => (b i).eval (Fin.cons (n:ℤ) k)))) :
    HasRecurrence (v^M) (pow_ne_zero M hv)
      (fun n => ∑ᶠ k : Index (r+1), W (Fin.cons (n:ℤ) k) *
        numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset) := by
  classical
  let W' : Seq (r+2) K := fun n => W (fun i => (splitAffine j i).eval n)
  let H (l : ℕ) (n : ℕ) :=
    ∑ᶠ k : Index r, guardedBoundarySlice W' (dropInternal a j) (a.coeff j.succ)
      (-offset+(l:ℤ)) n k
  have hH : ∀ l ∈ Finset.range (offset-lower).toNat,
      HasRecurrence (v^M) (pow_ne_zero M hv) (H l) := by
    intro l hl'
    have hlt := Finset.mem_range.mp hl'
    have hfinite : ∀ n : ℕ, Function.HasFiniteSupport
        (guardedBoundarySlice W' (dropInternal a j) (a.coeff j.succ) (-offset+(l:ℤ)) n) := by
      intro n
      let f : Index r → Index (r+1) := fun k => j.insertNth
        ((-offset+(l:ℤ)-(dropInternal a j).eval (Fin.cons (n:ℤ) k))/a.coeff j.succ) k
      have hfin := (hf n).fun_comp_of_injective (g := f) (by
        intro k k' he
        exact (Fin.insertNth_inj.mp he).2)
      apply hfin.subset
      intro k hk
      have hd : a.coeff j.succ ∣ -offset+(l:ℤ)-(dropInternal a j).eval (Fin.cons (n:ℤ) k) := by
        by_contra h
        exact hk (by simp [guardedBoundarySlice,h])
      have he : a.eval (Fin.cons (n:ℤ) (f k)) = -offset+(l:ℤ) := by
        rw [eval_splitInternal]
        rw [Int.mul_ediv_cancel' hd]
        ring
      have hdef : numeratorDefect v (a.eval (Fin.cons (n:ℤ) (f k))) lower offset =
          QSeries.qfac v l := by
        rw [he, numeratorDefect, factorialZ_of_neg v (by omega : -offset+(l:ℤ)+lower < 0)]
        simp [factorialZ]
      have hqfac : QSeries.qfac v l ≠ 0 := by
        apply QSeries.qfac_ne_zero (L := l) _ l le_rfl
        intro z hz _
        have hh := hq ((z:ℤ)-1) (by omega)
        simpa using hh
      have hw : W (Fin.cons (n:ℤ) (f k)) ≠ 0 := by
        simpa only [Function.mem_support,guardedBoundarySlice,if_pos hd,W',splitAffine_eval,f] using hk
      exact mul_ne_zero hw (hdef ▸ hqfac)
    apply guardedBoundarySum_hasRecurrence v hv M hM W' _ _ _ hs hfinite
    intro b L hL hfin
    let b' : Fin (r+2) → AffineIndex (r+1) := fun i => (splitAffine j i).substitute b
    have he (n : Index (r+1)) : W' (fun i => (b i).eval n) =
        W (fun i => (b' i).eval n) := by
      simp only [W',b',AffineIndex.substitute_eval]
    have hf' : ∀ n : ℕ, Function.HasFiniteSupport (fun k : Index r =>
        W (fun i => (b' i).eval (Fin.cons (n:ℤ) k))) := by
      intro n
      simpa only [he] using hfin n
    simpa only [he] using hsub b' L hL hf'
  have heq : (fun n : ℕ => ∑ᶠ k : Index (r+1), W (Fin.cons (n:ℤ) k) *
      numeratorDefect v (a.eval (Fin.cons (n:ℤ) k)) lower offset) =
      ∑ l ∈ Finset.range (offset-lower).toNat,
        (fun n => QSeries.qfac v l * H l n) := by
    funext n
    rw [finsum_internal_defect v W a j hs lower offset hl n (hf n)]
    simp only [Finset.sum_apply]
    apply Finset.sum_congr rfl
    intro l hl'
    rw [mul_finsum]
    apply finsum_congr
    intro k
    simp only [H,guardedBoundarySlice,W',splitAffine_eval]
    split_ifs <;> ring
  rw [heq]
  apply hasRecurrence_sum
  intro l hl'
  exact hasRecurrence_const_mul _ _ _ _ (hH l hl')

end
end JonesRec.Holonomic
#print axioms JonesRec.Holonomic.internal_atom_hasRecurrence
