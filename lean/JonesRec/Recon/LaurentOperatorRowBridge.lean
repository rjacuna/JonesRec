import JonesRec.Recon.LaurentOperatorPayload
import JonesRec.Ore.ListPoly

/-! Exact comparison of the sparse Laurent payload and dense polynomial rows.
The executable lists contain only integer exponents and coefficients. A checked
list equality transfers evaluations uniformly, without sampling parameters. -/
namespace JonesRec.Recon.LaurentOperatorRowBridge
open Polynomial JonesRec.Ore.DCurv JonesRec.Ore.ListPoly LaurentOperatorPayload

abbrev Terms := List (ℤ × ℤ × ℤ)

def rawTerms (maxE maxJ : ℕ) (groups : Groups) : Terms :=
  groups.flatMap fun g => g.2.map fun t => ((maxJ : ℤ)-g.1, (maxE : ℤ)-t.1, t.2)

def cellTerms (j e : ℤ) : List ℤ → Terms
  | [] => []
  | c :: cs => if c = 0 then cellTerms j (e+1) cs
      else (j,e,c) :: cellTerms j (e+1) cs

def denseTerms (j : ℤ) : List (ℕ × List ℤ) → Terms
  | [] => []
  | c :: cs => cellTerms j c.1 c.2 ++ denseTerms (j+1) cs

def denseRowTerms (row : ℕ × List (ℕ × List ℤ)) : Terms := denseTerms row.1 row.2
def shiftTerms (s : ℤ) (ts : Terms) : Terms := ts.map fun t => (t.1, t.2.1+s, t.2.2)

theorem denseTerms_append (j : ℤ) (a b : List (ℕ × List ℤ)) :
    denseTerms j (a++b) = denseTerms j a ++ denseTerms (j+a.length) b := by
  induction a generalizing j with
  | nil => simp [denseTerms]
  | cons c cs ih =>
    simp [denseTerms,ih,List.append_assoc,add_assoc,add_left_comm,add_comm]

theorem rawTerms_append (maxE maxJ : ℕ) (a b : Groups) :
    rawTerms maxE maxJ (a++b) = rawTerms maxE maxJ a ++ rawTerms maxE maxJ b := by
  simp [rawTerms]

theorem shiftTerms_append (s : ℤ) (a b : Terms) :
    shiftTerms s (a++b) = shiftTerms s a ++ shiftTerms s b := by
  simp [shiftTerms]

variable {K : Type*} [Field K]
def termValue (q Q : K) (t : ℤ × ℤ × ℤ) : K := Q^t.1 * ((t.2.2 : K)*q^t.2.1)
def termsValue (q Q : K) (ts : Terms) : K := (ts.map (termValue q Q)).sum

theorem termsValue_append (q Q : K) (a b : Terms) :
    termsValue q Q (a++b) = termsValue q Q a + termsValue q Q b := by
  simp [termsValue]

theorem cellTerms_eval (q Q : K) (hq : q ≠ 0) (j e : ℤ) (cs : List ℤ) :
    termsValue q Q (cellTerms j e cs) =
      Q^j*q^e*(polyOfList cs).eval₂ (Int.castRingHom K) q := by
  induction cs generalizing e with
  | nil => simp [cellTerms,termsValue,polyOfList]
  | cons c cs ih =>
    by_cases hc : c = 0
    · subst c
      simp [cellTerms,polyOfList,ih,zpow_add₀ hq]
      <;> ring
    · simp only [cellTerms,if_neg hc,termsValue,List.map_cons,List.sum_cons]
      change termValue q Q (j,e,c) + termsValue q Q (cellTerms j (e+1) cs) = _
      rw [ih,zpow_add₀ hq]
      simp only [termValue,polyOfList,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,
        zpow_one]
      change Q^j*((c : K)*q^e) + Q^j*(q^e*q)*
        (polyOfList cs).eval₂ (Int.castRingHom K) q =
        Q^j*q^e*((c : K)+q*(polyOfList cs).eval₂ (Int.castRingHom K) q)
      ring

theorem denseTerms_eval (q Q : K) (hq : q ≠ 0) (hQ : Q ≠ 0)
    (j : ℤ) (cs : List (ℕ × List ℤ)) :
    termsValue q Q (denseTerms j cs) =
      Q^j*(rowPoly cs).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q := by
  induction cs generalizing j with
  | nil => simp [denseTerms,termsValue,rowPoly]
  | cons c cs ih =>
    rw [denseTerms,termsValue_append,cellTerms_eval q Q hq,ih,zpow_add₀ hQ]
    simp only [rowPoly,eval₂_add,eval₂_C,eval₂_mul,eval₂_X,
      coe_eval₂RingHom,cellPoly,eval₂_pow,zpow_natCast,zpow_one]
    <;> ring

theorem denseRowTerms_eval (q Q : K) (hq : q ≠ 0) (hQ : Q ≠ 0)
    (row : ℕ × List (ℕ × List ℤ)) :
    termsValue q Q (denseRowTerms row) =
      (rowZ row).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q := by
  rw [denseRowTerms,denseTerms_eval q Q hq hQ]
  simp [rowZ]

theorem rawTerms_eval (q Q : K) (maxE maxJ : ℕ) (gs : Groups) :
    termsValue q Q (rawTerms maxE maxJ gs) = originalValue q Q maxE maxJ gs := by
  induction gs with
  | nil => simp [rawTerms,termsValue,originalValue]
  | cons g gs ih =>
    simp only [rawTerms,List.flatMap_cons,termsValue_append,originalValue]
    change termsValue q Q (g.2.map _) + termsValue q Q (rawTerms maxE maxJ gs) = _
    rw [ih]
    congr 1
    induction g.2 with
    | nil => simp [termsValue,originalRow]
    | cons t ts ht =>
      simp only [List.map_cons,termsValue,List.map_cons,List.sum_cons] at ht ⊢
      change termValue q Q _ + _ = _
      rw [ht]
      simp only [termValue,originalRow]
      ring

theorem shiftTerms_eval (q Q : K) (hq : q ≠ 0) (s : ℤ) (ts : Terms) :
    termsValue q Q (shiftTerms s ts) = q^s * termsValue q Q ts := by
  induction ts with
  | nil => simp [shiftTerms,termsValue]
  | cons t ts ih =>
    simp only [shiftTerms,List.map_cons,termsValue,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    simp only [termValue,zpow_add₀ hq]
    ring

/-- The concrete proof obligation is an exact executable integer-list equality. -/
theorem eval_eq_of_terms_eq (q Q : K) (hq : q ≠ 0) (hQ : Q ≠ 0)
    (row : ℕ × List (ℕ × List ℤ)) (gs : Groups) (maxE maxJ : ℕ) (s : ℤ)
    (h : denseRowTerms row = shiftTerms s (rawTerms maxE maxJ gs)) :
    (rowZ row).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q =
      q^s * originalValue q Q maxE maxJ gs := by
  rw [← denseRowTerms_eval q Q hq hQ,h,shiftTerms_eval q Q hq,rawTerms_eval]

end JonesRec.Recon.LaurentOperatorRowBridge
#print axioms JonesRec.Recon.LaurentOperatorRowBridge.eval_eq_of_terms_eq
