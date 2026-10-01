import JonesRec.Holonomic.ExternalVariable
import JonesRec.Ore.BoundedClearedRelations

/-! Finite-dimensional dependence from a proved polynomial envelope.
The hypotheses are identities of source expressions and degree estimates,
not annihilation or holonomicity assumptions. -/
namespace JonesRec.Holonomic.BoxRelationCompiler
open MvPolynomial
variable {K : Type*} [Field K] {r : ℕ}

def externalSize (r A : ℕ) := externalCount r A
def internalSize (r A C : ℕ) := internalCount r A A C
abbrev Labels (r A C : ℕ) := Fin (externalSize r A) × (Fin r → Fin (internalSize r A C))
def box (r A C : ℕ) : Fin (r+1) → ℕ :=
  Fin.cons (externalSize r A) (fun _ => internalSize r A C)
def shift (r A C : ℕ) (i : Labels r A C) : Index (r+1) :=
  Fin.cons (i.1.val : ℤ) (fun j => ((i.2 j).val : ℤ))
def budget (r A C : ℕ) := A * externalSize r A + A * internalSize r A C + C

theorem shift_mem_box (A C : ℕ) (i : Labels r A C) : ∀ j,
    0 ≤ shift r A C i j ∧ shift r A C i j ≤ (box r A C j : ℤ) := by
  intro j
  refine Fin.cases ?_ (fun j => ?_) j
  · simp only [shift, box, Fin.cons_zero]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt i.1.isLt⟩
  · simp only [shift, box, Fin.cons_succ]
    exact ⟨Int.natCast_nonneg _, by exact_mod_cast Nat.le_of_lt (i.2 j).isLt⟩

theorem exists_kFree_relation (v : K) (F : Seq (r+1) K) (A C : ℕ)
    (num : (Fin (r+1) → ℕ) → Index (r+1) → MvPolynomial (Fin (r+1)) K)
    (env clear : (Fin (r+1) → ℕ) → Index (r+1) → K)
    (hclear : ∀ b n, clear b n ≠ 0)
    (hsource : ∀ b n s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) →
      eval (fun j => v ^ n j) (num b s) * env b n = clear b n * F (n+s))
    (hdegree : ∀ b s, (∀ j, 0 ≤ s j ∧ s j ≤ (b j : ℤ)) → ∀ H,
      (∀ j, b j ≤ H) → ∀ j, (num b s).degreeOf j ≤ A * H + C) :
    ∃ c : Labels r A C → Polynomial K, (∃ i, c i ≠ 0) ∧
      (∀ i, (c i).natDegree ≤
        (externalSize r A * internalSize r A C ^ r) * budget r A C) ∧
      ∀ n : Index (r+1), ∑ i,
        (c i).eval (v ^ (n 0)) * F (n + shift r A C i) = 0 := by
  classical
  let p := fun i : Labels r A C => ExternalVariable.split (num (box r A C) (shift r A C i))
  have hd : ∀ i j, (num (box r A C) (shift r A C i)).degreeOf j ≤ budget r A C := by
    intro i j
    have h := hdegree _ _ (shift_mem_box A C i) (externalSize r A + internalSize r A C)
      (fun j => Fin.cases (by simp [box]) (fun _ => by simp [box]) j) j
    simpa [budget, Nat.mul_add] using h
  obtain ⟨c, hc, hb, hp⟩ := JonesRec.Ore.exists_bounded_rectangular_relation
    (algebraMap (Polynomial K) (RatFunc K)) (RatFunc.algebraMap_injective K)
    r A A C (budget r A C) p
    (by
      intro i e he j
      exact (le_degreeOf_of_mem_support j he).trans
        ((ExternalVariable.split_degree _ j).trans (hd i j.succ)))
    (fun i e => (ExternalVariable.split_coeff_degree _ e).trans (hd i 0))
  refine ⟨c, hc, hb, ?_⟩
  intro n
  have hh := congrArg ExternalVariable.unsplit hp
  simp only [map_sum, MvPolynomial.smul_eq_C_mul, map_mul,
    ExternalVariable.unsplit_C, p, ExternalVariable.unsplit_split, map_zero] at hh
  have he := congrArg (eval (fun j => v ^ n j)) hh
  simp only [map_sum, eval_mul, ExternalVariable.eval_external, map_zero] at he
  have hz := congrArg (fun z : K => z * env (box r A C) n) he
  rw [Finset.sum_mul, zero_mul] at hz
  have hzero : clear (box r A C) n *
      (∑ i, (c i).eval (v ^ n 0) * F (n + shift r A C i)) = 0 := by
    rw [Finset.mul_sum]
    convert hz using 1
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, hsource _ _ _ (shift_mem_box A C i)]
    ring
  exact (mul_eq_zero.mp hzero).resolve_left (hclear _ _)

end JonesRec.Holonomic.BoxRelationCompiler
