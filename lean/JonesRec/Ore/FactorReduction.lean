import JonesRec.Ore.PolyAction

/-! All-index factor reduction for polynomial-coefficient Ore operators.
A verified P = T B and an all-index proof P F = 0 yield an all-index proof
B F = 0 after checking every residual value below N₀ + ord T. In particular,
the singular prefix is retained; a tail window alone only proves germ
annihilation. Q acts by Q F(N) = q^N F(N); T denotes the left cofactor. -/
namespace JonesRec.Ore.PolyAction
variable {K : Type*} [Field K]

/-- Annihilation of the complete sequence, including every finite prefix. -/
def AnnAll (q : K) (f : ℕ → K) (P : Op K) : Prop :=
  ∀ N, act q P f N = 0

/-- A regular cofactor tail plus its zero window and the singular prefix
certify the right factor at every index. The hypothesis is the original
product's annihilation, not an assumed residual annihilation theorem. -/
theorem reduction_annAll_of_window_and_prefix (q : K) (T B : Op K)
    (d N₀ : ℕ) (hord : ∀ t ∈ T, t.1 ≤ d) (f : ℕ → K)
    (hP : AnnAll q f (mul q T B))
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0)
    (hwin : ∀ j < d, act q B f (N₀+j) = 0)
    (hprefix : ∀ N < N₀, act q B f N = 0) : AnnAll q f B := by
  apply zero_of_window_and_prefix (act q B f) d N₀ (coefficient q T)
  · intro N _
    rw [←act_eq_sum q T d hord,←act_mul]
    exact hP N
  · exact hlc
  · exact hwin
  · exact hprefix

/-- The certificate exporter can use one contiguous finite check. Order zero
is allowed: then the check consists exactly of the singular prefix. -/
theorem reduction_annAll (q : K) (T B : Op K) (d N₀ : ℕ)
    (hord : ∀ t ∈ T, t.1 ≤ d) (f : ℕ → K)
    (hP : AnnAll q f (mul q T B))
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0)
    (hcheck : ∀ N < N₀+d, act q B f N = 0) : AnnAll q f B := by
  apply reduction_annAll_of_window_and_prefix q T B d N₀ hord f hP hlc
  · intro j hj
    exact hcheck (N₀+j) (by omega)
  · intro N hN
    exact hcheck N (by omega)

/-- Exact right-factor certificate, retaining the named original operator. -/
theorem right_factor_annAll (q : K) (P T B : Op K) (d N₀ : ℕ)
    (hfactor : P = mul q T B) (hord : ∀ t ∈ T, t.1 ≤ d)
    (f : ℕ → K) (hP : AnnAll q f P)
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0)
    (hcheck : ∀ N < N₀+d, act q B f N = 0) : AnnAll q f B := by
  apply reduction_annAll q T B d N₀ hord f
  · simpa only [←hfactor] using hP
  · exact hlc
  · exact hcheck

/-- Under the certified product identity and regularity bound, the contiguous
finite check is equivalent to all-index right-factor annihilation. -/
theorem right_factor_annAll_iff (q : K) (P T B : Op K) (d N₀ : ℕ)
    (hfactor : P = mul q T B) (hord : ∀ t ∈ T, t.1 ≤ d)
    (f : ℕ → K) (hP : AnnAll q f P)
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0) :
    AnnAll q f B ↔ ∀ N < N₀+d, act q B f N = 0 := by
  constructor
  · exact fun h N _ => h N
  · exact right_factor_annAll q P T B d N₀ hfactor hord f hP hlc

/-- A checked common-left-multiple identity also certifies arbitrary
candidates, provided the prefix is checked along with the regular window. -/
theorem candidate_annAll (q : K) (P T B U : Op K) (d N₀ : ℕ)
    (hord : ∀ t ∈ T, t.1 ≤ d) (f : ℕ → K)
    (hidentity : ∀ N, act q (mul q T B) f N = act q (mul q U P) f N)
    (hP : AnnAll q f P)
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0)
    (hcheck : ∀ N < N₀+d, act q B f N = 0) : AnnAll q f B := by
  apply reduction_annAll q T B d N₀ hord f _ hlc hcheck
  intro N
  rw [hidentity,act_mul]
  exact act_zero_tail q U (act q P f) 0 (fun n _ => hP n) N (Nat.zero_le N)

/-- A single certified nonzero residual rejects pointwise annihilation.
It says nothing by itself about the eventually-equal (germ) annihilator. -/
theorem not_annAll_of_residual_ne_zero (q : K) (B : Op K) (f : ℕ → K)
    (N : ℕ) (h : act q B f N ≠ 0) : ¬AnnAll q f B := by
  intro hB
  exact h (hB N)

/-- With a certified finite cutoff, failure has a finite nonzero witness. -/
theorem right_factor_not_annAll_iff (q : K) (P T B : Op K) (d N₀ : ℕ)
    (hfactor : P = mul q T B) (hord : ∀ t ∈ T, t.1 ≤ d)
    (f : ℕ → K) (hP : AnnAll q f P)
    (hlc : ∀ N, N₀ ≤ N → coefficient q T d N ≠ 0) :
    ¬AnnAll q f B ↔ ∃ N < N₀+d, act q B f N ≠ 0 := by
  rw [right_factor_annAll_iff q P T B d N₀ hfactor hord f hP hlc]
  push Not
  rfl

/-- All-index certificates also imply the existing germ semantics. -/
theorem AnnAll.mem_ann (q : K) [QGeneric q] (f : ℕ → K) (B : Op K)
    (h : AnnAll q f B) : toOre q B • (f : Gm K) = 0 := by
  rw [toOre_smul,germ_eq_zero_iff,Filter.eventually_atTop]
  exact ⟨0,fun N _ => h N⟩

/-- Concrete reason the prefix cannot be dropped: a sequence supported only
at zero has zero germ, yet the identity operator does not annihilate it. -/
theorem zero_germ_does_not_imply_annAll (q : K) :
    ((fun n : ℕ => if n = 0 then (1:K) else 0) : Gm K) = 0 ∧
    ¬AnnAll q (fun n => if n = 0 then (1:K) else 0) [(0,1)] := by
  constructor
  · rw [germ_eq_zero_iff,Filter.eventually_atTop]
    refine ⟨1,?_⟩
    intro n hn
    simp [show n ≠ 0 by omega]
  · apply not_annAll_of_residual_ne_zero q _ _ 0
    simp [act,termAct]

end JonesRec.Ore.PolyAction
#print axioms JonesRec.Ore.PolyAction.right_factor_annAll_iff
#print axioms JonesRec.Ore.PolyAction.candidate_annAll
#print axioms JonesRec.Ore.PolyAction.zero_germ_does_not_imply_annAll
