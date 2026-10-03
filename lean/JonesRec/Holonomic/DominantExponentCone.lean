import JonesRec.Holonomic.DominantExponentGuard

/-! Two independent natural indices in a leading-exponent guard. Slicing one
index reduces to the already checked one-index criterion. This applies to
formal lattice denominators; it makes no annihilation assertion. -/
namespace JonesRec.Holonomic.DominantExponentCone
abbrev Term := ((ℕ × ℕ) × ℕ) × ℤ

def check (lead : Term) (rest : List Term) : Bool :=
  decide (lead.2 ≠ 0) && rest.all (fun t =>
    decide (t.1.1.1 < lead.1.1.1 ∧
    t.1.1.2 ≤ lead.1.1.2 ∧ t.1.2 ≤ lead.1.2))

def slice (k : ℕ) (t : Term) : DominantExponentGuard.Term :=
  ((t.1.1.1+k*t.1.2,t.1.1.2),t.2)

def value {K : Type*} [CommRing K] (v N X : K) : List Term → K
  | [] => 0
  | t :: rest => (t.2 : K)*v^t.1.1.1*N^t.1.1.2*X^t.1.2 + value v N X rest

theorem slice_check (lead : Term) (rest : List Term)
    (h : check lead rest = true) (k : ℕ) :
    DominantExponentGuard.check (slice k lead) (rest.map (slice k)) = true := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  simp only [DominantExponentGuard.check,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true]
  refine ⟨h.1,?_⟩
  intro t ht
  obtain ⟨s,hs,rfl⟩ := List.mem_map.mp ht
  have hh := h.2 s hs
  have hm := Nat.mul_le_mul_left k hh.2.2
  dsimp [slice]
  exact ⟨by omega,hh.2.1⟩

theorem sliced_value {K : Type*} [CommRing K] (v N : K) (k : ℕ) (terms : List Term) :
    DominantExponentGuard.value v N (terms.map (slice k)) = value v N (v^k) terms := by
  induction terms with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.map_cons,DominantExponentGuard.value,value,slice,ih,pow_add,pow_mul]
    ring

theorem value_ne_zero {K : Type*} [CommRing K] [Algebra ℚ K]
    (v : K) (hv : Transcendental ℚ v) (lead : Term) (rest : List Term)
    (h : check lead rest = true) (n k : ℕ) :
    value v (v^n) (v^k) (lead::rest) ≠ 0 := by
  have hh := DominantExponentGuard.value_ne_zero v hv (slice k lead)
    (rest.map (slice k)) (slice_check lead rest h k) n
  simpa only [← List.map_cons,sliced_value] using hh

#print axioms slice_check
#print axioms sliced_value
#print axioms value_ne_zero
end JonesRec.Holonomic.DominantExponentCone
