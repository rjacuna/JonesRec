import JonesRec.Holonomic.FiniteContraction
import Mathlib.Data.List.OfFn

/-! Reindex a duplicate-free list of fixed-length natural tuples by an
integer lattice. No recurrence or holonomicity premise is used. -/
namespace JonesRec.Holonomic.FixedListSum
noncomputable section
variable {K : Type*} [Field K]

def encode (m : ℕ) (p : List ℕ) : Fin m → ℤ := fun i => p.getD i.val 0

def decode {m : ℕ} (x : Fin m → ℤ) : List ℕ := List.ofFn fun i => (x i).toNat

@[simp] theorem decode_length {m : ℕ} (x : Fin m → ℤ) : (decode x).length = m := by
  simp [decode]

theorem encode_nonneg (m : ℕ) (p : List ℕ) (i : Fin m) : 0 ≤ encode m p i := by
  exact Int.natCast_nonneg _

theorem decode_encode {m : ℕ} (p : List ℕ) (hp : p.length = m) :
    decode (encode m p) = p := by
  subst m
  simp only [decode, encode, Int.toNat_natCast]
  convert List.ofFn_get p using 1
  congr 1
  funext i
  simp [List.getD_eq_getElem?_getD]

theorem encode_decode {m : ℕ} (x : Fin m → ℤ) (hx : ∀ i, 0 ≤ x i) :
    encode m (decode x) = x := by
  funext i
  simp only [encode, decode, List.getD_eq_getElem?_getD]
  simp [i.isLt, Int.toNat_of_nonneg (hx i)]

def term {m : ℕ} (l : List (List ℕ)) (f : List ℕ → K) (x : Fin m → ℤ) : K :=
  if (∀ i, 0 ≤ x i) ∧ decode x ∈ l then f (decode x) else 0

theorem term_encode {m : ℕ} (l : List (List ℕ)) (f : List ℕ → K)
    (p : List ℕ) (hp : p ∈ l) (hl : p.length = m) :
    term l f (encode m p) = f p := by
  simp only [term, decode_encode p hl]
  exact if_pos ⟨encode_nonneg m p, hp⟩

theorem term_support {m : ℕ} (l : List (List ℕ)) (f : List ℕ → K) :
    Function.support (term (m := m) l f) ⊆ l.toFinset.image (encode m) := by
  intro x hx
  have hg : (∀ i, 0 ≤ x i) ∧ decode x ∈ l := by
    by_contra hn
    exact hx (by simp [term, hn])
  exact Finset.mem_image.mpr ⟨decode x, List.mem_toFinset.mpr hg.2, encode_decode x hg.1⟩

theorem term_finiteSupport {m : ℕ} (l : List (List ℕ)) (f : List ℕ → K) :
    Function.HasFiniteSupport (term (m := m) l f) :=
  Set.Finite.subset (Finset.finite_toSet _) (term_support l f)

theorem sum_eq_finsum {m : ℕ} (l : List (List ℕ)) (f : List ℕ → K)
    (hn : l.Nodup) (hl : ∀ p ∈ l, p.length = m) :
    (l.map f).sum = ∑ᶠ x : Fin m → ℤ, term l f x := by
  rw [finsum_eq_sum_of_support_subset _ (term_support l f)]
  rw [Finset.sum_image]
  · rw [← List.sum_toFinset f hn]
    apply Finset.sum_congr rfl
    intro p hp
    exact (term_encode l f p (List.mem_toFinset.mp hp) (hl p (List.mem_toFinset.mp hp))).symm
  · intro p hp q hq he
    have hd := congrArg decode he
    simpa only [decode_encode p (hl p (List.mem_toFinset.mp hp)),
      decode_encode q (hl q (List.mem_toFinset.mp hq))] using hd

end
end JonesRec.Holonomic.FixedListSum
