import JonesRec.SkeinUV.RuntimeFactorials
import JonesRec.SkeinUV.Parity
import JonesRec.SkeinUV.Chamber
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Max

/-! The complete finite grouping/cancellation step of `generic.py:Rat.value`.
A Finsupp is the nonzero support of the runtime Counter. Groups are computed
from the two affine coefficients, and their least offset is computed by min'.
This models field expressions, not a verified execution of the Python code.
-/
namespace JonesRec.SkeinUV.AffineRat
open scoped BigOperators

abbrev Key := ℤ × ℤ

def key (l : Label) : Key := (l.a, l.b)

def fiber (facts : Label →₀ ℤ) (k : Key) : Finset Label :=
  facts.support.filter (fun l => key l = k)

def keys (facts : Label →₀ ℤ) : Finset Key := facts.support.image key

def offsets (facts : Label →₀ ℤ) (k : Key) : Finset ℤ :=
  (fiber facts k).image Label.c

def lowest (facts : Label →₀ ℤ) (k : Key) : ℤ :=
  if h : (offsets facts k).Nonempty then (offsets facts k).min' h else 0

def base (facts : Label →₀ ℤ) (k : Key) : Label := ⟨k.1, k.2, lowest facts k⟩

def Balanced (facts : Label →₀ ℤ) : Prop :=
  ∀ k ∈ keys facts, k ≠ (0,0) → ∑ l ∈ fiber facts k, facts l = 0

theorem fiber_nonempty (facts : Label →₀ ℤ) (k : Key) (hk : k ∈ keys facts) :
    (fiber facts k).Nonempty := by
  obtain ⟨l,hl,rfl⟩ := Finset.mem_image.mp hk
  exact ⟨l, by simp [fiber, hl]⟩

theorem offsets_nonempty (facts : Label →₀ ℤ) (k : Key) (hk : k ∈ keys facts) :
    (offsets facts k).Nonempty := (fiber_nonempty facts k hk).image _

theorem base_member (facts : Label →₀ ℤ) (k : Key) (hk : k ∈ keys facts) :
    base facts k ∈ fiber facts k := by
  obtain ⟨ka,kb⟩ := k
  have hn := offsets_nonempty facts (ka,kb) hk
  have hm : lowest facts (ka,kb) ∈ offsets facts (ka,kb) := by
    simp only [lowest, dif_pos hn]
    exact Finset.min'_mem _ hn
  obtain ⟨l,hl,he⟩ := Finset.mem_image.mp hm
  have hlk := (Finset.mem_filter.mp hl).2
  have heq : l = base facts (ka,kb) := by
    cases l
    simp only [key, Prod.mk.injEq] at hlk
    simp only [base]
    congr 1 <;> simp_all
  simpa [heq] using hl

theorem lowest_le (facts : Label →₀ ℤ) (k : Key) (hk : k ∈ keys facts)
    (l : Label) (hl : l ∈ fiber facts k) : lowest facts k ≤ l.c := by
  have hn := offsets_nonempty facts k hk
  simp only [lowest, dif_pos hn]
  exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨l,hl,rfl⟩)

theorem evaluate_offset (facts : Label →₀ ℤ) (k : Key)
    (l : Label) (hl : l ∈ fiber facts k) (a b : ℤ) :
    l.evaluate a b = (base facts k).evaluate a b + (l.c-lowest facts k) := by
  have he := (Finset.mem_filter.mp hl).2
  have ha := congrArg Prod.fst he
  have hb := congrArg Prod.snd he
  simp only [key] at ha hb
  simp only [Label.evaluate, base, ha, hb]
  ring

/-- A finite Counter needs only its computed finite specialization bound. -/
def orderBound (facts : Label →₀ ℤ) (a b : ℤ) : ℕ :=
  facts.support.sup (fun l => (l.evaluate a b).toNat)

theorem orders_bounded (facts : Label →₀ ℤ) (a b : ℤ)
    (h : ∀ l ∈ facts.support, 0 ≤ l.evaluate a b) :
    ∀ l ∈ facts.support, 0 ≤ l.evaluate a b ∧
      l.evaluate a b ≤ (orderBound facts a b : ℤ) := by
  intro l hl
  have hb : (l.evaluate a b).toNat ≤ orderBound facts a b := by
    exact Finset.le_sup (f := fun l => (l.evaluate a b).toNat) hl
  exact ⟨h l hl, by have hn := h l hl; omega⟩

/-- The runtime's lexicographic factorial guard supplies a common sufficiently
large nested chamber for every term in the Counter. Small colors outside that
chamber are covered only if their nonnegative-order guards are checked. -/
theorem orders_in_chamber (facts : Label →₀ ℤ)
    (h : ∀ l ∈ facts.support, l.LexNonnegative) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ A : ℤ, ∀ a ≥ A,
      ∀ l ∈ facts.support, 0 ≤ l.evaluate a b ∧
        l.evaluate a b ≤ (orderBound facts a b : ℤ) := by
  obtain ⟨B,hB⟩ := Label.finite_nonnegative_in_chamber facts.support id h
  refine ⟨B, fun b hb => ?_⟩
  obtain ⟨A,hA⟩ := hB b hb
  exact ⟨A, fun a ha => orders_bounded facts a b (hA a ha)⟩

variable {K : Type*} [Field K]

/-- The two branches and sign of Rat.value, with the Counter grouping explicit. -/
noncomputable def value (facts : Label →₀ ℤ) (parity : Label) (A u v : Kˣ) : K :=
  (-1 : K)^parity.c * ∏ k ∈ keys facts,
    if k=(0,0) then
      ∏ l ∈ fiber facts k, genericConstantFactorial A u v l.c.toNat ^ facts l
    else
      ∏ l ∈ fiber facts k,
        genericTail A u v (base facts k) (l.c-lowest facts k).toNat ^ facts l

/-- Uncancelled factorial expression at an integer-colour specialization. -/
noncomputable def integerValue (facts : Label →₀ ℤ) (parity : Label)
    (A : Kˣ) (a b : ℤ) : K :=
  (-1 : K)^parity.evaluate a b *
    ∏ l ∈ facts.support, quantumFactorial A (l.evaluate a b).toNat ^ facts l

/-- Local-support version of the existing balanced-tail theorem. -/
theorem group_specialize (s : Finset Label) (A : Kˣ) (a b : ℤ) (bas : Label)
    (lo N : ℕ) (orders : Label → ℕ) (e : Label → ℤ)
    (hbase : bas.evaluate a b = (lo:ℤ)) (hlo : lo ≤ N)
    (horders : ∀ l ∈ s, lo ≤ orders l ∧ orders l ≤ N)
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ N → balanced A j ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0) (hbal : ∑ l ∈ s, e l = 0) :
    (∏ l ∈ s, genericTail A (A^a) (A^b) bas (orders l-lo)^e l) =
      ∏ l ∈ s, quantumFactorial A (orders l)^e l := by
  classical
  let bounded l := if l ∈ s then orders l else lo
  have hbound : ∀ l, lo ≤ bounded l ∧ bounded l ≤ N := by
    intro l
    by_cases hl : l ∈ s
    · simpa [bounded, hl] using horders l hl
    · simp [bounded, hl, hlo]
  have h := genericFactorialGroup_specialize s A a b bas lo N bounded e
    hbase hlo hbound hf hden hbal
  have heq : ∀ l ∈ s, bounded l = orders l := by intro l hl; simp [bounded, hl]
  calc
    _ = ∏ l ∈ s, genericTail A (A^a) (A^b) bas (bounded l-lo)^e l :=
      Finset.prod_congr rfl (fun l hl => by rw [heq l hl])
    _ = ∏ l ∈ s, quantumFactorial A (bounded l)^e l := h
    _ = _ := Finset.prod_congr rfl (fun l hl => by rw [heq l hl])

/-- All finite Counter groups specialize, including the computed minimum,
constant branch, negative offsets, parity and reassembly of the full product. -/
theorem value_specialize (facts : Label →₀ ℤ) (parity : Label)
    (A : Kˣ) (a b : ℤ) (N : ℕ)
    (hparity : parity.SignAccepted) (hbal : Balanced facts)
    (horders : ∀ l ∈ facts.support, 0 ≤ l.evaluate a b ∧ l.evaluate a b ≤ (N:ℤ))
    (hf : ∀ j : ℕ, 1 ≤ j → j ≤ N → balanced A j ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0) :
    value facts parity A (A^a) (A^b) = integerValue facts parity A a b := by
  classical
  unfold value integerValue
  rw [Label.sign_specialize parity hparity]
  congr 1
  rw [← Finset.prod_fiberwise_of_maps_to (s := facts.support) (t := keys facts) (g := key)
    (fun l hl => Finset.mem_image.mpr ⟨l,hl,rfl⟩)
    (fun l => quantumFactorial A (l.evaluate a b).toNat ^ facts l)]
  apply Finset.prod_congr rfl
  intro k hk
  change (if k=(0,0) then _ else _) = ∏ l ∈ fiber facts k, _
  split
  · rename_i hk0
    apply Finset.prod_congr rfl
    intro l hl
    have he := (Finset.mem_filter.mp hl).2
    rw [hk0] at he
    have heval : l.evaluate a b = l.c := by
      simp only [key, Prod.mk.injEq] at he
      simp [Label.evaluate, he.1, he.2]
    rw [genericConstantFactorial_specialize A a b _ hden, heval]
  · rename_i hk0
    have hbaseOrder := horders _ (Finset.mem_filter.mp (base_member facts k hk)).1
    let lo := ((base facts k).evaluate a b).toNat
    have hbase : (base facts k).evaluate a b = (lo:ℤ) := (Int.toNat_of_nonneg hbaseOrder.1).symm
    have hlo : lo ≤ N := by dsimp [lo]; omega
    have hbounds : ∀ l ∈ fiber facts k, lo ≤ (l.evaluate a b).toNat ∧
        (l.evaluate a b).toNat ≤ N := by
      intro l hl
      have ho := horders l (Finset.mem_filter.mp hl).1
      have he := evaluate_offset facts k l hl a b
      have hc := lowest_le facts k hk l hl
      omega
    have hdif : ∀ l ∈ fiber facts k,
        (l.c-lowest facts k).toNat = (l.evaluate a b).toNat-lo := by
      intro l hl
      have ho := horders l (Finset.mem_filter.mp hl).1
      have he := evaluate_offset facts k l hl a b
      have hc := lowest_le facts k hk l hl
      omega
    calc
      _ = ∏ l ∈ fiber facts k,
          genericTail A (A^a) (A^b) (base facts k) ((l.evaluate a b).toNat-lo)^facts l :=
        Finset.prod_congr rfl (fun l hl => by rw [hdif l hl])
      _ = _ := group_specialize (fiber facts k) A a b (base facts k) lo N
        (fun l => (l.evaluate a b).toNat) facts hbase hlo hbounds hf hden (hbal k hk hk0)

end JonesRec.SkeinUV.AffineRat
#print axioms JonesRec.SkeinUV.AffineRat.base_member
#print axioms JonesRec.SkeinUV.AffineRat.value_specialize

#print axioms JonesRec.SkeinUV.AffineRat.orders_in_chamber
