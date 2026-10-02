import JonesRec.Holonomic.MultiAction

/-! Summation on the integer lattice with proved finite support. Differences
of finitely supported certificates have zero total sum, including every
support boundary; no endpoint is silently discarded. -/
namespace JonesRec.Holonomic

variable {r : ℕ} {K : Type*} [Ring K]

theorem finiteSupport_translate (f : Seq r K) (hf : Function.HasFiniteSupport f)
    (s : Index r) : Function.HasFiniteSupport (translate s f) := by
  exact Function.HasFiniteSupport.fun_comp_of_injective
    (g := fun n : Index r => n + s) (Equiv.addRight s).injective hf

theorem finsum_translate (f : Seq r K) (s : Index r) :
    (∑ᶠ n, translate s f n) = ∑ᶠ n, f n :=
  finsum_comp_equiv (Equiv.addRight s)

theorem finsum_difference (f : Seq r K) (hf : Function.HasFiniteSupport f)
    (s : Index r) : (∑ᶠ n, (f (n + s) - f n)) = 0 := by
  change (∑ᶠ n, (translate s f n - f n)) = 0
  rw [finsum_sub_distrib (finiteSupport_translate f hf s) hf,
    finsum_translate, sub_self]

/-- Any finite sum of coordinate differences has zero total sum if each
certificate is finitely supported. Coordinates and step lengths are arbitrary. -/
theorem finsum_divergence {ι : Type*} (I : Finset ι)
    (g : ι → Seq r K) (s : ι → Index r)
    (hg : ∀ i ∈ I, Function.HasFiniteSupport (g i)) :
    (∑ᶠ n, ∑ i ∈ I, (g i (n + s i) - g i n)) = 0 := by
  have hs : ∀ i ∈ I, Function.HasFiniteSupport
      (fun n => g i (n + s i) - g i n) := by
    intro i hi
    exact (finiteSupport_translate (g i) (hg i hi) (s i)).sub (hg i hi)
  rw [finsum_sum_comm I _ hs]
  apply Finset.sum_eq_zero
  intro i hi
  exact finsum_difference (g i) (hg i hi) (s i)

/-- Sum a local relation whose right side is a finite-support divergence.
This discharges the boundary obligation from support, not assumed endpoint
equalities. Existence of the local relation is a separate elimination theorem. -/
theorem relation_of_finiteSupport_divergence {ι κ : Type*}
    (I : Finset ι) (J : Finset κ) (a : ι → K) (f : ι → Seq r K)
    (g : κ → Seq r K) (s : κ → Index r)
    (hf : ∀ i ∈ I, Function.HasFiniteSupport (f i))
    (hg : ∀ j ∈ J, Function.HasFiniteSupport (g j))
    (hlocal : ∀ n, ∑ i ∈ I, a i * f i n =
      ∑ j ∈ J, (g j (n + s j) - g j n)) :
    ∑ i ∈ I, a i * (∑ᶠ n, f i n) = 0 := by
  have hm : (∑ i ∈ I, a i * (∑ᶠ n, f i n)) =
      ∑ i ∈ I, (∑ᶠ n, a i * f i n) := by
    apply Finset.sum_congr rfl
    intro i hi
    exact mul_finsum' (f i) (a i) (hf i hi)
  rw [hm]
  have hs : ∀ i ∈ I, Function.HasFiniteSupport (fun n => a i * f i n) := by
    intro i hi
    exact (hf i hi).mul_right (fun _ => a i)
  rw [← finsum_sum_comm I _ hs]
  simp_rw [hlocal]
  exact finsum_divergence J g s hg

end JonesRec.Holonomic
