import JonesRec.Holonomic.GeneratingSpecialization

/-! Iterated auxiliary generating variables. Successive least-Taylor-degree
extraction removes all variables without erasing the coefficient family. -/
namespace JonesRec.Holonomic.PolyTower

noncomputable def ring (R : Type*) [CommRing R] : ℕ → CommRingCat
  | 0 => CommRingCat.of R
  | r + 1 => CommRingCat.of (Polynomial (ring R r))

variable {R S : Type*} [CommRing R] [CommRing S]

noncomputable def map (φ : R →+* S) : (r : ℕ) → ring R r →+* ring S r
  | 0 => φ
  | r + 1 => Polynomial.mapRingHom (map φ r)

noncomputable def evalOnes : (r : ℕ) → ring R r → R
  | 0 => fun p => p
  | r + 1 => fun p => evalOnes r (p.eval 1)

/-- All generating variables can be removed without losing the nonzero
coefficient family. The output is chosen uniformly before the possibly
noninjective coefficient specializations at individual sequence indices. -/
theorem exists_uniform_relation {α ι : Type*} (I : Finset ι)
    (specialize : α → R →+* S) (r : ℕ)
    (p : ι → ring R r) (f : α → ι → ring S r)
    (hp : ∃ i ∈ I, p i ≠ 0)
    (hrel : ∀ n, ∑ i ∈ I, map (specialize n) r (p i) * f n i = 0) :
    ∃ c : ι → R, (∃ i ∈ I, c i ≠ 0) ∧
      ∀ n, ∑ i ∈ I, specialize n (c i) * evalOnes r (f n i) = 0 := by
  induction r with
  | zero => exact ⟨p, hp, hrel⟩
  | succ r ih =>
    obtain ⟨c, hc, he⟩ := exists_uniform_eval_one_relation I p
      (fun n => map (specialize n) r) f hp hrel
    exact ih c (fun n i => (f n i).eval 1) hc he

end JonesRec.Holonomic.PolyTower
