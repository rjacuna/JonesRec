import Mathlib

/-!
# Degrees of divisors of a factored polynomial

(M5) (`rightFactor_order_dvd_eps`, `JonesRec/Ore/Reduce.lean`) says that the order `s` of every right factor of `Â`
is the degree in `L` of a divisor of `ε(Â) ∈ ℚ(M)[L]`.  A certified factorisation `ε(Â) = c · ∏ Pᵢ ^ mᵢ` into
irreducibles then limits `s` to the subset sums `∑ eᵢ deg Pᵢ` with `0 ≤ eᵢ ≤ mᵢ`.  Together with (M5) this
extends the irreducibility criterion of Garoufalidis–Koutschan (arXiv:1211.6020, Proposition 4.3, which treats an
irreducible `P(1, M, L)`) to a reducible `ε(Â)`; their condition on the trailing coefficient `a₀(1, M)` is not needed,
only the degree condition on the leading one.

* `natDegree_dvd_mem_subsetSums`: for `P = C c * ∏ (pᵢ, mᵢ) ∈ Ps, pᵢ ^ mᵢ` with every `pᵢ` irreducible and
  `P ≠ 0`, every divisor `Dv` of `P` has degree `∑ᵢ eᵢ * deg pᵢ` for some `eᵢ ≤ mᵢ`.  The list may repeat a factor
  or list associates separately; the statement still holds (it only gets weaker).
* `subsetSums L : Finset ℕ` for `L : List (ℕ × ℕ)` of pairs `(degree, multiplicity)`, computed by recursion on the
  list; `sum_mem_subsetSums`: every bounded exponent vector lands in it.
* `natDegree_dvd_mem_subsetSums'`: the degree of every divisor lies in
  `subsetSums (Ps.map fun (p, m) => (p.natDegree, m))`, and `natDegree_dvd_mem_filter` gives the set `S` that the
  minimality theorem (`ann_eq_span_of_certificate`, `JonesRec/Ore/Minimal.lean`) asks for: the subset sums strictly
  between `0` and `r`.

The proof peels one irreducible at a time (`exists_pow_mul_of_dvd_pow_mul`): if `Dv ∣ p ^ m * Q`, then
`Dv = p ^ e * D'` with `e ≤ m` and `D' ∣ Q`, because an irreducible that does not divide `Dv` is coprime to it.
-/

namespace JonesRec.Ore

open Polynomial

variable {k : Type*} [Field k]

/-- **Peeling one irreducible.**  If `Dv ∣ p ^ m * Q` with `p` irreducible, then `Dv = p ^ e * D'` with `e ≤ m` and
`D' ∣ Q`. -/
theorem exists_pow_mul_of_dvd_pow_mul {p : k[X]} (hp : Irreducible p) (m : ℕ) :
    ∀ {Dv Q : k[X]}, Dv ∣ p ^ m * Q → ∃ e ≤ m, ∃ D', Dv = p ^ e * D' ∧ D' ∣ Q := by
  induction m with
  | zero => intro Dv Q h; exact ⟨0, le_rfl, Dv, by rw [pow_zero, one_mul], by rwa [pow_zero, one_mul] at h⟩
  | succ m ih =>
    intro Dv Q h
    rw [pow_succ', mul_assoc] at h
    by_cases hpD : p ∣ Dv
    · obtain ⟨D1, rfl⟩ := hpD
      obtain ⟨e, he, D', hD', hQ⟩ := ih ((mul_dvd_mul_iff_left hp.ne_zero).1 h)
      exact ⟨e + 1, by omega, D', by rw [hD', pow_succ', mul_assoc], hQ⟩
    · have hcop : IsCoprime Dv p := ((hp.coprime_iff_not_dvd).2 hpD).symm
      obtain ⟨e, he, D', hD', hQ⟩ := ih (hcop.dvd_of_dvd_mul_left h)
      exact ⟨e, by omega, D', hD', hQ⟩

/-- The induction behind `natDegree_dvd_mem_subsetSums`, with an arbitrary tail `Q` in place of `C c`. -/
theorem exists_natDegree_eq_of_dvd (Ps : List (k[X] × ℕ)) (hirr : ∀ pm ∈ Ps, Irreducible pm.1) :
    ∀ {Dv Q : k[X]}, Dv ≠ 0 → Dv ∣ (Ps.map fun pm => pm.1 ^ pm.2).prod * Q →
      ∃ e : Fin Ps.length → ℕ, (∀ i, e i ≤ (Ps.get i).2) ∧ ∃ D', D' ∣ Q ∧
        Dv.natDegree = ∑ i, e i * (Ps.get i).1.natDegree + D'.natDegree := by
  induction Ps with
  | nil =>
    intro Dv Q _ h
    refine ⟨Fin.elim0, fun i => i.elim0, Dv, by simpa using h, by simp⟩
  | cons pm Ps ih =>
    intro Dv Q hDv h
    have hp : Irreducible pm.1 := hirr pm List.mem_cons_self
    rw [List.map_cons, List.prod_cons, mul_assoc] at h
    obtain ⟨e0, he0, D1, rfl, hD1Q⟩ := exists_pow_mul_of_dvd_pow_mul hp pm.2 h
    have hD1 : D1 ≠ 0 := right_ne_zero_of_mul hDv
    obtain ⟨e, he, D', hD'Q, hdeg⟩ :=
      ih (fun pm' h' => hirr pm' (List.mem_cons_of_mem _ h')) hD1 hD1Q
    refine ⟨Fin.cons e0 e, fun i => ?_, D', hD'Q, ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using he0
      · simpa using he i
    · rw [natDegree_mul (pow_ne_zero _ hp.ne_zero) hD1, natDegree_pow, hdeg]
      erw [Fin.sum_univ_succ]
      simp only [List.length_cons, Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, Fin.val_zero,
        List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
      ring

/-- **(GK Lemma 4.2) Divisor degrees of a factored polynomial are subset sums.**  If
`P = C c * ∏ pᵢ ^ mᵢ` with every `pᵢ` irreducible and `P ≠ 0`, then every divisor of `P` has degree
`∑ᵢ eᵢ * deg pᵢ` with `eᵢ ≤ mᵢ`. -/
theorem natDegree_dvd_mem_subsetSums (P : k[X]) (c : k) (Ps : List (k[X] × ℕ))
    (hfac : P = C c * (Ps.map fun pm => pm.1 ^ pm.2).prod) (hirr : ∀ pm ∈ Ps, Irreducible pm.1)
    (Dv : k[X]) (hD : Dv ∣ P) (hP : P ≠ 0) :
    ∃ e : Fin Ps.length → ℕ, (∀ i, e i ≤ (Ps.get i).2) ∧
      Dv.natDegree = ∑ i, e i * (Ps.get i).1.natDegree := by
  have hc : C c ≠ 0 := fun h => hP (by rw [hfac, h, zero_mul])
  have hDv : Dv ≠ 0 := by rintro rfl; exact hP (zero_dvd_iff.1 hD)
  rw [hfac, mul_comm] at hD
  obtain ⟨e, he, D', hD'c, hdeg⟩ := exists_natDegree_eq_of_dvd Ps hirr hDv hD
  refine ⟨e, he, ?_⟩
  have h0 : D'.natDegree = 0 := Nat.le_zero.1 ((natDegree_le_of_dvd hD'c hc).trans (natDegree_C c).le)
  rw [hdeg, h0, add_zero]

/-- The subset sums `∑ eᵢ dᵢ` with `0 ≤ eᵢ ≤ mᵢ` for a list of pairs `(dᵢ, mᵢ)`. -/
def subsetSums : List (ℕ × ℕ) → Finset ℕ
  | [] => {0}
  | dm :: L => (Finset.range (dm.2 + 1)).biUnion fun e => (subsetSums L).image (e * dm.1 + ·)

/-- Every bounded exponent vector gives an element of `subsetSums`. -/
theorem sum_mem_subsetSums {α : Type*} (Ps : List α) (d m : α → ℕ) (e : Fin Ps.length → ℕ)
    (he : ∀ i, e i ≤ m (Ps.get i)) :
    ∑ i, e i * d (Ps.get i) ∈ subsetSums (Ps.map fun a => (d a, m a)) := by
  induction Ps with
  | nil => simp [subsetSums]
  | cons a Ps ih =>
    rw [List.map_cons, subsetSums, Finset.mem_biUnion]
    refine ⟨e 0, Finset.mem_range.2 (Nat.lt_succ_of_le (by simpa using he 0)), Finset.mem_image.2
      ⟨_, ih (fun i => e i.succ) (fun i => by simpa using he i.succ), ?_⟩⟩
    erw [Fin.sum_univ_succ]
    simp

/-- The degree of every divisor of a factored `P ≠ 0` lies in the subset sums of the (degree, multiplicity)
list. -/
theorem natDegree_dvd_mem_subsetSums' (P : k[X]) (c : k) (Ps : List (k[X] × ℕ))
    (hfac : P = C c * (Ps.map fun pm => pm.1 ^ pm.2).prod) (hirr : ∀ pm ∈ Ps, Irreducible pm.1)
    (hP : P ≠ 0) {Dv : k[X]} (hD : Dv ∣ P) :
    Dv.natDegree ∈ subsetSums (Ps.map fun pm => (pm.1.natDegree, pm.2)) := by
  obtain ⟨e, he, hdeg⟩ := natDegree_dvd_mem_subsetSums P c Ps hfac hirr Dv hD hP
  rw [hdeg]
  exact sum_mem_subsetSums Ps (fun pm => pm.1.natDegree) (fun pm => pm.2) e he

/-- **The set `S` of the minimality theorem.**  The degree of every divisor of `P` strictly between `0` and `r` lies
in the subset sums strictly between `0` and `r`. -/
theorem natDegree_dvd_mem_filter (P : k[X]) (c : k) (Ps : List (k[X] × ℕ))
    (hfac : P = C c * (Ps.map fun pm => pm.1 ^ pm.2).prod) (hirr : ∀ pm ∈ Ps, Irreducible pm.1)
    (hP : P ≠ 0) (r : ℕ) :
    ∀ Dv : k[X], Dv ∣ P → 0 < Dv.natDegree → Dv.natDegree < r →
      Dv.natDegree ∈ (subsetSums (Ps.map fun pm => (pm.1.natDegree, pm.2))).filter fun n => 0 < n ∧ n < r :=
  fun _ hD h0 hr => Finset.mem_filter.2 ⟨natDegree_dvd_mem_subsetSums' P c Ps hfac hirr hP hD, h0, hr⟩

end JonesRec.Ore
