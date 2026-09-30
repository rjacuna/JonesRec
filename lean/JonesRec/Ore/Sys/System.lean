import JonesRec.Ore.Sys.CertBridge
import JonesRec.Ore.Sys.WitnessComp

/-!
# The system route: the certificate theorem (L7)

A MINCERT `system` record (`aj/MINCERT_FORMAT.md` §5.4; S8's `SysCert`, `Sys/Cert.lean`) plus hints the JSON does not
carry (`SysHints`) proves that an operator `P ∈ Dg g` of exact order `n` — given by Lean's own integer coefficient
lists `r 0, …, r n` (CRIT M8) — has no right factor of exact order `k` over `ℚ(x)`.  All certificate data are
re-checked on those lists: nothing is trusted.

* **Coefficient-list identities** (kernel-checkable): `paddL`, `pmulL`, `ppowL`, `pprodL`, `pmonoL` with their
  meaning under `polyL` (`Sys/WitnessComp.lean`), `PEq` (`polyL_eq_of_PEq`), `polyQ_eq_polyL`; `opList`, `eq_opL`
  (`P = opL g (r 0, …, r n)`).
* **The edge polynomials** (S11's `hedge`, CRIT M6): `EdgeHint` (slope, level `ν`, constant, position),
  `EdgeCheck0` / `EdgeCheckInf` (admissibility, `cc ≠ 0`, the initial form equals `cc Xᵃ ∏ fᵉ` on lists),
  **`hedge0_of_checks`**, **`hedgeInf_of_checks`**.
* **The orbit certificate** (W2's `OrbitCertQ`): `ptPolyL`, `facL`, **`orbitCertL_of_checks`** (every field from a
  list check, except `irr` and `divs`).
* **The rank witness of a class** (M7): the integral pole divisor `DZOf` (`map_DZOf`: `D_ℤ = bOf · D`; `eval_DZOf`:
  its value mod `p` is the computable `DvOf`), `WitHint`, the decidable **`WitCheck`**, and
  **`not_hasPolySol_of_witCheck`** (through `hwit_of_witness`, `witnessML`, `det_witnessM_ne_zero_of_mulL`).
* `DualChk`, **`SysHints`**, **`SysChecks`** (one field per check family, each a closed decidable `Prop` on concrete
  data), **`SysFacts`**, `wit_of_each` (the witness field from one kernel check per witness), and the headline
  **`no_rightFactor_of_system`**.

**Deviation from `LANDING.md`'s sketch** (the statement there is not provable as written).  The theorem takes one more
hypothesis, `hfact : SysFacts c r`: the irreducibility of the canonical polynomials and W2's window check
`π_a^{∑ ord pₙ} ∣ Φ₀`.  They are fields of W2's `OrbitCertQ` that no pilot or landed module turns into a kernel
check yet (Rabin certificates over `𝔽_p` plus Gauss's lemma, and certified reductions mod `π^s`: W3b), so they cannot
be conjuncts of a decidable `SysChecks` without a proof route.  Scope as in W2: every orbit unimodular (growth `0`),
edge factors linear; certificates outside this scope fail `SysChecks` (rejected, never accepted).
-/

namespace JonesRec.Ore.Sys

open Polynomial JonesRec.Ore JonesRec.Ore.DCurv JonesRec.Ore.ListPoly

/-! ## Polynomial identities on coefficient lists (kernel-checkable) -/

section PolyList

variable {R : Type*} [CommRing R]

lemma polyL_eq_sum (l : List R) : polyL l = ∑ b ∈ Finset.range l.length, C (l.getD b 0) * X ^ b := by
  ext j
  rw [coeff_polyL, finsetSum_coeff]
  simp only [coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [List.getD_eq_default _ _ (by simpa using h)]

lemma polyQ_eq_polyL : ∀ l : List ℚ, polyQ l = polyL l
  | [] => rfl
  | c :: l => by rw [polyQ, polyL, polyQ_eq_polyL l]

/-- Entrywise sum of coefficient lists (padding with zeros). -/
def paddL : List R → List R → List R
  | [], v => v
  | a :: u, [] => a :: u
  | a :: u, b :: v => (a + b) :: paddL u v

lemma polyL_paddL : ∀ u v : List R, polyL (paddL u v) = polyL u + polyL v
  | [], v => by simp [paddL, polyL]
  | a :: u, [] => by simp [paddL, polyL]
  | a :: u, b :: v => by
    rw [paddL, polyL, polyL, polyL, polyL_paddL u v, C_add]; ring

lemma polyL_map_mul (c : R) : ∀ b : List R, polyL (b.map (c * ·)) = C c * polyL b
  | [] => by simp [polyL]
  | a :: b => by rw [List.map_cons, polyL, polyL, polyL_map_mul c b, C_mul]; ring

/-- The coefficient list of a product. -/
def pmulL : List R → List R → List R
  | [], _ => []
  | c :: a, b => paddL (b.map (c * ·)) (0 :: pmulL a b)

lemma polyL_pmulL : ∀ a b : List R, polyL (pmulL a b) = polyL a * polyL b
  | [], b => by simp [pmulL, polyL]
  | c :: a, b => by
    rw [pmulL, polyL_paddL, polyL_map_mul, polyL, polyL_pmulL a b, polyL, C_0]; ring

/-- The coefficient list of a power. -/
def ppowL (a : List R) : ℕ → List R
  | 0 => [1]
  | e + 1 => pmulL (ppowL a e) a

lemma polyL_ppowL (a : List R) : ∀ e : ℕ, polyL (ppowL a e) = polyL a ^ e
  | 0 => by simp [ppowL, polyL]
  | e + 1 => by rw [ppowL, polyL_pmulL, polyL_ppowL a e, pow_succ]

/-- The coefficient list of a product of several. -/
def pprodL : List (List R) → List R
  | [] => [1]
  | a :: as => pmulL a (pprodL as)

lemma polyL_pprodL : ∀ as : List (List R), polyL (pprodL as) = (as.map polyL).prod
  | [] => by simp [pprodL, polyL]
  | a :: as => by rw [pprodL, polyL_pmulL, polyL_pprodL as, List.map_cons, List.prod_cons]

/-- The coefficient list of `c Xᵃ`. -/
def pmonoL (c : R) (a : ℕ) : List R := List.replicate a 0 ++ [c]

lemma polyL_pmonoL (c : R) : ∀ a : ℕ, polyL (pmonoL c a) = C c * X ^ a
  | 0 => by simp [pmonoL, polyL]
  | a + 1 => by
    rw [pmonoL, List.replicate_succ, List.cons_append, polyL, ← pmonoL, polyL_pmonoL c a, C_0, zero_add, pow_succ]
    ring

/-- Equality of two coefficient lists as polynomials (a decidable check). -/
def PEq (u v : List R) : Prop := ∀ i < max u.length v.length, u.getD i 0 = v.getD i 0

instance [DecidableEq R] (u v : List R) : Decidable (PEq u v) := by unfold PEq; infer_instance

lemma polyL_eq_of_PEq {u v : List R} (h : PEq u v) : polyL u = polyL v := by
  ext i
  rw [coeff_polyL, coeff_polyL]
  by_cases hi : i < max u.length v.length
  · exact h i hi
  · rw [List.getD_eq_default _ _ (by omega), List.getD_eq_default _ _ (by omega)]

end PolyList

/-! ## The operator as a list operator -/

/-- The coefficient lists `r 0, …, r n` as one list. -/
def opList (r : ℕ → List ℤ) (n : ℕ) : List (List ℤ) := (List.range (n + 1)).map r

theorem eq_opL {g : ℤ} {P : Dg (g : ℚ)} {n : ℕ} {r : ℕ → List ℤ}
    (hPc : ∀ i ≤ n, P.coeff i = ιZx g (polyOfList (r i))) (hP : ExactOrd P n) : P = opL g (opList r n) 0 := by
  refine SkewPolynomial.ext_iff.2 fun i => ?_
  rw [coeff_opL_zero]
  by_cases hi : i ≤ n
  · rw [hPc i hi, opList, getD_range_map _ _ (by omega)]
  · rw [hP.1 i (by omega), List.getD_eq_default _ _ (by simp [opList]; omega)]
    simp [polyOfList, ιZx_zero]

/-! ## The edge polynomials, checked on the coefficient lists (S11's `hedge`) -/

/-- The hint for one certificate slope at one end: the slope `γ`, the level `ν` (the valuation of the edge), the
leading constant `cc` and the position `a` of the edge polynomial `cc Xᵃ ∏ fᵉ`. -/
structure EdgeHint where
  gamma : ℤ
  nu : ℤ
  cc : ℚ
  a : ℕ
  deriving DecidableEq, Repr

/-- The initial form at `0` (slope `s`, level `ν`) of the list operator `rl`, as a coefficient list. -/
def inForm0L (g : ℤ) (rl : List (List ℤ)) (s ν : ℤ) : List ℚ :=
  (List.range rl.length).map fun b => cz (rl.getD b []) (ν - s * b) * (g : ℚ) ^ (s * (b.choose 2 : ℤ))

/-- The initial form at `∞` (certificate slope `s` = Lean slope `-s`, level `ν`), as a coefficient list. -/
def inFormInfL (g : ℤ) (rl : List (List ℤ)) (s ν : ℤ) : List ℚ :=
  (List.range rl.length).map fun b => cz (rl.getD b []) (-s * b - ν) * ((g : ℚ)⁻¹) ^ (-s * (b.choose 2 : ℤ))

/-- The certificate's edge polynomial `cc Xᵃ ∏_{γ = s} fᵉ` as a coefficient list. -/
def edgeRhsL (es : List EdgeEntry) (s : ℤ) (cc : ℚ) (a : ℕ) : List ℚ :=
  pmulL (pmonoL cc a) (pprodL ((es.filter fun e => e.gamma = s).map fun e => ppowL e.factor e.mult))

lemma polyL_edgeRhsL (es : List EdgeEntry) (s : ℤ) (cc : ℚ) (a : ℕ) :
    polyL (edgeRhsL es s cc a) =
      C cc * X ^ a * ((es.filter fun e => e.gamma = s).map fun e => polyQ e.factor ^ e.mult).prod := by
  rw [edgeRhsL, polyL_pmulL, polyL_pmonoL, polyL_pprodL, List.map_map]
  congr 2
  refine List.map_congr_left fun e _ => ?_
  simp only [Function.comp_apply, polyL_ppowL, polyQ_eq_polyL]

/-- **The edge check at `0`** for one hint: admissibility (no entry below the line), `cc ≠ 0`, and the initial form
equals `cc Xᵃ ∏ fᵉ` (all on the lists). -/
def EdgeCheck0 (g : ℤ) (rl : List (List ℤ)) (es : List EdgeEntry) (h : EdgeHint) : Prop :=
  (∀ b < rl.length, ∀ i < (rl.getD b []).length, (i : ℤ) < h.nu - h.gamma * b → (rl.getD b []).getD i 0 = 0) ∧
    h.cc ≠ 0 ∧ PEq (inForm0L g rl h.gamma h.nu) (edgeRhsL es h.gamma h.cc h.a)

/-- **The edge check at `∞`** for one hint (certificate slope `γ`, Lean slope `-γ`). -/
def EdgeCheckInf (g : ℤ) (rl : List (List ℤ)) (es : List EdgeEntry) (h : EdgeHint) : Prop :=
  (∀ b < rl.length, ∀ j < (rl.getD b []).length, (-h.gamma * b - h.nu : ℤ) < j → (rl.getD b []).getD j 0 = 0) ∧
    h.cc ≠ 0 ∧ PEq (inFormInfL g rl h.gamma h.nu) (edgeRhsL es h.gamma h.cc h.a)

instance (g : ℤ) (rl : List (List ℤ)) (es : List EdgeEntry) (h : EdgeHint) : Decidable (EdgeCheck0 g rl es h) := by
  unfold EdgeCheck0; infer_instance

instance (g : ℤ) (rl : List (List ℤ)) (es : List EdgeEntry) (h : EdgeHint) :
    Decidable (EdgeCheckInf g rl es h) := by
  unfold EdgeCheckInf; infer_instance

/-- The hinted constant of slope `s` (`0` if there is no hint). -/
def ehCC (hs : List EdgeHint) (s : ℤ) : ℚ := ((hs.find? fun h => h.gamma = s).map (·.cc)).getD 0

/-- The hinted position of slope `s`. -/
def ehA (hs : List EdgeHint) (s : ℤ) : ℕ := ((hs.find? fun h => h.gamma = s).map (·.a)).getD 0

lemma exists_hint {hs : List EdgeHint} {s : ℤ} (h : ∃ h ∈ hs, h.gamma = s) :
    ∃ h ∈ hs, h.gamma = s ∧ ehCC hs s = h.cc ∧ ehA hs s = h.a := by
  obtain ⟨h0, hmem, hs0⟩ := h
  obtain ⟨h', hh'⟩ : ∃ h', hs.find? (fun h => h.gamma = s) = some h' :=
    Option.isSome_iff_exists.1 (List.find?_isSome.2 ⟨h0, hmem, by simp [hs0]⟩)
  refine ⟨h', List.mem_of_find?_eq_some hh', by simpa using List.find?_some hh', ?_, ?_⟩ <;>
    simp [ehCC, ehA, hh']

lemma polyL_ne_zero_of_rhs {es : List EdgeEntry}
    (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1) {s : ℤ} {cc : ℚ} (hc : cc ≠ 0) (a : ℕ) :
    C cc * X ^ a * ((es.filter fun e => e.gamma = s).map fun e => polyQ e.factor ^ e.mult).prod ≠ 0 := by
  refine mul_ne_zero (mul_ne_zero (C_ne_zero.2 hc) (pow_ne_zero _ X_ne_zero)) ?_
  refine List.prod_ne_zero fun h0 => ?_
  obtain ⟨e, he, h⟩ := List.mem_map.1 h0
  have he' := (List.mem_filter.1 he).1
  refine pow_ne_zero _ ?_ h
  intro hz
  have := congrArg (fun p => p.coeff (e.factor.length - 1)) hz
  simp only [coeff_polyQ, hm e he', coeff_zero] at this
  exact one_ne_zero this

/-- **`hedge` at `0` from the list checks.** -/
theorem hedge0_of_checks {g : ℤ} (hg : (g : ℚ) ≠ 0) (rl : List (List ℤ)) (es : List EdgeEntry)
    (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1) (hs : List EdgeHint)
    (hchk : ∀ h ∈ hs, EdgeCheck0 g rl es h) (hcov : ∀ e ∈ es, ∃ h ∈ hs, h.gamma = e.gamma) :
    ∀ e ∈ es, ehCC hs e.gamma ≠ 0 ∧ (dg0 g hg).edge e.gamma (opL g rl 0) =
      C (ehCC hs e.gamma) * X ^ (ehA hs e.gamma) *
        ((es.filter fun e' => e'.gamma = e.gamma).map fun e' => polyQ e'.factor ^ e'.mult).prod := by
  intro e he
  obtain ⟨h, hmem, hγ, hcc, ha⟩ := exists_hint (hcov e he)
  obtain ⟨hadm, hc0, heq⟩ := hchk h hmem
  rw [hcc, ha, ← hγ]
  have hform : (dg0 g hg).inForm h.gamma h.nu (opL g rl 0) =
      C h.cc * X ^ h.a * ((es.filter fun e' => e'.gamma = h.gamma).map fun e' => polyQ e'.factor ^ e'.mult).prod := by
    rw [← polyL_edgeRhsL, ← polyL_eq_of_PEq heq, polyL_eq_sum, dg0_inForm_opL_sum]
    simp only [inForm0L, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [getD_range_map _ _ (Finset.mem_range.1 hb)]
  have hnu : (dg0 g hg).IsNu h.gamma h.nu (opL g rl 0) :=
    ⟨dg0_adm_opL g hg rl _ _ hadm, by rw [hform]; exact polyL_ne_zero_of_rhs hm hc0 _⟩
  exact ⟨hc0, by rw [((dg0 g hg).edge_of_isNu hnu).2, hform]⟩

/-- **`hedge` at `∞` from the list checks.** -/
theorem hedgeInf_of_checks {g : ℤ} (hg : (g : ℚ) ≠ 0) (rl : List (List ℤ)) (es : List EdgeEntry)
    (hm : ∀ e ∈ es, e.factor.getD (e.factor.length - 1) 0 = 1) (hs : List EdgeHint)
    (hchk : ∀ h ∈ hs, EdgeCheckInf g rl es h) (hcov : ∀ e ∈ es, ∃ h ∈ hs, h.gamma = e.gamma) :
    ∀ e ∈ es, ehCC hs e.gamma ≠ 0 ∧ (dgInf g hg).edge (-e.gamma) (opL g rl 0) =
      C (ehCC hs e.gamma) * X ^ (ehA hs e.gamma) *
        ((es.filter fun e' => e'.gamma = e.gamma).map fun e' => polyQ e'.factor ^ e'.mult).prod := by
  intro e he
  obtain ⟨h, hmem, hγ, hcc, ha⟩ := exists_hint (hcov e he)
  obtain ⟨hadm, hc0, heq⟩ := hchk h hmem
  rw [hcc, ha, ← hγ]
  have hform : (dgInf g hg).inForm (-h.gamma) h.nu (opL g rl 0) =
      C h.cc * X ^ h.a * ((es.filter fun e' => e'.gamma = h.gamma).map fun e' => polyQ e'.factor ^ e'.mult).prod := by
    rw [← polyL_edgeRhsL, ← polyL_eq_of_PEq heq, polyL_eq_sum, dgInf_inForm_opL_sum]
    simp only [inFormInfL, List.length_map, List.length_range]
    refine Finset.sum_congr rfl fun b hb => ?_
    rw [getD_range_map _ _ (Finset.mem_range.1 hb)]
  have hnu : (dgInf g hg).IsNu (-h.gamma) h.nu (opL g rl 0) :=
    ⟨dgInf_adm_opL g hg rl _ _ hadm, by rw [hform]; exact polyL_ne_zero_of_rhs hm hc0 _⟩
  exact ⟨hc0, by rw [((dgInf g hg).edge_of_isNu hnu).2, hform]⟩

/-! ## The orbit certificate from list checks (W2's `OrbitCertQ`, all fields but `irr` and `divs`) -/

section OrbitChecks

/-- `π_{O,j}` as a coefficient list: the coefficient of `xⁱ` is `g^{j (deg - i)} can_i`. -/
def ptPolyL (g : ℤ) (can : List ℚ) (j : ℤ) : List ℚ :=
  (List.range can.length).map fun i => (g : ℚ) ^ (j * ((can.length - 1 - i : ℕ) : ℤ)) * can.getD i 0

lemma polyL_ptPolyL {g : ℤ} (hg : (g : ℚ) ≠ 0) (can : List ℚ) (j : ℤ) :
    polyL (ptPolyL g can j) = pointPoly g can j := by
  ext i
  rw [coeff_polyL, pointPoly, coeff_C_mul, comp_C_mul_X_coeff, coeff_polyQ, ptPolyL]
  by_cases hi : i < can.length
  · rw [getD_range_map _ _ hi, ← zpow_natCast ((g : ℚ) ^ (-j)) i, ← zpow_mul, mul_comm (can.getD i 0),
      ← mul_assoc, ← zpow_add₀ hg]
    congr 2
    have h1 : ((can.length - 1 - i : ℕ) : ℤ) = (can.length : ℤ) - 1 - i := by omega
    have h2 : ((can.length - 1 : ℕ) : ℤ) = (can.length : ℤ) - 1 := by omega
    rw [h1, h2]; ring
  · rw [List.getD_eq_default _ _ (by simpa using hi), List.getD_eq_default _ _ (by omega), zero_mul, mul_zero]

/-- The coefficient list of `c Xᵉ ∏_O ∏_{t < w} π_{O, a+t}^{ord O (a+t)}` (the factorisation of `r₀` or `rₙ`). -/
def facL (g : ℤ) (os : List OrbitRec) (ord : OrbitRec → ℤ → ℕ) (c : ℚ) (e : ℕ) : List ℚ :=
  pmulL (pmonoL c e) (pprodL (os.map fun O =>
    pprodL ((List.range (O.b - O.a + 1).toNat).map fun t : ℕ =>
      ppowL (ptPolyL g O.can (O.a + (t : ℤ))) (ord O (O.a + (t : ℤ))))))

lemma polyL_map_intCast : ∀ l : List ℤ,
    polyL (l.map (Int.cast : ℤ → ℚ)) = (polyOfList l).map (Int.castRingHom ℚ)
  | [] => by simp [polyL, polyOfList]
  | z :: l => by
    rw [List.map_cons, polyL, polyL_map_intCast l, polyOfList, Polynomial.map_add, Polynomial.map_mul, map_C,
      Polynomial.map_X]
    rfl

lemma polyL_facL {g : ℤ} (hg : (g : ℚ) ≠ 0) (os : List OrbitRec)
    (hlc : ∀ O ∈ os, O.can.getD (O.can.length - 1) 0 = 1) (ord : OrbitRec → ℤ → ℕ) (c : ℚ) (e : ℕ) :
    polyL (facL g os ord c e) = C c * X ^ e * ∏ o : Fin os.length, ∏ t ∈ Finset.range (wOf os o),
      ptPoly (g : ℚ) (canOf os o) (aOf os o + t) ^ ord (os.get o) (aOf os o + t) := by
  rw [facL, polyL_pmulL, polyL_pmonoL, polyL_pprodL, List.map_map, prod_map_eq_prod_fin]
  congr 1
  refine Finset.prod_congr rfl fun o _ => ?_
  simp only [Function.comp_apply]
  rw [polyL_pprodL, List.map_map, prod_map_range]
  refine Finset.prod_congr rfl fun t _ => ?_
  simp only [Function.comp_apply]
  rw [polyL_ppowL, polyL_ptPolyL hg, pointPoly_eq_ptPoly g (hlc _ (List.get_mem _ _))]
  rfl

lemma polyQ_injective_of_last {l₁ l₂ : List ℚ} (h₁ : l₁.getD (l₁.length - 1) 0 = 1)
    (h₂ : l₂.getD (l₂.length - 1) 0 = 1) (h : polyQ l₁ = polyQ l₂) : l₁ = l₂ := by
  have hd := congrArg natDegree h
  rw [natDegree_polyQ (by rw [h₁]; exact one_ne_zero), natDegree_polyQ (by rw [h₂]; exact one_ne_zero)] at hd
  have hl₁ : 1 ≤ l₁.length := by
    by_contra h0; rw [List.getD_eq_default _ _ (by omega)] at h₁; exact zero_ne_one h₁
  have hl₂ : 1 ≤ l₂.length := by
    by_contra h0; rw [List.getD_eq_default _ _ (by omega)] at h₂; exact zero_ne_one h₂
  apply List.ext_getElem (by omega)
  intro i hi1 hi2
  have := congrArg (fun p => p.coeff i) h
  simp only [coeff_polyQ] at this
  rwa [List.getD_eq_getElem _ _ hi1, List.getD_eq_getElem _ _ hi2] at this

/-- **W2's orbit certificate from the list checks**, given the two facts with no kernel route yet (`irr`, `divs`). -/
theorem orbitCertL_of_checks {g : ℤ} (hg : (g : ℚ) ≠ 0) {n : ℕ} (r : ℕ → List ℤ) (os : List OrbitRec)
    (hcan : ∀ O ∈ os, O.can.getD 0 0 ≠ 0 ∧ O.can.getD (O.can.length - 1) 0 = 1)
    (hnorm : ∀ O ∈ os, 1 ≤ |O.can.getD 0 0| ∧ |O.can.getD 0 0| < |(g : ℚ)| ^ (O.can.length - 1))
    (hnodup : (os.map (·.can)).Nodup)
    (hsum : ∀ O ∈ os, ∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordp0 (O.a + t) =
      ∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordpn (O.a + t))
    (c₀ : ℚ) (e₀ : ℕ) (hc₀ : c₀ ≠ 0) (hf₀ : PEq ((r 0).map (Int.cast : ℤ → ℚ)) (facL g os OrbitRec.ordp0 c₀ e₀))
    (cₙ : ℚ) (eₙ : ℕ) (hcₙ : cₙ ≠ 0) (hfₙ : PEq ((r n).map (Int.cast : ℤ → ℚ)) (facL g os OrbitRec.ordpn cₙ eₙ))
    (hirr : ∀ O ∈ os, Irreducible (polyQ O.can))
    (hdivs : ∀ o : Fin os.length, ∀ i j, ptPoly (g : ℚ) (canOf os o) (aOf os o) ^
      (∑ t ∈ Finset.range (wOf os o), onOf os o t) ∣
        Phi0 (fun i => (polyOfList (r i)).map (Int.castRingHom ℚ)) n (g : ℚ) (wOf os o) i j) :
    OrbitCertL g n r os := by
  have hmem : ∀ o : Fin os.length, os.get o ∈ os := fun o => List.get_mem _ _
  have hlc : ∀ O ∈ os, O.can.getD (O.can.length - 1) 0 = 1 := fun O hO => (hcan O hO).2
  refine ⟨fun o => hirr _ (hmem o), fun o => ?_, fun o => ?_, fun o₁ o₂ h => ?_, ⟨c₀, hc₀, e₀, ?_⟩,
    ⟨cₙ, hcₙ, eₙ, ?_⟩, fun o => hsum _ (hmem o), hdivs⟩
  · rw [Monic, leadingCoeff, canOf, natDegree_polyQ (by rw [hlc _ (hmem o)]; exact one_ne_zero), coeff_polyQ,
      hlc _ (hmem o)]
  · rw [canOf, coeff_polyQ, natDegree_polyQ (by rw [hlc _ (hmem o)]; exact one_ne_zero)]
    exact hnorm _ (hmem o)
  · have h' := polyQ_injective_of_last (hlc _ (hmem o₁)) (hlc _ (hmem o₂)) h
    have e₁ : (os.get o₁).can = (os.map (·.can))[(o₁ : ℕ)]'(by simp) := by simp
    have e₂ : (os.get o₂).can = (os.map (·.can))[(o₂ : ℕ)]'(by simp) := by simp
    rw [e₁, e₂] at h'
    exact Fin.ext ((List.Nodup.getElem_inj_iff hnodup).1 h')
  · rw [← polyL_map_intCast, polyL_eq_of_PEq hf₀, polyL_facL hg os hlc]
    rfl
  · rw [← polyL_map_intCast, polyL_eq_of_PEq hfₙ, polyL_facL hg os hlc]
    rfl

end OrbitChecks

/-! ## The data of one class's rank witness (M7): `num`, `den`, `D` in integral form, and the check -/

section WitnessData

/-- A common denominator of a rational list (the product of the denominators). -/
def denProd (l : List ℚ) : ℕ := (l.map (·.den)).prod

/-- The integer list `denProd l · l`. -/
def intScale (l : List ℚ) : List ℤ := l.map fun x : ℚ => (x * (denProd l : ℚ)).num

lemma mul_den_eq_num' (x : ℚ) : x * (x.den : ℚ) = x.num := by
  have hden : (x.den : ℚ) ≠ 0 := by exact_mod_cast x.den_ne_zero
  have := Rat.num_div_den x
  rw [div_eq_iff hden] at this
  exact this.symm

lemma intCast_num_mul {x : ℚ} {L : ℕ} (h : x.den ∣ L) : (((x * (L : ℚ)).num : ℤ) : ℚ) = x * L := by
  obtain ⟨m, rfl⟩ := h
  have hx : x * ((x.den * m : ℕ) : ℚ) = ((x.num * m : ℤ) : ℚ) := by
    push_cast
    rw [← mul_assoc, mul_den_eq_num']
  rw [hx, Rat.num_intCast]

lemma map_intScale (l : List ℚ) : (intScale l).map (Int.cast : ℤ → ℚ) = l.map ((denProd l : ℚ) * ·) := by
  rw [intScale, List.map_map]
  refine List.map_congr_left fun x hx => ?_
  simp only [Function.comp_apply]
  rw [intCast_num_mul (L := denProd l) (List.dvd_prod (List.mem_map.2 ⟨x, hx, rfl⟩)), mul_comm]

lemma map_polyOfList_intScale (l : List ℚ) :
    (polyOfList (intScale l)).map (Int.castRingHom ℚ) = C (denProd l : ℚ) * polyL l := by
  rw [← polyL_map_intCast, map_intScale, polyL_map_mul]

/-- One orbit's factor of the integral pole divisor `D_ℤ = ∏ (denProd · π)^P`. -/
noncomputable def DZOrb (g : ℤ) (can : List ℚ) : List (ℤ × ℕ) → ℤ[X]
  | [] => 1
  | jp :: rest => polyOfList (intScale (ptPolyL g can jp.1)) ^ jp.2 * DZOrb g can rest

/-- Its scale. -/
def bOrb (g : ℤ) (can : List ℚ) : List (ℤ × ℕ) → ℚ
  | [] => 1
  | jp :: rest => (denProd (ptPolyL g can jp.1) : ℚ) ^ jp.2 * bOrb g can rest

/-- Its value mod `p` (factors with exponent `0` are skipped). -/
def DvOrb (p : ℕ) (g : ℤ) (can : List ℚ) : List (ℤ × ℕ) → ZMod p → ZMod p
  | [], _ => 1
  | jp :: rest, y =>
    (if jp.2 = 0 then 1 else hornerZ (intScale (ptPolyL g can jp.1)) y ^ jp.2) * DvOrb p g can rest y

/-- **The integral pole divisor** `D_ℤ` (with `D_ℤ = bOf · D`, `map_DZOf`). -/
noncomputable def DZOf (g : ℤ) : List OrbitRec → List ℤ → ℤ[X]
  | O :: os, gO :: gs => DZOrb g O.can (O.poles gO) * DZOf g os gs
  | _, _ => 1

/-- The scale of `D_ℤ`. -/
def bOf (g : ℤ) : List OrbitRec → List ℤ → ℚ
  | O :: os, gO :: gs => bOrb g O.can (O.poles gO) * bOf g os gs
  | _, _ => 1

/-- `D_ℤ` mod `p`, evaluated (kernel-computable). -/
def DvOf (p : ℕ) (g : ℤ) : List OrbitRec → List ℤ → ZMod p → ZMod p
  | O :: os, gO :: gs, y => DvOrb p g O.can (O.poles gO) y * DvOf p g os gs y
  | _, _, _ => 1

lemma map_DZOrb {g : ℤ} (hg : (g : ℚ) ≠ 0) (can : List ℚ) : ∀ l : List (ℤ × ℕ),
    (DZOrb g can l).map (Int.castRingHom ℚ) = C (bOrb g can l) * DOrb g can l
  | [] => by simp [DZOrb, bOrb, DOrb]
  | jp :: rest => by
    rw [DZOrb, Polynomial.map_mul, Polynomial.map_pow, map_polyOfList_intScale, map_DZOrb hg can rest, bOrb, DOrb,
      polyL_ptPolyL hg, C_mul, C_pow]
    ring

theorem map_DZOf {g : ℤ} (hg : (g : ℚ) ≠ 0) : ∀ (os : List OrbitRec) (gv : List ℤ),
    (DZOf g os gv).map (Int.castRingHom ℚ) = C (bOf g os gv) * DOf g os gv
  | [], _ => by simp [DZOf, bOf, DOf]
  | O :: os, [] => by simp [DZOf, bOf, DOf]
  | O :: os, gO :: gs => by
    rw [DZOf, Polynomial.map_mul, map_DZOrb hg, map_DZOf hg os gs, bOf, DOf, C_mul]
    ring

lemma eval_DZOrb (p : ℕ) (g : ℤ) (can : List ℚ) (y : ZMod p) : ∀ l : List (ℤ × ℕ),
    ((DZOrb g can l).map (Int.castRingHom (ZMod p))).eval y = DvOrb p g can l y
  | [] => by simp [DZOrb, DvOrb]
  | jp :: rest => by
    rw [DZOrb, Polynomial.map_mul, eval_mul, Polynomial.map_pow, eval_pow, eval_polyOfList, eval_DZOrb p g can y rest,
      DvOrb]
    split_ifs with h
    · rw [h, pow_zero]
    · rfl

theorem eval_DZOf (p : ℕ) (g : ℤ) (y : ZMod p) : ∀ (os : List OrbitRec) (gv : List ℤ),
    ((DZOf g os gv).map (Int.castRingHom (ZMod p))).eval y = DvOf p g os gv y
  | [], _ => by simp [DZOf, DvOf]
  | O :: os, [] => by simp [DZOf, DvOf]
  | O :: os, gO :: gs => by
    rw [DZOf, Polynomial.map_mul, eval_mul, eval_DZOrb, eval_DZOf p g y os gs, DvOf]

/-- **The witness hint of one class** `t0` (growth `0`): its degree `d`, the class constant `φ = φ0 g^{-μ}` and
`γ0` (both re-checked), the prime `p`, the point `x₀`, and the inverse `B` of `𝕄` mod `p` (list of rows, entries in
`[0, p)`), in the order of `subsL k n`. -/
structure WitHint where
  t0 : List ℕ
  d : ℕ
  phi : ℚ
  gam : ℤ
  p : ℕ
  x0 : ℕ
  B : List (List ℕ)
  deriving DecidableEq, Repr

/-- `num(y) = φ.num · y^{γ⁺}` mod `p`. -/
def WitHint.numv (w : WitHint) (y : ZMod w.p) : ZMod w.p := (w.phi.num : ZMod w.p) * y ^ w.gam.toNat
/-- `den(y) = φ.den · y^{γ⁻}` mod `p`. -/
def WitHint.denv (w : WitHint) (y : ZMod w.p) : ZMod w.p := (w.phi.den : ZMod w.p) * y ^ (-w.gam).toNat
/-- `B` mod `p`. -/
def WitHint.BL (w : WitHint) : List (List (ZMod w.p)) := w.B.map (·.map fun z : ℕ => (z : ZMod w.p))

/-- **The rank-witness check of one class** (MINCERT_FORMAT.md §5.4, C's Lemma 9): the hint matches the class
(`d`, `φ`, `γ0`), `2 < p < 2⁶⁴`, `x₀ ≠ 0`, `g ≠ 0` and `gⁱ ≠ 1` for `1 ≤ i ≤ d`, `r_n`, `num` and `D` do not vanish
at `x₀ gʲ` (`j ≤ d`), and `𝕄 B = 1` mod `p` (all decidable; `𝕄` is `witnessML`). -/
def WitCheck (c : SysCert) (r : ℕ → List ℤ) (w : WitHint) : Prop :=
  c.dcl (List.replicate c.orbits.length 0) w.t0 = w.d ∧ c.classConst w.t0 = w.phi ∧
  gammaOf c.roots0 w.t0 = w.gam ∧ 2 < w.p ∧ w.p < 2 ^ 64 ∧ ((w.x0 : ℕ) : ZMod w.p) ≠ 0 ∧
  ((c.g : ℤ) : ZMod w.p) ≠ 0 ∧ (∀ y ∈ ptsL ((c.g : ℤ) : ZMod w.p) ((c.g : ℤ) : ZMod w.p) w.d, y ≠ 1) ∧
  (∀ y ∈ ptsL ((c.g : ℤ) : ZMod w.p) ((w.x0 : ℕ) : ZMod w.p) (w.d + 1),
    hornerZ (r c.n) y ≠ 0 ∧ w.numv y ≠ 0 ∧ DvOf w.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0) ∧
  Shape (subsL (c.k - 1 + 1) c.n).length w.BL ∧
  mulL (subsL (c.k - 1 + 1) c.n).length
    (witnessML (c.k - 1) c.n (fun l y => hornerZ (r l) y) w.numv w.denv
      (DvOf w.p c.g c.orbits (List.replicate c.orbits.length 0)) (invZ w.p) ((c.g : ℤ) : ZMod w.p)
      ((w.x0 : ℕ) : ZMod w.p) w.d) w.BL = idL (subsL (c.k - 1 + 1) c.n).length

instance (c : SysCert) (r : ℕ → List ℤ) (w : WitHint) : Decidable (WitCheck c r w) := by
  unfold WitCheck Shape; infer_instance

/-- **One class is excluded by its rank witness**: `WitCheck` and `p` prime give `¬ HasPolySol` (via `Sys/Glue`'s
`not_polySol_of_witness`, `hwit_of_witness`, and `det_witnessM_ne_zero_of_mulL`). -/
theorem not_hasPolySol_of_witCheck (c : SysCert) (hg0 : (c.g : ℚ) ≠ 0) (hk1 : 1 ≤ c.k) (P : Dg (c.g : ℚ))
    (r : ℕ → List ℤ) (hPc : ∀ i ≤ c.n, P.coeff i = ιZx c.g (polyOfList (r i))) (hn : P.coeff c.n ≠ 0)
    (w : WitHint) (hp : w.p.Prime) (hchk : WitCheck c r w) :
    ¬ HasPolySol P c.n c.k (c.ratio (List.replicate c.orbits.length 0) w.t0)
      (DOf c.g c.orbits (List.replicate c.orbits.length 0)) (c.dcl (List.replicate c.orbits.length 0) w.t0) := by
  haveI : Fact w.p.Prime := ⟨hp⟩
  obtain ⟨hd, hphi, hgam, hp2, hp64, hx₀, hg0p, hpows, hpts, hB, hM⟩ := hchk
  set zs := List.replicate c.orbits.length (0 : ℤ)
  have hiv : ∀ a : ZMod w.p, invZ w.p a = a⁻¹ := invZ_eq_inv hp2 hp64
  have hratio := ratio_replicate_eq_div c w.t0
  rw [hphi, hgam] at hratio
  refine hwit_of_witness c P hg0 zs w.t0 w.d hd w.p (fun i => polyOfList (r i)) (fun i hi => hPc i hi) hn
    (C w.phi * X ^ w.gam.toNat) (X ^ (-w.gam).toNat) (pow_ne_zero _ X_ne_zero) hratio
    (C w.phi.num * X ^ w.gam.toNat) (C (w.phi.den : ℤ) * X ^ (-w.gam).toNat) (DZOf c.g c.orbits zs)
    (w.phi.den : ℚ) (bOf c.g c.orbits zs) ?_ ?_ (map_DZOf hg0 _ _) _ hx₀
    (pow_inj_of_ptsL hg0p hpows) (fun j hj => ?_) (fun j hj => ?_) (fun j hj => ?_) ?_
  · have h1 : ((w.phi.num : ℤ) : ℚ) = (w.phi.den : ℚ) * w.phi := by
      rw [← mul_den_eq_num', mul_comm]
    rw [Polynomial.map_mul, Polynomial.map_pow, map_C, Polynomial.map_X, eq_intCast, h1, C_mul]
    ring
  · rw [Polynomial.map_mul, Polynomial.map_pow, map_C, Polynomial.map_X, eq_intCast, Int.cast_natCast]
  · have := (forall_pts hpts j (by omega)).1
    rwa [eval_polyOfList]
  · have := (forall_pts hpts j (by omega)).2.1
    simpa [WitHint.numv] using this
  · have := (forall_pts hpts j (by omega)).2.2
    rwa [eval_DZOf]
  · rw [show c.k = c.k - 1 + 1 by omega]
    refine det_witnessM_ne_zero_of_mulL hiv (fun l y => (eval_polyOfList (r l) y).symm) (fun y => ?_)
      (fun y => ?_) (fun y => (eval_DZOf w.p c.g y _ _).symm) w.BL hB hM
    · simp [WitHint.numv]
    · simp [WitHint.denv]

end WitnessData

/-! ## The certificate theorem of the system route -/

/-- A dual certificate `(u, w)` for a tropical bound `b` against the hull `N` (`k = m + 1` columns, `n` rows), on
lists: `DualOK` (S6) and `-b ≤ ∑ u + ∑ w`. -/
def DualChk (N : ℕ → ℤ) (n m : ℕ) (b : ℤ) (u w : List ℤ) : Prop :=
  DualOK (tRow N m) n (fun i => u.getD i 0) (fun l => w.getD l 0) ∧
    -b ≤ ∑ i : Fin n, u.getD i 0 + ∑ l : Fin (m + 1), w.getD l 0

instance (N : ℕ → ℤ) (n m : ℕ) (b : ℤ) (u w : List ℤ) : Decidable (DualChk N n m b u w) := by
  unfold DualChk; infer_instance

/-- **The hints of one system record**: data the JSON does not carry, every item re-checked (none trusted).
* `edge0`, `edgeI`: per certificate slope and end, the level `ν`, the constant `cc` and the position `a` of the edge
  polynomial (computed from Lean's own operator: CRIT M6, M8);
* `duals0`, `dualsI`: per choice `t` at each end, a dual certificate `(t, u, w)` for its tropical bound (M4);
* `c0, e0`, `cn, en`: the constants of the factorisations `r₀ = c₀ x^{e₀} ∏ π^{ord}`, `rₙ = cₙ x^{eₙ} ∏ π^{ord}`;
* `wits`: one rank witness per class with `d ≥ 0` (M7). -/
structure SysHints (c : SysCert) where
  edge0 : List EdgeHint
  edgeI : List EdgeHint
  duals0 : List (List ℕ × List ℤ × List ℤ)
  dualsI : List (List ℕ × List ℤ × List ℤ)
  c0 : ℚ
  e0 : ℕ
  cn : ℚ
  en : ℕ
  wits : List WitHint

/-- **The checks of one system record**, for the operator with coefficient lists `r 0, …, r n`: each field is a
closed decidable `Prop` once `c`, `h`, `r` are concrete data (`decide +kernel`; primality of the witness primes,
e.g., by `norm_num`). -/
structure SysChecks (c : SysCert) (h : SysHints c) (r : ℕ → List ℤ) : Prop where
  /-- canonical polynomials monic with nonzero constant term -/
  can : c.CanOK
  /-- edge factors at both ends monic with nonzero constant term -/
  edge : c.EdgeOK
  /-- edge factors linear (then prime: S4's `hf`; every edge factor of the corpus is linear) -/
  lin : ∀ e ∈ c.roots0 ++ c.rootsoo, e.factor.length = 2
  /-- the class degrees (`DegDec`) -/
  deg : c.DegDec
  /-- every orbit unimodular (growth `0`; `Sys/OrbitCert.lean` covers exactly this case) -/
  unimod : ∀ O ∈ c.orbits, O.unimodular = true
  /-- the multiplicities fill the order at `0` -/
  n0 : (c.roots0.map fun e => e.mult * e.deg).sum = c.n
  /-- the multiplicities fill the order at `∞` -/
  nI : (c.rootsoo.map fun e => e.mult * e.deg).sum = c.n
  /-- the edge polynomials at `0` -/
  hedge0 : ∀ eh ∈ h.edge0, EdgeCheck0 c.g (opList r c.n) c.roots0 eh
  cov0 : ∀ e ∈ c.roots0, ∃ eh ∈ h.edge0, eh.gamma = e.gamma
  /-- the edge polynomials at `∞` -/
  hedgeI : ∀ eh ∈ h.edgeI, EdgeCheckInf c.g (opList r c.n) c.rootsoo eh
  covI : ∀ e ∈ c.rootsoo, ∃ eh ∈ h.edgeI, eh.gamma = e.gamma
  /-- one dual per choice at `0` (bound `μ`) -/
  dual0 : ∀ t ∈ choices c.roots0 c.k, ∃ dv ∈ h.duals0, dv.1 = t ∧
    DualChk (hull0 (slopes c.roots0 t)) c.n (c.k - 1) (c.mu t) dv.2.1 dv.2.2
  /-- one dual per choice at `∞` (bound `δ`) -/
  dualI : ∀ t ∈ choices c.rootsoo c.k, ∃ dv ∈ h.dualsI, dv.1 = t ∧
    DualChk (hullInf (slopes c.rootsoo t)) c.n (c.k - 1) (c.delta t) dv.2.1 dv.2.2
  /-- normalised canonical polynomials -/
  norm : ∀ O ∈ c.orbits, 1 ≤ |O.can.getD 0 0| ∧ |O.can.getD 0 0| < |(c.g : ℚ)| ^ (O.can.length - 1)
  /-- distinct canonical polynomials -/
  nodup : (c.orbits.map (·.can)).Nodup
  /-- `∑ ord p₀ = ∑ ord pₙ` on every window -/
  osum : ∀ O ∈ c.orbits, ∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordp0 (O.a + t) =
    ∑ t ∈ Finset.range (O.b - O.a + 1).toNat, O.ordpn (O.a + t)
  c0 : h.c0 ≠ 0
  /-- `r₀ = c₀ x^{e₀} ∏ π^{ord p₀}` -/
  fac0 : PEq ((r 0).map (Int.cast : ℤ → ℚ)) (facL c.g c.orbits OrbitRec.ordp0 h.c0 h.e0)
  cn : h.cn ≠ 0
  /-- `rₙ = cₙ x^{eₙ} ∏ π^{ord pₙ}` -/
  facn : PEq ((r c.n).map (Int.cast : ℤ → ℚ)) (facL c.g c.orbits OrbitRec.ordpn h.cn h.en)
  /-- the witness primes -/
  prime : ∀ w ∈ h.wits, w.p.Prime
  /-- one rank witness per class with `d ≥ 0` -/
  wit : ∀ t0 ∈ choices c.roots0 c.k, 0 ≤ c.dcl (List.replicate c.orbits.length 0) t0 →
    ∃ w ∈ h.wits, w.t0 = t0 ∧ WitCheck c r w

/-- **The two orbit facts with no kernel route in the repository yet** (discharged per record in W3b):
irreducibility of the canonical polynomials (a Rabin certificate mod a small prime plus Gauss's lemma, CRIT §2.3)
and W2's window unimodularity check `π_a^{∑ ord pₙ} ∣ Φ₀` (certified reductions mod `π^s`). -/
structure SysFacts (c : SysCert) (r : ℕ → List ℤ) : Prop where
  irr : ∀ O ∈ c.orbits, Irreducible (polyQ O.can)
  divs : ∀ o : Fin c.orbits.length, ∀ i j, ptPoly (c.g : ℚ) (canOf c.orbits o) (aOf c.orbits o) ^
    (∑ t ∈ Finset.range (wOf c.orbits o), onOf c.orbits o t) ∣
      Phi0 (fun i => (polyOfList (r i)).map (Int.castRingHom ℚ)) c.n (c.g : ℚ) (wOf c.orbits o) i j

/-- **The field `wit` of `SysChecks` from per-witness checks**: every hint passes `WitCheck` (one `decide +kernel`
per witness, so that each kernel run is small) and every class with `d ≥ 0` has a hint (a cheap `decide`). -/
theorem wit_of_each (c : SysCert) (h : SysHints c) (r : ℕ → List ℤ) (hall : ∀ w ∈ h.wits, WitCheck c r w)
    (hcov : ∀ t0 ∈ choices c.roots0 c.k, 0 ≤ c.dcl (List.replicate c.orbits.length 0) t0 →
      ∃ w ∈ h.wits, w.t0 = t0) :
    ∀ t0 ∈ choices c.roots0 c.k, 0 ≤ c.dcl (List.replicate c.orbits.length 0) t0 →
      ∃ w ∈ h.wits, w.t0 = t0 ∧ WitCheck c r w := fun t0 ht0 hd => by
  obtain ⟨w, hw, rfl⟩ := hcov t0 ht0 hd
  exact ⟨w, hw, rfl, hall w hw⟩

lemma prime_polyQ_of_lin {e : EdgeEntry} (hl : e.factor.length = 2)
    (hm : e.factor.getD (e.factor.length - 1) 0 = 1) : Prime (polyQ e.factor) := by
  have hd : (polyQ e.factor).natDegree = 1 := by
    rw [natDegree_polyQ (by rw [hm]; exact one_ne_zero), hl]
  refine prime_of_linear ?_ hd
  rw [Monic, leadingCoeff, hd, coeff_polyQ, show (1 : ℕ) = e.factor.length - 1 by omega, hm]

/-- **The certificate theorem of the system route** (L7): a system record `c` for `(P, g, k)` (`|g| ≥ 2`,
`1 ≤ k ≤ n`), with hints `h` whose checks hold on Lean's own operator `P` (coefficient lists `r`), and the two orbit
facts of `SysFacts`, proves that `P` has no right factor of exact order `k` over `ℚ(x)`. -/
theorem no_rightFactor_of_system (c : SysCert) (h : SysHints c) (hg : 2 ≤ |(c.g : ℚ)|) (hk : c.k ≤ c.n)
    (hk1 : 1 ≤ c.k) (P : Dg (c.g : ℚ)) (r : ℕ → List ℤ)
    (hPc : ∀ i ≤ c.n, P.coeff i = ιZx c.g (polyOfList (r i))) (hP : ExactOrd P c.n) (htc : P.coeff 0 ≠ 0)
    (hchk : SysChecks c h r) (hfact : SysFacts c r) :
    ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P ≠ Y * G := by
  have hg0 : (c.g : ℚ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hg; norm_num at hg
  have hPL := eq_opL hPc hP
  have hE0 : ∀ e ∈ c.roots0, e.factor.getD (e.factor.length - 1) 0 = 1 :=
    fun e he => (hchk.edge e (List.mem_append_left _ he)).2
  have hEI : ∀ e ∈ c.rootsoo, e.factor.getD (e.factor.length - 1) 0 = 1 :=
    fun e he => (hchk.edge e (List.mem_append_right _ he)).2
  have H0 := hedge0_of_checks hg0 _ _ hE0 h.edge0 hchk.hedge0 hchk.cov0
  have HI := hedgeInf_of_checks hg0 _ _ hEI h.edgeI hchk.hedgeI hchk.covI
  refine no_rightFactor_of_sysCert_bridge c hg hg0 P r hPc hP htc hk hk1 hchk.can hchk.edge hchk.deg hchk.unimod
    (fun e he => prime_polyQ_of_lin (hchk.lin e (List.mem_append_left _ he)) (hE0 e he))
    (ehCC h.edge0) (ehA h.edge0) (fun e he => (H0 e he).1) (fun e he => by rw [hPL]; exact (H0 e he).2)
    hchk.n0 (fun t ht => ?_)
    (fun e he => prime_polyQ_of_lin (hchk.lin e (List.mem_append_right _ he)) (hEI e he))
    (ehCC h.edgeI) (ehA h.edgeI) (fun e he => (HI e he).1) (fun e he => by rw [hPL]; exact (HI e he).2)
    hchk.nI (fun t ht => ?_)
    (orbitCertL_of_checks hg0 r c.orbits hchk.can hchk.norm hchk.nodup hchk.osum h.c0 h.e0 hchk.c0 hchk.fac0
      h.cn h.en hchk.cn hchk.facn hfact.irr hfact.divs) (fun t0 ht0 hd => ?_)
  · obtain ⟨dv, -, -, h1, h2⟩ := hchk.dual0 t ht
    exact ⟨_, _, h1, h2⟩
  · obtain ⟨dv, -, -, h1, h2⟩ := hchk.dualI t ht
    exact ⟨_, _, h1, h2⟩
  · obtain ⟨w, hw, rfl, hwc⟩ := hchk.wit t0 ht0 hd
    exact not_hasPolySol_of_witCheck c hg0 hk1 P r hPc hP.2 w (hchk.prime w hw) hwc

end JonesRec.Ore.Sys
