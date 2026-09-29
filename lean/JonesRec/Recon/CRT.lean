import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Data.List.Prime
import Mathlib.Algebra.BigOperators.Ring.List
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.List

/-!
# Chinese remaindering, as `aj/qhsolve.py` does it

The solver computes every exact object — a recurrence coefficient, a coefficient of `J_K(N)` — as a residue modulo
several primes `p_1, …, p_k`, lifts the residues to one integer modulo `Mtot = p_1 ⋯ p_k` with `crt_pair`, and reads
the result with `ratrec` (`JonesRec/Recon/Wang.lean`).  This file states the mathematics of the lifting step, and
of the symmetric reading `(-Mtot/2, Mtot/2]` that is correct for an integer target.  The composite the solver relies
on, `crt_pair` followed by `ratrec`, is `ratrec_crtPair` in `JonesRec/Recon/Pipeline.lean`.

* **Uniqueness (§1).**  For pairwise coprime moduli with product `M`, two integers in the window
  `-M < 2c ≤ M` that agree modulo every modulus are equal: `eq_of_modEq_list` (moduli in a list),
  `eq_of_modEq_finset` (moduli in a finset), and the `|2c| < M` forms.  The divisibility step is Mathlib's
  (`IsCoprime.mul_dvd`, `Finset.prod_dvd_of_coprime`); only the window argument is new.
* **The lifting formula (§2).**  `crtPair` is `crt_pair` for one cell, line for line:
  `Mi = Mtot // pi`, `yi = pow(Mi, pi - 2, pi)`, `out += r * (Mi * yi)`, and `out % Mtot`.  For distinct primes
  its output is congruent to `r_i` modulo `p_i` for every `i` (`crtPair_modEq`, `crtPair_modEq_getElem`) and lies
  in `[0, Mtot)` (`crtPair_nonneg`, `crtPair_lt`).  The inverse `yi` is Fermat's: `Mi ^ (p - 1) ≡ 1`
  (`Nat.ModEq.pow_card_sub_one_eq_one`), which is where "distinct primes" is used — `p_i ∤ Mi`.
* **The symmetric lift (§3).**  `symLift x Mtot = (x - Mtot) if x > Mtot // 2 else x` recovers any integer `c`
  with `-Mtot < 2c ≤ Mtot` from its residues (`symLift_crtPair_eq`, `symLift_crtPair_map_emod`).  This is the
  right reading when the target is known to be an integer, e.g. a coefficient of `J_K(N)`
  (`Pipeline.jones_coeff_of_crt`).  It is NOT the integer case of `ratrec`: `ratrec` accepts an integer only when
  `|c| ≤ isqrt (Mtot // 2)`, and a larger one can come back as a wrong fraction.  In `reconstruct_operator`
  (`qhsolve.py` line 383) the same expression is only the placeholder stored for a failed reconstruction, and the
  caller uses that value only for the exponent support and the failure count, so nothing proved here about it is
  a guarantee the operator reconstruction depends on.
* **Agreement with Mathlib (§4).**  On natural residues `crtPair` returns exactly Mathlib's
  `Nat.chineseRemainderOfList` (`crtPair_eq_chineseRemainderOfList`): the Python formula and the library's
  recursive construction are the same function, not just two solutions.

The Python operates on numpy object arrays elementwise; everything here is the scalar case of one cell.  Nothing
here claims the Python IS `crtPair` — that is by reading, as for the engine (`JonesRec/Engine/Algorithm.lean`).
The primes are natural numbers here and the modulus of `ratrec` is an integer; the two meet at the cast
`(primes.prod : ℤ)`, which is how `Pipeline.lean` states the composite.  All of `JonesRec/Recon` is in the one
namespace `JonesRec.Recon`.
-/

namespace JonesRec.Recon

/-! ## 1. Uniqueness in the symmetric window -/

/-- The window argument: a multiple of `M` of absolute value `< M` is zero, so two integers in `-M < 2c ≤ M`
congruent modulo `M` are equal. -/
theorem eq_of_modEq_window {M a b : ℤ} (h : a ≡ b [ZMOD M])
    (ha₁ : -M < 2 * a) (ha₂ : 2 * a ≤ M) (hb₁ : -M < 2 * b) (hb₂ : 2 * b ≤ M) : a = b := by
  have : b - a = 0 :=
    Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp h) (by rw [abs_lt]; constructor <;> omega)
  omega

/-- The product of a pairwise coprime list of moduli divides every integer each of them divides. -/
theorem list_prod_dvd_of_coprime {ms : List ℕ} (co : ms.Pairwise Nat.Coprime) {z : ℤ}
    (h : ∀ m ∈ ms, (m : ℤ) ∣ z) : ((ms.prod : ℕ) : ℤ) ∣ z := by
  induction ms with
  | nil => simp
  | cons m ms ih =>
    rw [List.pairwise_cons] at co
    have hc : Nat.Coprime m ms.prod := Nat.coprime_list_prod_right_iff.mpr co.1
    rw [List.prod_cons, Nat.cast_mul]
    exact (Nat.isCoprime_iff_coprime.mpr hc).mul_dvd (h m List.mem_cons_self)
      (ih co.2 fun k hk => h k (List.mem_cons_of_mem _ hk))

/-- Congruent modulo every one of pairwise coprime moduli means congruent modulo their product. -/
theorem modEq_list_prod {ms : List ℕ} (co : ms.Pairwise Nat.Coprime) {a b : ℤ}
    (h : ∀ m ∈ ms, a ≡ b [ZMOD m]) : a ≡ b [ZMOD ms.prod] :=
  Int.modEq_iff_dvd.mpr (list_prod_dvd_of_coprime co fun m hm => Int.modEq_iff_dvd.mp (h m hm))

/-- **Symmetric CRT, list form.**  Two integers in the window `(-M/2, M/2]`, `M = ∏ m_i`, congruent modulo every
one of the pairwise coprime `m_i`, are equal. -/
theorem eq_of_modEq_list {ms : List ℕ} (co : ms.Pairwise Nat.Coprime) {a b : ℤ}
    (h : ∀ m ∈ ms, a ≡ b [ZMOD m])
    (ha₁ : -(ms.prod : ℤ) < 2 * a) (ha₂ : 2 * a ≤ ms.prod)
    (hb₁ : -(ms.prod : ℤ) < 2 * b) (hb₂ : 2 * b ≤ ms.prod) : a = b :=
  eq_of_modEq_window (modEq_list_prod co h) ha₁ ha₂ hb₁ hb₂

/-- **Symmetric CRT, list form, `|2c| < M`.** -/
theorem eq_of_modEq_list_abs {ms : List ℕ} (co : ms.Pairwise Nat.Coprime) {a b : ℤ}
    (h : ∀ m ∈ ms, a ≡ b [ZMOD m]) (ha : |2 * a| < ms.prod) (hb : |2 * b| < ms.prod) : a = b := by
  rw [abs_lt] at ha hb
  exact eq_of_modEq_list co h ha.1 ha.2.le hb.1 hb.2.le

/-- **Symmetric CRT, finset form.**  The same for a finset of pairwise coprime moduli, through Mathlib's
`Finset.prod_dvd_of_coprime`. -/
theorem eq_of_modEq_finset {s : Finset ℕ} (co : (s : Set ℕ).Pairwise Nat.Coprime) {a b : ℤ}
    (h : ∀ m ∈ s, a ≡ b [ZMOD m])
    (ha₁ : -((∏ m ∈ s, m : ℕ) : ℤ) < 2 * a) (ha₂ : 2 * a ≤ ((∏ m ∈ s, m : ℕ) : ℤ))
    (hb₁ : -((∏ m ∈ s, m : ℕ) : ℤ) < 2 * b) (hb₂ : 2 * b ≤ ((∏ m ∈ s, m : ℕ) : ℤ)) : a = b := by
  refine eq_of_modEq_window (Int.modEq_iff_dvd.mpr ?_) ha₁ ha₂ hb₁ hb₂
  rw [Nat.cast_prod]
  exact Finset.prod_dvd_of_coprime
    (co.mono' fun m n hmn => (Nat.isCoprime_iff_coprime.mpr hmn : IsCoprime (m : ℤ) n))
    fun m hm => Int.modEq_iff_dvd.mp (h m hm)

/-- **Symmetric CRT, finset form, `|2c| < M`.** -/
theorem eq_of_modEq_finset_abs {s : Finset ℕ} (co : (s : Set ℕ).Pairwise Nat.Coprime) {a b : ℤ}
    (h : ∀ m ∈ s, a ≡ b [ZMOD m])
    (ha : |2 * a| < ((∏ m ∈ s, m : ℕ) : ℤ)) (hb : |2 * b| < ((∏ m ∈ s, m : ℕ) : ℤ)) : a = b := by
  rw [abs_lt] at ha hb
  exact eq_of_modEq_finset co h ha.1 ha.2.le hb.1 hb.2.le

/-- Distinct primes are pairwise coprime (list form). -/
theorem pairwise_coprime_of_primes {ps : List ℕ} (hp : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) :
    ps.Pairwise Nat.Coprime :=
  hnd.imp_of_mem fun ha hb hne => (Nat.coprime_primes (hp _ ha) (hp _ hb)).mpr hne

/-- Distinct primes are pairwise coprime (finset form). -/
theorem set_pairwise_coprime_of_primes {s : Finset ℕ} (hp : ∀ p ∈ s, p.Prime) :
    (s : Set ℕ).Pairwise Nat.Coprime :=
  fun _ ha _ hb hne => (Nat.coprime_primes (hp _ ha) (hp _ hb)).mpr hne

/-! ## 2. The lifting formula of `crt_pair` -/

/-- Python's three-argument `pow(b, e, m)`: binary exponentiation modulo `m`, never forming `b ^ e`.  It is what
makes the mirror below executable at the solver's 31-bit primes (`Mi ^ (pi - 2)` itself would have billions of
digits); `powMod_eq` says it is `b ^ e % m`. -/
def powMod (b m : ℕ) : ℕ → ℕ
  | 0 => 1 % m
  | e + 1 =>
    let h := powMod b m ((e + 1) / 2)
    if (e + 1) % 2 = 0 then h * h % m else h * h % m * b % m
decreasing_by omega

theorem powMod_eq (b m e : ℕ) : powMod b m e = b ^ e % m := by
  induction e using Nat.strong_induction_on with
  | _ e ih =>
    match e with
    | 0 => simp [powMod]
    | e + 1 =>
      rw [powMod, ih ((e + 1) / 2) (by omega)]
      split_ifs with hev
      · have hk : e + 1 = 2 * ((e + 1) / 2) := by omega
        conv_rhs => rw [hk, pow_mul', sq]
        rw [← Nat.mul_mod]
      · have hk : e + 1 = 2 * ((e + 1) / 2) + 1 := by omega
        conv_rhs => rw [hk, pow_succ, pow_mul', sq]
        rw [← Nat.mul_mod, Nat.mul_mod (b ^ ((e + 1) / 2) * b ^ ((e + 1) / 2)) b m,
          Nat.mul_mod (b ^ ((e + 1) / 2) * b ^ ((e + 1) / 2) % m) b m, Nat.mod_mod]

/-- One pass of `crt_pair`'s loop body, for the pair `(r, pi)`:
```
Mi = Mtot // pi; yi = pow(Mi, pi - 2, pi); out = out + r * (Mi * yi)
```
returns the summand `r * (Mi * yi)`. -/
def crtTerm (Mtot : ℕ) (rp : ℤ × ℕ) : ℤ :=
  let r := rp.1
  let pi := rp.2
  let Mi := Mtot / pi
  let yi := powMod Mi pi (pi - 2)
  r * ((Mi * yi : ℕ) : ℤ)

/-- `crtTerm` with `pow(Mi, pi - 2, pi)` written as `Mi ^ (pi - 2) % pi`. -/
theorem crtTerm_eq (Mtot : ℕ) (r : ℤ) (pi : ℕ) :
    crtTerm Mtot (r, pi) = r * (((Mtot / pi) * ((Mtot / pi) ^ (pi - 2) % pi) : ℕ) : ℤ) := by
  simp only [crtTerm, powMod_eq]

/-- `crt_pair(residues, primes)` for one cell:
```
Mtot = reduce(lambda a, b: a * b, primes)
for r, pi in zip(residues, primes): ... out = out + r * (Mi * yi)
return out % Mtot, Mtot
```
-/
def crtPair (residues : List ℤ) (primes : List ℕ) : ℤ × ℕ :=
  let Mtot := primes.prod
  let out := (residues.zip primes).foldl (fun out rp => out + crtTerm Mtot rp) 0
  (out % (Mtot : ℤ), Mtot)

theorem foldl_add_eq {α : Type*} (f : α → ℤ) (l : List α) (a : ℤ) :
    l.foldl (fun out x => out + f x) a = a + (l.map f).sum := by
  induction l generalizing a with
  | nil => simp
  | cons x l ih => rw [List.foldl_cons, ih, List.map_cons, List.sum_cons]; ring

theorem crtPair_fst (residues : List ℤ) (primes : List ℕ) :
    (crtPair residues primes).1 =
      (((residues.zip primes).map (crtTerm primes.prod)).sum) % (primes.prod : ℤ) := by
  simp only [crtPair, foldl_add_eq, zero_add]

@[simp] theorem crtPair_snd (residues : List ℤ) (primes : List ℕ) :
    (crtPair residues primes).2 = primes.prod := rfl

/-- `Mtot // q` is the product of the other moduli, so every other prime `p` divides it. -/
theorem dvd_prod_div {ps : List ℕ} {p q : ℕ} (hp : p ∈ ps) (hq : q ∈ ps) (hq0 : 0 < q) (hne : p ≠ q) :
    p ∣ ps.prod / q := by
  rw [← List.prod_erase hq, Nat.mul_div_cancel_left _ hq0]
  exact List.dvd_prod ((List.mem_erase_of_ne hne).mpr hp)

/-- For distinct primes, `p ∤ Mtot // p`. -/
theorem coprime_prod_div {ps : List ℕ} (hps : ∀ q ∈ ps, q.Prime) (hnd : ps.Nodup) {p : ℕ}
    (hp : p ∈ ps) : Nat.Coprime (ps.prod / p) p := by
  have hpp := hps p hp
  rw [← List.prod_erase hp, Nat.mul_div_cancel_left _ hpp.pos, Nat.coprime_comm,
    Nat.Prime.coprime_iff_not_dvd hpp]
  intro hdvd
  obtain ⟨q, hq, hpq⟩ := (Prime.dvd_prod_iff hpp.prime).mp hdvd
  have hqp := hps q (List.mem_of_mem_erase hq)
  exact hnd.not_mem_erase ((Nat.prime_dvd_prime_iff_eq hpp hqp).mp hpq ▸ hq)

/-- A summand modulo its own prime: `r * (Mi * yi) ≡ r`, since `Mi * Mi ^ (p - 2) = Mi ^ (p - 1) ≡ 1` (Fermat). -/
theorem crtTerm_self {ps : List ℕ} (hps : ∀ q ∈ ps, q.Prime) (hnd : ps.Nodup) {p : ℕ} (hp : p ∈ ps)
    (r : ℤ) : crtTerm ps.prod (r, p) ≡ r [ZMOD p] := by
  have hpp := hps p hp
  rw [crtTerm_eq]
  have hco := coprime_prod_div hps hnd hp
  generalize ps.prod / p = Mi at hco ⊢
  have hpow : Mi * Mi ^ (p - 2) = Mi ^ (p - 1) := by
    rw [← pow_succ']
    congr 1
    have := hpp.two_le
    omega
  have h1 : Mi * (Mi ^ (p - 2) % p) ≡ 1 [MOD p] :=
    ((Nat.mod_modEq _ _).mul_left Mi).trans (hpow ▸ Nat.ModEq.pow_card_sub_one_eq_one hpp hco)
  have h2 : ((Mi * (Mi ^ (p - 2) % p) : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD p] :=
    Int.natCast_modEq_iff.mpr h1
  simpa using h2.mul_left r

/-- A summand modulo another prime vanishes: `p ∣ Mtot // q` for `p ≠ q`. -/
theorem crtTerm_other {ps : List ℕ} (hps : ∀ q ∈ ps, q.Prime) {p q : ℕ} (hp : p ∈ ps) (hq : q ∈ ps)
    (hne : p ≠ q) (r : ℤ) : (p : ℤ) ∣ crtTerm ps.prod (r, q) := by
  rw [crtTerm_eq]
  exact Dvd.dvd.mul_left
    (Int.natCast_dvd_natCast.mpr (Dvd.dvd.mul_right (dvd_prod_div hp hq (hps q hq).pos hne) _)) r

/-- The loop's sum is congruent to each residue modulo its own prime. -/
theorem sum_crtTerm_modEq {L : List (ℤ × ℕ)} (hps : ∀ q ∈ L.map Prod.snd, q.Prime)
    (hnd : (L.map Prod.snd).Nodup) {rp : ℤ × ℕ} (hrp : rp ∈ L) :
    (L.map (crtTerm (L.map Prod.snd).prod)).sum ≡ rp.1 [ZMOD rp.2] := by
  obtain ⟨r, p⟩ := rp
  have hp : p ∈ L.map Prod.snd := List.mem_map.mpr ⟨_, hrp, rfl⟩
  have hother : ∀ x ∈ L, x.2 ≠ p → (p : ℤ) ∣ crtTerm (L.map Prod.snd).prod x := by
    rintro ⟨r', q⟩ hx hne
    exact crtTerm_other hps hp (List.mem_map.mpr ⟨_, hx, rfl⟩) (Ne.symm hne) r'
  have hself := crtTerm_self hps hnd hp r
  have hnd' := hnd
  obtain ⟨L₁, L₂, hL⟩ := List.mem_iff_append.mp hrp
  rw [hL, List.map_append, List.map_cons, List.nodup_middle, List.nodup_cons] at hnd'
  generalize (L.map Prod.snd).prod = M at hother hself ⊢
  have hzero : ∀ l : List (ℤ × ℕ), (∀ x ∈ l, x ∈ L ∧ x.2 ≠ p) →
      (l.map (crtTerm M)).sum ≡ 0 [ZMOD p] := by
    intro l hl
    refine Int.modEq_zero_iff_dvd.mpr (List.dvd_sum ?_)
    intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact hother x (hl x hx).1 (hl x hx).2
  have h1 := hzero L₁ fun x hx =>
    ⟨by rw [hL]; exact List.mem_append_left _ hx,
     fun h => hnd'.1 (List.mem_append_left _ (List.mem_map.mpr ⟨x, hx, h⟩))⟩
  have h2 := hzero L₂ fun x hx =>
    ⟨by rw [hL]; exact List.mem_append_right _ (List.mem_cons_of_mem _ hx),
     fun h => hnd'.1 (List.mem_append_right _ (List.mem_map.mpr ⟨x, hx, h⟩))⟩
  rw [hL, List.map_append, List.map_cons, List.sum_append, List.sum_cons]
  simpa using h1.add (hself.add h2)

theorem map_snd_zip_eq {residues : List ℤ} {primes : List ℕ} (hlen : residues.length = primes.length) :
    (residues.zip primes).map Prod.snd = primes :=
  List.map_snd_zip (by omega)

/-- **`crt_pair` lifts correctly**: for distinct primes, its output is `≡ r_i (mod p_i)` for every pair
`(r_i, p_i)` it zips. -/
theorem crtPair_modEq {residues : List ℤ} {primes : List ℕ} (hlen : residues.length = primes.length)
    (hps : ∀ p ∈ primes, p.Prime) (hnd : primes.Nodup) :
    ∀ rp ∈ residues.zip primes, (crtPair residues primes).1 ≡ rp.1 [ZMOD rp.2] := by
  intro rp hrp
  have hm := map_snd_zip_eq hlen
  have hp : rp.2 ∈ primes := by rw [← hm]; exact List.mem_map.mpr ⟨rp, hrp, rfl⟩
  rw [crtPair_fst]
  refine (Int.ModEq.of_dvd (Int.natCast_dvd_natCast.mpr (List.dvd_prod hp)) (Int.mod_modEq _ _)).trans ?_
  have := sum_crtTerm_modEq (L := residues.zip primes) (by rw [hm]; exact hps) (by rw [hm]; exact hnd) hrp
  rwa [hm] at this

/-- The same, by index: `crt_pair(...) ≡ residues[i] (mod primes[i])`. -/
theorem crtPair_modEq_getElem {residues : List ℤ} {primes : List ℕ}
    (hlen : residues.length = primes.length) (hps : ∀ p ∈ primes, p.Prime) (hnd : primes.Nodup)
    (i : ℕ) (hi : i < primes.length) :
    (crtPair residues primes).1 ≡ residues[i]'(by omega) [ZMOD primes[i]] := by
  have hz : i < (residues.zip primes).length := by simp only [List.length_zip]; omega
  simpa [List.getElem_zip] using crtPair_modEq hlen hps hnd _ (List.getElem_mem hz)

theorem prod_pos_of_primes {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) : 0 < ps.prod :=
  List.prod_pos fun p hp => (hps p hp).pos

/-- `out % Mtot ≥ 0`. -/
theorem crtPair_nonneg (residues : List ℤ) {primes : List ℕ} (hps : ∀ p ∈ primes, p.Prime) :
    0 ≤ (crtPair residues primes).1 := by
  rw [crtPair_fst]
  exact Int.emod_nonneg _ (by have := prod_pos_of_primes hps; omega)

/-- `out % Mtot < Mtot`. -/
theorem crtPair_lt (residues : List ℤ) {primes : List ℕ} (hps : ∀ p ∈ primes, p.Prime) :
    (crtPair residues primes).1 < primes.prod := by
  rw [crtPair_fst]
  exact Int.emod_lt_of_pos _ (by exact_mod_cast prod_pos_of_primes hps)

/-! ## 3. The symmetric lift -/

/-- `(x - Mtot) if x > Mtot // 2 else x`: read `x ∈ [0, Mtot)` in `(-Mtot/2, Mtot/2]`.  The same expression is
`qhsolve.py` line 383, where it is only the placeholder for a failed `ratrec` (see the module docstring). -/
def symLift (x : ℤ) (Mtot : ℕ) : ℤ := if x > (Mtot : ℤ) / 2 then x - Mtot else x

theorem symLift_modEq (x : ℤ) (M : ℕ) : symLift x M ≡ x [ZMOD M] := by
  unfold symLift
  split_ifs
  · exact Int.modEq_iff_dvd.mpr ⟨1, by ring⟩
  · exact Int.ModEq.refl _

theorem symLift_window {x : ℤ} {M : ℕ} (h0 : 0 ≤ x) (hM : x < M) :
    -(M : ℤ) < 2 * symLift x M ∧ 2 * symLift x M ≤ M := by
  unfold symLift
  split_ifs <;> omega

/-- **The symmetric lift recovers `c`.**  If every residue fed to `crt_pair` is `≡ c` modulo its prime, the primes
are distinct, and `-Mtot < 2c ≤ Mtot`, then the symmetric reading of the lift is `c` itself. -/
theorem symLift_crtPair_eq {residues : List ℤ} {primes : List ℕ} (hlen : residues.length = primes.length)
    (hps : ∀ p ∈ primes, p.Prime) (hnd : primes.Nodup) {c : ℤ}
    (hc₁ : -(primes.prod : ℤ) < 2 * c) (hc₂ : 2 * c ≤ primes.prod)
    (hres : ∀ rp ∈ residues.zip primes, rp.1 ≡ c [ZMOD rp.2]) :
    symLift (crtPair residues primes).1 (crtPair residues primes).2 = c := by
  rw [crtPair_snd]
  have hw := symLift_window (crtPair_nonneg residues hps) (crtPair_lt residues hps)
  refine eq_of_modEq_list (pairwise_coprime_of_primes hps hnd) ?_ hw.1 hw.2 hc₁ hc₂
  intro m hm
  have hdvd : ((m : ℕ) : ℤ) ∣ (primes.prod : ℤ) := Int.natCast_dvd_natCast.mpr (List.dvd_prod hm)
  rw [← map_snd_zip_eq hlen] at hm
  obtain ⟨rp, hrp, rfl⟩ := List.mem_map.mp hm
  exact ((symLift_modEq _ _).of_dvd hdvd).trans ((crtPair_modEq hlen hps hnd rp hrp).trans (hres rp hrp))

/-- The same with `|2c| < Mtot`. -/
theorem symLift_crtPair_eq_abs {residues : List ℤ} {primes : List ℕ}
    (hlen : residues.length = primes.length) (hps : ∀ p ∈ primes, p.Prime) (hnd : primes.Nodup) {c : ℤ}
    (hc : |2 * c| < primes.prod) (hres : ∀ rp ∈ residues.zip primes, rp.1 ≡ c [ZMOD rp.2]) :
    symLift (crtPair residues primes).1 (crtPair residues primes).2 = c := by
  rw [abs_lt] at hc
  exact symLift_crtPair_eq hlen hps hnd hc.1 hc.2.le hres

theorem mem_zip_map_self {α β : Type*} (f : α → β) (l : List α) :
    ∀ rp ∈ (l.map f).zip l, rp.1 = f rp.2 := by
  induction l with
  | nil => simp
  | cons a l ih =>
    intro rp hrp
    rw [List.map_cons, List.zip_cons_cons, List.mem_cons] at hrp
    rcases hrp with rfl | h
    · rfl
    · exact ih rp h

/-- **End to end**: feeding `crt_pair` the residues `c mod p_i` of an integer with `|2c| < ∏ p_i` and reading the
result symmetrically returns `c`. -/
theorem symLift_crtPair_map_emod {primes : List ℕ} (hps : ∀ p ∈ primes, p.Prime) (hnd : primes.Nodup)
    {c : ℤ} (hc : |2 * c| < primes.prod) :
    symLift (crtPair (primes.map fun p : ℕ => c % (p : ℤ)) primes).1 primes.prod = c := by
  refine symLift_crtPair_eq_abs (by simp) hps hnd hc fun rp hrp => ?_
  rw [mem_zip_map_self _ primes rp hrp]
  exact Int.mod_modEq _ _

/-! ## 4. Agreement with Mathlib's `Nat.chineseRemainderOfList` -/

/-- Two integers in `[0, M)` congruent modulo `M` are equal. -/
theorem eq_of_modEq_of_mem_Ico {M a b : ℤ} (h : a ≡ b [ZMOD M])
    (ha₀ : 0 ≤ a) (ha : a < M) (hb₀ : 0 ≤ b) (hb : b < M) : a = b := by
  have : b - a = 0 :=
    Int.eq_zero_of_abs_lt_dvd (Int.modEq_iff_dvd.mp h) (by rw [abs_lt]; constructor <;> omega)
  omega

/-- On natural residues, `crt_pair`'s formula computes the same number as Mathlib's recursive
`Nat.chineseRemainderOfList` over the zipped pairs. -/
theorem crtPair_eq_chineseRemainderOfList {residues primes : List ℕ}
    (hlen : residues.length = primes.length) (hps : ∀ p ∈ primes, p.Prime) (hnd : primes.Nodup)
    (co : (residues.zip primes).Pairwise (Function.onFun Nat.Coprime Prod.snd)) :
    (crtPair (residues.map (↑)) primes).1 =
      ((Nat.chineseRemainderOfList Prod.fst Prod.snd (residues.zip primes) co : ℕ) : ℤ) := by
  have hm : (residues.zip primes).map Prod.snd = primes := List.map_snd_zip (by omega)
  have hlen' : (residues.map ((↑) : ℕ → ℤ)).length = primes.length := by simp [hlen]
  have hk : (Nat.chineseRemainderOfList Prod.fst Prod.snd (residues.zip primes) co : ℕ) < primes.prod := by
    have := Nat.chineseRemainderOfList_lt_prod Prod.fst Prod.snd _ co fun i hi =>
      (hps i.2 (by rw [← hm]; exact List.mem_map.mpr ⟨i, hi, rfl⟩)).ne_zero
    rwa [hm] at this
  refine eq_of_modEq_of_mem_Ico (M := primes.prod)
    (modEq_list_prod (pairwise_coprime_of_primes hps hnd) ?_)
    (crtPair_nonneg _ hps) (crtPair_lt _ hps) (by positivity) (by exact_mod_cast hk)
  intro m hm'
  rw [← hm] at hm'
  obtain ⟨rp, hrp, rfl⟩ := List.mem_map.mp hm'
  have h1 : (crtPair (residues.map (↑)) primes).1 ≡ ((rp.1 : ℕ) : ℤ) [ZMOD rp.2] := by
    refine crtPair_modEq hlen' hps hnd (((rp.1 : ℕ) : ℤ), rp.2) ?_
    rw [List.zip_map_left]
    exact List.mem_map.mpr ⟨rp, hrp, rfl⟩
  have h2 := Int.natCast_modEq_iff.mpr
    ((Nat.chineseRemainderOfList Prod.fst Prod.snd (residues.zip primes) co).prop rp hrp)
  exact h1.trans h2.symm

/-- Distinct primes give the coprimality hypothesis of `crtPair_eq_chineseRemainderOfList`. -/
theorem zip_pairwise_coprime {residues primes : List ℕ} (hlen : residues.length = primes.length)
    (hps : ∀ p ∈ primes, p.Prime) (hnd : primes.Nodup) :
    (residues.zip primes).Pairwise (Function.onFun Nat.Coprime Prod.snd) := by
  have hm : (residues.zip primes).map Prod.snd = primes := List.map_snd_zip (by omega)
  have := pairwise_coprime_of_primes hps hnd
  rw [← hm, List.pairwise_map] at this
  exact this

end JonesRec.Recon

#print axioms JonesRec.Recon.eq_of_modEq_list
#print axioms JonesRec.Recon.eq_of_modEq_list_abs
#print axioms JonesRec.Recon.eq_of_modEq_finset
#print axioms JonesRec.Recon.eq_of_modEq_finset_abs
#print axioms JonesRec.Recon.crtPair_modEq
#print axioms JonesRec.Recon.crtPair_modEq_getElem
#print axioms JonesRec.Recon.crtPair_nonneg
#print axioms JonesRec.Recon.crtPair_lt
#print axioms JonesRec.Recon.symLift_crtPair_eq
#print axioms JonesRec.Recon.symLift_crtPair_eq_abs
#print axioms JonesRec.Recon.symLift_crtPair_map_emod
#print axioms JonesRec.Recon.crtPair_eq_chineseRemainderOfList
#print axioms JonesRec.Recon.zip_pairwise_coprime
