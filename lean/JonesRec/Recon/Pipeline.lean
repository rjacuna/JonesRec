import JonesRec.Recon.LaurentInterp
import JonesRec.Recon.CRT
import JonesRec.Recon.Wang
import JonesRec.Engine.Algorithm

/-!
# The reconstruction chain, end to end

The three files before this one state, one at a time, the steps the Python uses to turn values modulo primes into
integers or rationals: per-prime interpolation (`LaurentInterp.lean`), Chinese remaindering (`CRT.lean`) and rational
reconstruction (`Wang.lean`).  This file composes them.  §1 is the chain of `aj/qhsolve.py` for the coefficients of
a recurrence; §2 is the chain of `skein/modjones.py` for the coefficients of the Jones polynomial (`interpolate_window`
at each prime, then `crt_lift`, which is `crt_pair` followed by the symmetric lift).

* **`crt_pair` then `ratrec` (§1).**  For distinct odd primes `p_i`, residues `r_i` with `b * r_i ≡ a (mod p_i)`,
  `gcd(a, b) = 1`, `|a| ≤ bound` and `0 < b ≤ bound` (`bound = isqrt (∏ p_i // 2)`), `ratrec` of the CRT lift
  returns exactly `(a, b)` (`ratrec_crtPair`), and so does the pre-fix `ratrecUnchecked` (`ratrecUnchecked_crtPair`).
  Conversely a checked success is consistent with every prime's residue and has `p_i ∤ b`
  (`ratrec_crtPair_sound`).  This is the step `reconstruct_operator` relies on.
* **`J_K(N)` from engine values (§2).**  `JonesLaurent w n J lo len` is the hypothesis that `J_K(N)/[N]` for the
  braid word `w`, `N = n + 1`, is an integral Laurent polynomial `J ∈ ℤ[T;T⁻¹]` with exponents in
  `[lo, lo + len)`, and that the engine's value `Engine.jones g w n` at a generic unit `g` of `GF(p)` is `J`
  specialised at `g`.  Under it, the vector the band Vandermonde solve returns at one prime is `J`'s coefficient
  vector mod `p` (`jones_solve_eq_coeff`), and the symmetric reading of the CRT lift over several primes is `J`'s
  integer coefficient itself, once `|2 c| < ∏ p_i` (`jones_coeff_of_crt`).  That closes the chain from engine values
  to integer coefficients with the one named hypothesis.

**Where the hypothesis is proved, and what is still not covered.**  For every 3-braid knot word, `JonesLaurent` is a
theorem: `JonesSound.lean` proves it (`jonesLaurent`) for the integral Laurent polynomial `jonesPoly w n` of
`Integrality.lean` on the band `[-R, R]`, `R = jonesRadius w n`, and `jones_coeff_of_crt_knot` there is
`jones_coeff_of_crt` with it supplied.  (It stays a named hypothesis here because that file builds on this one.)
`skein/modjones.py` as written does not meet the conditions of that theorem, so its output is not certified by it:
it interpolates in `q = A⁻⁴` rather than in `A`, on Le's degree window rather than a proved band, excludes only
points with `[k] = 0` for `k ≤ 3N + 3` rather than asking `EngineGeneric`, and stops adding primes when two
successive CRT lifts agree rather than once `∏ p > 2 · jonesCoeffBound w n`.  `JonesSound.lean` gives the numbers.
`EngineGeneric` is the genericity condition of `TLC.TLCat.jones_eq_klJones_of_qint`; at a non-generic point the
Lean engine (where `x / 0 = 0`) can return a wrong value.
-/

namespace JonesRec.Recon

open LaurentPolynomial
open scoped Matrix

/-! ## 1. `crt_pair` followed by `ratrec` -/

theorem prod_odd_of_primes {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (h2 : ∀ p ∈ ps, p ≠ 2) :
    Odd ((ps.prod : ℕ) : ℤ) := by
  rw [Int.odd_coe_nat]
  induction ps with
  | nil => exact odd_one
  | cons p ps ih =>
    rw [List.prod_cons]
    exact ((hps p List.mem_cons_self).odd_of_ne_two (h2 p List.mem_cons_self)).mul
      (ih (fun q hq => hps q (List.mem_cons_of_mem _ hq)) (fun q hq => h2 q (List.mem_cons_of_mem _ hq)))

/-- Residues of `a / b` at each prime give `a ≡ b * x` modulo the product, for `x` the CRT lift. -/
theorem modEq_prod_crtPair {rs : List ℤ} {ps : List ℕ} (hlen : rs.length = ps.length)
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) {a b : ℤ}
    (hres : ∀ rp ∈ rs.zip ps, b * rp.1 ≡ a [ZMOD rp.2]) :
    a ≡ b * (crtPair rs ps).1 [ZMOD ps.prod] := by
  refine modEq_list_prod (pairwise_coprime_of_primes hps hnd) fun m hm => ?_
  rw [← map_snd_zip_eq hlen] at hm
  obtain ⟨rp, hrp, rfl⟩ := List.mem_map.mp hm
  exact (hres rp hrp).symm.trans ((crtPair_modEq hlen hps hnd rp hrp).symm.mul_left b)

/-- **`crt_pair` then `ratrecUnchecked` recovers `a / b`**: distinct odd primes, `b * r_i ≡ a (mod p_i)`, `gcd(a, b) = 1`,
`|a| ≤ bound`, `0 < b ≤ bound`. -/
theorem ratrecUnchecked_crtPair {rs : List ℤ} {ps : List ℕ} (hlen : rs.length = ps.length)
    (hps : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p ≠ 2) (hnd : ps.Nodup) {a b : ℤ}
    (hres : ∀ rp ∈ rs.zip ps, b * rp.1 ≡ a [ZMOD rp.2]) (hg : Int.gcd a b = 1)
    (ha : |a| ≤ ratrecBound ps.prod) (hb0 : 0 < b) (hb : b ≤ ratrecBound ps.prod) :
    ratrecUnchecked (crtPair rs ps).1 ps.prod = some (a, b) :=
  ratrecUnchecked_complete_of_odd (by exact_mod_cast prod_pos_of_primes hps) (prod_odd_of_primes hps hodd)
    (modEq_prod_crtPair hlen hps hnd hres) ha hb0 hb hg

/-- The same for the checked reconstruction. -/
theorem ratrec_crtPair {rs : List ℤ} {ps : List ℕ} (hlen : rs.length = ps.length)
    (hps : ∀ p ∈ ps, p.Prime) (hodd : ∀ p ∈ ps, p ≠ 2) (hnd : ps.Nodup) {a b : ℤ}
    (hres : ∀ rp ∈ rs.zip ps, b * rp.1 ≡ a [ZMOD rp.2]) (hg : Int.gcd a b = 1)
    (ha : |a| ≤ ratrecBound ps.prod) (hb0 : 0 < b) (hb : b ≤ ratrecBound ps.prod) :
    ratrec (crtPair rs ps).1 ps.prod = some (a, b) :=
  ratrec_complete_of_odd (by exact_mod_cast prod_pos_of_primes hps) (prod_odd_of_primes hps hodd)
    (modEq_prod_crtPair hlen hps hnd hres) ha hb0 hb hg

/-- **A checked success is consistent with every prime**: `b * r_i ≡ a (mod p_i)`, `p_i ∤ b`, and `a / b` is
reduced. -/
theorem ratrec_crtPair_sound {rs : List ℤ} {ps : List ℕ} (hlen : rs.length = ps.length)
    (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) {a b : ℤ}
    (h : ratrec (crtPair rs ps).1 ps.prod = some (a, b)) :
    Int.gcd a b = 1 ∧ ∀ rp ∈ rs.zip ps, b * rp.1 ≡ a [ZMOD rp.2] ∧ ¬ (rp.2 : ℤ) ∣ b := by
  obtain ⟨-, -, -, hab, hcop, hg⟩ :=
    ratrec_sound (by exact_mod_cast prod_pos_of_primes hps) h
  refine ⟨hg, fun rp hrp => ⟨?_, ?_⟩⟩
  · have hp : rp.2 ∈ ps := (List.of_mem_zip hrp).2
    have hdvd : (rp.2 : ℤ) ∣ (ps.prod : ℕ) := Int.natCast_dvd_natCast.mpr (List.dvd_prod hp)
    exact ((crtPair_modEq hlen hps hnd rp hrp).mul_left b).symm.trans (hab.of_dvd hdvd).symm
  · intro hb
    have hp : rp.2 ∈ ps := (List.of_mem_zip hrp).2
    have hdvd : (rp.2 : ℤ) ∣ (ps.prod : ℕ) := Int.natCast_dvd_natCast.mpr (List.dvd_prod hp)
    have hu : IsUnit (rp.2 : ℤ) := hcop.isUnit_of_dvd' hb hdvd
    have := (hps rp.2 hp).one_lt
    rw [Int.isUnit_iff] at hu
    omega

/-! ## 2. `J_K(N)`: from engine values to integer coefficients -/

/-- The engine's genericity condition at `A` for colour `n`: `[1], …, [30n+8] ≠ 0`, as in
`TLC.TLCat.jones_eq_klJones_of_qint`. -/
def EngineGeneric {K : Type*} [Field K] (A : K) (n : ℕ) : Prop :=
  ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0

/-- **The integrality hypothesis (not proved here).**  `J_K(N)/[N]` of the 3-braid word `w`, `N = n + 1`, is the
integral Laurent polynomial `J` with exponents in `[lo, lo + len)`, and at every generic unit `g` of every `GF(p)`
the engine's value is `J` specialised at `g`. -/
structure JonesLaurent (w : List ℤ) (n : ℕ) (J : ℤ[T;T⁻¹]) (lo : ℤ) (len : ℕ) : Prop where
  band : InBand J lo len
  spec : ∀ (p : ℕ) [Fact p.Prime] (g : (ZMod p)ˣ), EngineGeneric (g : ZMod p) n →
    Engine.jones (g : ZMod p) w n = eval₂ (Int.castRingHom (ZMod p)) g J

/-- **One prime**: the band Vandermonde solve on `m ≥ len` distinct generic units, fed the engine's values,
returns `J`'s coefficients mod `p`. -/
theorem jones_solve_eq_coeff {w : List ℤ} {n : ℕ} {J : ℤ[T;T⁻¹]} {lo : ℤ} {len : ℕ}
    (hJ : JonesLaurent w n J lo len) (p : ℕ) [Fact p.Prime] {m : ℕ} {q : Fin m → (ZMod p)ˣ}
    (hq : Function.Injective q) (hgood : ∀ i, EngineGeneric (q i : ZMod p) n) (hm : len ≤ m)
    {c : Fin len → ZMod p} (hc : bandVandermonde lo q *ᵥ c = fun i => Engine.jones (q i : ZMod p) w n)
    (t : Fin len) : c t = (J.coeff (lo + (t : ℕ)) : ZMod p) :=
  bandVandermonde_solve_eq_coeff_zmod hJ.band hq hm
    (hc.trans (funext fun i => hJ.spec p (q i) (hgood i))) t

/-- CRT of residues that are those of an integer `c`, read symmetrically, is `c` once `|2c| < ∏ p_i`. -/
theorem symLift_crtPair_of_zmod {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup) (res : ℕ → ℤ)
    {c : ℤ} (hres : ∀ p ∈ ps, (res p : ZMod p) = (c : ZMod p)) (hc : |2 * c| < ps.prod) :
    symLift (crtPair (ps.map res) ps).1 ps.prod = c := by
  refine symLift_crtPair_eq_abs (by simp) hps hnd hc fun rp hrp => ?_
  rw [mem_zip_map_self res ps rp hrp]
  exact (ZMod.intCast_eq_intCast_iff _ _ _).mp (hres rp.2 (List.of_mem_zip hrp).2)

/-- **Several primes, end to end**: per prime, the solve on distinct generic units fed the engine's values; the
residues (as `0 ≤ r < p`) lifted by `crt_pair` and read symmetrically give `J`'s integer coefficient, once
`|2 c| < ∏ p_i`. -/
theorem jones_coeff_of_crt {w : List ℤ} {n : ℕ} {J : ℤ[T;T⁻¹]} {lo : ℤ} {len : ℕ}
    (hJ : JonesLaurent w n J lo len) {ps : List ℕ} (hps : ∀ p ∈ ps, p.Prime) (hnd : ps.Nodup)
    (m : ℕ → ℕ) (q : ∀ p, Fin (m p) → (ZMod p)ˣ) (hq : ∀ p ∈ ps, Function.Injective (q p))
    (hgood : ∀ p [Fact p.Prime], p ∈ ps → ∀ i, EngineGeneric (q p i : ZMod p) n)
    (hm : ∀ p ∈ ps, len ≤ m p)
    (c : ∀ p, Fin len → ZMod p)
    (hc : ∀ p [Fact p.Prime], p ∈ ps →
      bandVandermonde lo (q p) *ᵥ c p = fun i => Engine.jones (q p i : ZMod p) w n)
    (t : Fin len) (hbig : |2 * J.coeff (lo + (t : ℕ))| < ps.prod) :
    symLift (crtPair (ps.map fun p => ((c p t).val : ℤ)) ps).1 ps.prod = J.coeff (lo + (t : ℕ)) := by
  refine symLift_crtPair_of_zmod hps hnd _ (fun p hp => ?_) hbig
  haveI : Fact p.Prime := ⟨hps p hp⟩
  rw [Int.cast_natCast, ZMod.natCast_zmod_val]
  exact jones_solve_eq_coeff hJ p (hq p hp) (hgood p hp) (hm p hp) (hc p hp) t

end JonesRec.Recon

#print axioms JonesRec.Recon.ratrecUnchecked_crtPair
#print axioms JonesRec.Recon.ratrec_crtPair
#print axioms JonesRec.Recon.ratrec_crtPair_sound
#print axioms JonesRec.Recon.jones_solve_eq_coeff
#print axioms JonesRec.Recon.symLift_crtPair_of_zmod
#print axioms JonesRec.Recon.jones_coeff_of_crt
