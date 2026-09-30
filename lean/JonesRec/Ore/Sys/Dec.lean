import JonesRec.Ore.Sys.Cert

/-!
# The system route: the class degree, decidably (S8, part 4)

`ClassDegOK` quantifies over every `t ∈ ℤ` with `φ(S∞) = φ0 ρ g^t`.  For `|g| ≥ 2` that `t` is unique and found by a
bounded search (`qlog`, `qlog_spec`), so the class degree is the computable `classD` (the maximum of
`deg D + μ + δ(S∞) + t` over the compatible `S∞`, `-1` if there is none: `mincert_check.regenerate_classes`), and
`DegOK` follows from the decidable `DegDec` (`classD ≤` the certificate's `d` for every regenerated class) plus the
decidable `EdgeOK` (edge factors monic with nonzero constant term): `degOK_of_degDec`.

**Headlines** (namespace `JonesRec.Ore.Sys`).
* `qlog`, **`qlog_spec`** (the `q`-logarithm is exact for `|g| ≥ 2`), `lmax`, `le_lmax`.
* `SysCert.contrib`, `SysCert.classD`, **`SysCert.EdgeOK`**, `SysCert.DegDec`, `rootProdOf_ne_zero`,
  `rhoOf_ne_zero`.
* **`degOK_of_degDec`**, **`no_rightFactor_of_sysCert_dec`**: the certificate theorem with the decidable checks
  `CanOK`, `EdgeOK`, `DegDec` (closed `Prop`s about the certificate data, provable by `decide +kernel`).

Landed from the L7 pilot S8 (`S8Dec.lean`).  One change (CRIT M5): `EdgeOK` now covers the factors of `rootsoo` as
well as those of `roots0`, and also asks that they be monic (last coefficient `1`), which the edge theorems at `∞`
(`Sys/EdgeDg.lean`'s `edgeDataInf`) need; `degOK_of_degDec` uses only its `roots0` part (one line of its proof
changed; no statement changed).
-/

namespace JonesRec.Ore.Sys

open Polynomial JonesRec.Ore

/-- `t` with `g^t = r` (`|g| ≥ 2`), by search over `-log₂ (den r) ≤ t ≤ log₂ |num r|`. -/
def qlog (g : ℤ) (r : ℚ) : Option ℤ :=
  ((List.range (Nat.log2 r.den + Nat.log2 r.num.natAbs + 1)).map
    fun i : ℕ => (i : ℤ) - ((Nat.log2 r.den : ℕ) : ℤ)).find? fun t => (g : ℚ) ^ t == r

lemma abs_le_num (r : ℚ) : |r| ≤ (r.num.natAbs : ℚ) := by
  conv_lhs => rw [← Rat.num_div_den r]
  rw [abs_div, Nat.abs_cast, Nat.cast_natAbs, Int.cast_abs]
  exact div_le_self (abs_nonneg _) (by exact_mod_cast r.den_pos)

lemma abs_inv_le_den {r : ℚ} (hr : r ≠ 0) : |r⁻¹| ≤ (r.den : ℚ) := by
  conv_lhs => rw [← Rat.num_div_den r]
  rw [inv_div, abs_div, Nat.abs_cast]
  apply div_le_self (Nat.cast_nonneg _)
  rw [← Int.cast_abs]
  have : (1 : ℤ) ≤ |r.num| := Int.one_le_abs (Rat.num_ne_zero.2 hr)
  exact_mod_cast this

lemma two_pow_le_abs_pow {g : ℚ} (hg : 2 ≤ |g|) (m : ℕ) : (2 : ℚ) ^ m ≤ |g ^ m| := by
  rw [abs_pow]; exact pow_le_pow_left₀ (by norm_num) hg m

/-- **The `q`-logarithm is exact**: for `|g| ≥ 2`, `g^t = r` implies `qlog g r = some t`. -/
theorem qlog_spec {g : ℤ} (hg : 2 ≤ |(g : ℚ)|) {t : ℤ} {r : ℚ} (h : (g : ℚ) ^ t = r) : qlog g r = some t := by
  have hg0 : (g : ℚ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hg; norm_num at hg
  have hr : r ≠ 0 := by rw [← h]; exact zpow_ne_zero _ hg0
  have hnum : r.num.natAbs ≠ 0 := by rw [Int.natAbs_ne_zero]; exact Rat.num_ne_zero.2 hr
  have hden : r.den ≠ 0 := r.den_nz
  set lo : ℕ := Nat.log2 r.den with hlo
  set hi : ℕ := Nat.log2 r.num.natAbs with hhi
  -- the bound `-lo ≤ t ≤ hi`
  have hbound : -(lo : ℤ) ≤ t ∧ t ≤ hi := by
    rcases le_or_gt 0 t with ht | ht
    · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le ht
      have h1 := two_pow_le_abs_pow hg m
      have e : (g : ℚ) ^ m = r := by rw [← h, zpow_natCast]
      rw [e] at h1
      have h2 := le_trans h1 (abs_le_num r)
      have h3 : 2 ^ m ≤ r.num.natAbs := by exact_mod_cast h2
      have := (Nat.le_log2 hnum).2 h3
      omega
    · obtain ⟨m, hm⟩ := Int.eq_ofNat_of_zero_le (le_of_lt (neg_pos.2 ht))
      have h1 := two_pow_le_abs_pow hg m
      have e : (g : ℚ) ^ m = r⁻¹ := by rw [← zpow_natCast (g : ℚ) m, ← hm, zpow_neg, h]
      rw [e] at h1
      have h2 := le_trans h1 (abs_inv_le_den hr)
      have h3 : 2 ^ m ≤ r.den := by exact_mod_cast h2
      have := (Nat.le_log2 hden).2 h3
      omega
  obtain ⟨hb1, hb2⟩ := hbound
  have hmem : t ∈ (List.range (lo + hi + 1)).map fun i : ℕ => (i : ℤ) - (lo : ℤ) :=
    List.mem_map.2 ⟨(t + lo).toNat, List.mem_range.2 (show (t + lo).toNat < lo + hi + 1 by omega),
      show (((t + lo).toNat : ℕ) : ℤ) - lo = t by omega⟩
  have hsome : (qlog g r).isSome := by
    rw [qlog, List.find?_isSome]
    exact ⟨t, hmem, by simp [h]⟩
  obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hsome
  have hpx := List.find?_some hx
  simp only [beq_iff_eq] at hpx
  have habs : |(g : ℚ)| ^ x = |(g : ℚ)| ^ t := by rw [← abs_zpow, ← abs_zpow, hpx, h]
  have hinj := zpow_right_injective₀ (a := |(g : ℚ)|) (by positivity) (by intro h1; rw [h1] at hg; norm_num at hg)
  rw [hx, hinj habs]

/-- `max` of a list of integers, starting from `a`. -/
def lmax (a : ℤ) (l : List ℤ) : ℤ := l.foldr max a

lemma le_lmax {a x : ℤ} {l : List ℤ} (hx : x ∈ l) : x ≤ lmax a l := by
  induction l with
  | nil => simp at hx
  | cons y l ih =>
    rw [lmax, List.foldr_cons]
    rcases List.mem_cons.1 hx with rfl | hx'
    · exact le_max_left _ _
    · exact le_trans (ih hx') (le_max_right _ _)

namespace SysCert

variable (c : SysCert)

/-- The contribution of one choice `S∞` to the class degree (`-1` if not compatible). -/
def contrib (gv : List ℤ) (t0 : List ℕ) (s : List ℕ) : ℤ :=
  if gammaOf c.rootsoo s = gammaOf c.roots0 t0 + shiftOf c.orbits gv then
    match qlog c.g (phiOf c.g true c.rootsoo s / (phiOf c.g false c.roots0 t0 * rhoOf c.g c.orbits gv)) with
    | some t => (degDOf c.orbits gv : ℤ) + c.mu t0 + c.delta s + t
    | none => -1
  else -1

/-- **The class degree** `d(gv, t0)`: the maximum of `deg D + μ + δ(S∞) + t` over the compatible `S∞` (`-1`: none).
-/
def classD (gv : List ℤ) (t0 : List ℕ) : ℤ := lmax (-1) ((choices c.rootsoo c.k).map (c.contrib gv t0))

/-- **The edge factors at both ends** (`roots0` and, new at landing, `rootsoo`: CRIT M5) have nonzero constant term
(so every `φ ≠ 0`) and leading coefficient `1` (monic: `Sys/Edge…`'s hypothesis `hf` at `0` and at `∞`). -/
def EdgeOK : Prop :=
  ∀ e ∈ c.roots0 ++ c.rootsoo, e.factor.getD 0 0 ≠ 0 ∧ e.factor.getD (e.factor.length - 1) 0 = 1

/-- **The decidable class-degree check**: the certificate's `d` dominates the regenerated one, for every class. -/
def DegDec : Prop := ∀ gv ∈ growthVectors c.orbits, ∀ t0 ∈ choices c.roots0 c.k, c.classD gv t0 ≤ c.dcl gv t0

end SysCert

lemma rootProdOf_ne_zero : ∀ (es : List EdgeEntry) (t : List ℕ), (∀ e ∈ es, e.factor.getD 0 0 ≠ 0) →
    rootProdOf es t ≠ 0
  | [], _, _ => by simp [rootProdOf]
  | _ :: _, [], _ => by simp [rootProdOf]
  | e :: es, t :: ts, h => by
    rw [rootProdOf]
    refine mul_ne_zero (pow_ne_zero _ ?_) (rootProdOf_ne_zero es ts fun e' he' => h e' (List.mem_cons_of_mem _ he'))
    rw [EdgeEntry.rootProd]
    exact mul_ne_zero (pow_ne_zero _ (by norm_num)) (h e (List.mem_cons_self ..))

lemma rhoOf_ne_zero {g : ℤ} (hg : (g : ℚ) ≠ 0) : ∀ (os : List OrbitRec) (gv : List ℤ),
    (∀ O ∈ os, O.can.getD 0 0 ≠ 0) → rhoOf g os gv ≠ 0
  | [], _, _ => by simp [rhoOf]
  | _ :: _, [], _ => by simp [rhoOf]
  | O :: os, gO :: gs, h => by
    rw [rhoOf]
    refine mul_ne_zero (zpow_ne_zero _ ?_) (rhoOf_ne_zero hg os gs fun O' hO' => h O' (List.mem_cons_of_mem _ hO'))
    exact one_div_ne_zero (mul_ne_zero (h O (List.mem_cons_self ..)) (zpow_ne_zero _ hg))

/-- **`DegOK` from the decidable checks** (`|g| ≥ 2`). -/
theorem degOK_of_degDec (c : SysCert) (hg : 2 ≤ |(c.g : ℚ)|) (hcan : c.CanOK) (hE : c.EdgeOK)
    (h : c.DegDec) : c.DegOK := by
  have hg0 : (c.g : ℚ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hg; norm_num at hg
  intro gv hgv t0 ht0 s hs t hF hQ
  have hphi0 : phiOf c.g false c.roots0 t0 ≠ 0 :=
    mul_ne_zero (rootProdOf_ne_zero _ _ fun e he => (hE e (List.mem_append_left _ he)).1) (zpow_ne_zero _ hg0)
  have hrho : rhoOf c.g c.orbits gv ≠ 0 := rhoOf_ne_zero hg0 _ _ fun O hO => (hcan O hO).1
  have hq : (c.g : ℚ) ^ t = phiOf c.g true c.rootsoo s / (phiOf c.g false c.roots0 t0 * rhoOf c.g c.orbits gv) := by
    rw [hQ]; field_simp
  have hc : c.contrib gv t0 s = (degDOf c.orbits gv : ℤ) + c.mu t0 + c.delta s + t := by
    rw [SysCert.contrib, if_pos hF, qlog_spec hg hq]
  have := le_lmax (a := -1) (List.mem_map_of_mem (f := c.contrib gv t0) hs)
  rw [hc] at this
  exact le_trans this (h gv hgv t0 ht0)

/-- **The certificate theorem with decidable certificate checks** (`|g| ≥ 2`): `CanOK`, `EdgeOK`, `DegDec` are
closed `Prop`s about the certificate data, provable by `decide +kernel` (8_11 at q = 2: 4–91 s per record); the S-piece
hypotheses and the rank witnesses are as in `no_rightFactor_of_sysCert`. -/
theorem no_rightFactor_of_sysCert_dec (c : SysCert) (hg : 2 ≤ |(c.g : ℚ)|) (P : Dg (c.g : ℚ))
    (hP : ExactOrd P c.n) (htc : P.coeff 0 ≠ 0) (hk : c.k ≤ c.n)
    (hcan : c.CanOK) (hE : c.EdgeOK) (hdeg : c.DegDec)
    (hS7 : ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P = Y * G →
      FinOrbitNF c.GV (OmOf c.g c.orbits) (DOf c.g c.orbits) (DCurv.comp G c.k).det (DCurv.pl G c.k c.n))
    (hS0 : ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P = Y * G →
      EdgeAt0 c.C0 (gammaOf c.roots0) (phiOf c.g false c.roots0) c.mu (DCurv.comp G c.k).det (DCurv.pl G c.k c.n))
    (hSI : ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P = Y * G →
      EdgeAtInf c.CI (gammaOf c.rootsoo) (phiOf c.g true c.rootsoo) c.delta (DCurv.comp G c.k).det
        (DCurv.pl G c.k c.n))
    (hwit : ∀ gv ∈ growthVectors c.orbits, ∀ t0 ∈ choices c.roots0 c.k, 0 ≤ c.dcl gv t0 →
      ¬ HasPolySol P c.n c.k (c.ratio gv t0) (DOf c.g c.orbits gv) (c.dcl gv t0)) :
    ∀ Y G : Dg (c.g : ℚ), ExactOrd G c.k → P ≠ Y * G := by
  have hg0 : (c.g : ℚ) ≠ 0 := fun h0 => by rw [h0, abs_zero] at hg; norm_num at hg
  exact no_rightFactor_of_sysCert c hg0 P hP htc hk hcan (degOK_of_degDec c hg hcan hE hdeg) hS7 hS0 hSI hwit

end JonesRec.Ore.Sys
