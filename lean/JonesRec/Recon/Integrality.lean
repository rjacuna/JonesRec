import JonesRec.Recon.KnotMerge
import JonesRec.Recon.CutOpen
import JonesRec.Recon.MatchAug
import JonesRec.Recon.BaseChange

/-!
# Integrality: the coloured Jones values of a 3-braid knot are one integral Laurent polynomial

The engine (`Engine.jones A w n`) computes the `n`-coloured Jones value of the closure of a 3-braid word `w` at a
point `A` of a field `K`, by exact arithmetic in `K`.  This file proves that for a **knot** word all these values,
over all fields and all engine-generic points, come from one Laurent polynomial with integer coefficients:
`jonesPoly w n : ℤ[A, A⁻¹]`.  This is what the modular pipeline needs: the values it computes in `GF(p)` are the
reductions of one integral object, so they can be interpolated per prime and lifted by the CRT.

**Headline (`jones_eq_eval`).**  For a 3-braid knot word `w` (`IsKnotWord w`) and every colour `n`, the one
integral Laurent polynomial `jonesPoly w n` evaluates to `Engine.jones A w n` at every `A ≠ 0` of every field `K`
that is engine-generic, i.e. `Engine.qint A k ≠ 0` for `1 ≤ k ≤ 30 n + 8`.  The case `K = ZMod p` is `jones_zmod`.

**The six-step chain.**  The proof of `jones_eq_eval` is a chain of rewrites, one per earlier file:
1. the engine equals the Kauffman–Lins closure `klJones` computed in the matching model `matchCat δ`, with
   `δ = -(A² + A⁻²)` (`jones_eq_klJones_match`, from `JonesRec.TL.KLJonesModels`);
2. for a knot word the three cable projectors `f_n ⊗ f_n ⊗ f_n` merge into `f_n ⊗ 1 ⊗ 1`, since the word permutes
   the cables by a 3-cycle (`tr_Pout_knot`, `KnotMerge.lean`);
3. the last `2n` strands of the cabled braid are closed off, leaving the `(n, n)`-tangle `cut n (cable A n w)` in
   the TL subalgebra `JW.A n` (`tr_f_mul_cut`, `cut_mem_A`, `cable_mem_A`, `CutOpen.lean`);
4. `tr (f_n x) = c · Δ_n` where `c` is the augmentation of `x` (`tr_f_cable`, `CutOpen.lean`), and in `matchCat` the
   augmentation is the coefficient of the identity diagram, `idCoeff δ x` (`sub_idCoeff_mem_I`, `MatchAug.lean`);
5. the quantum dimension `Δ_n` cancels against the engine's normalisation, which needs `Δ_n ≠ 0` (a consequence of
   genericity, `Δ_ne_of_qint`);
6. base change: the whole diagram computation is done once over `ℤ[A^±]` (`cableR δZ unitT n w`, `cutR δZ n`,
   `BaseChange.lean`), and evaluation `ℤ[A^±] → K` at `A` commutes with stacking, cabling and cutting
   (`bc_cableR`, `bc_cutR`) and with taking the identity coefficient (`idCoeff_bc`).

So `J = frame · idCoeff (cut (cable))` over `ℤ[A^±]`, evaluated at `A`: this is the definition of `jonesPoly`.

**This file.**  `unitT` is the variable `A` as a unit of `ℤ[A^±]`, `δZ = -(T 2 + T (-2))` the integral loop value,
and `frameZ n w = ((-1)^n A^{n²+2n})^{-writhe w}` the framing correction as a unit.  The evaluation lemmas
`eval_T`, `eval_unitT`, `eval_δZ`, `eval_frameZ` compute their images under
`eval₂ (Int.castRingHom K) (Units.mk0 A hA)`; the headline assembles steps 1–6.

Mathlib supplies `LaurentPolynomial` with `T`, `isUnit_T`, `eval₂`, `eval₂_T`, and the unit algebra
(`Units.map`, `Units.val_zpow_eq_zpow_val`, `Units.val_mk0`).  The Temperley–Lieb and Kauffman–Lins facts
(`jones_eq_klJones_match`, `δ_ne_of_qint`, `Δ_ne_of_qint`) are the project's own TL library; `unitT`, `δZ`,
`frameZ`, `jonesPoly` and the theorems below are new.  Headlines: `jones_eq_eval`, `jones_zmod`; also `jonesPoly`,
`eval_frameZ`.
-/

/-! ### The Laurent polynomial and the headline -/
namespace JonesRec.Recon
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.TLC.Match LaurentPolynomial

/-- The variable `A` as a unit of `ℤ[A, A⁻¹]`. -/
noncomputable def unitT : (LaurentPolynomial ℤ)ˣ := (isUnit_T 1).unit

/-- The loop value `-(A² + A⁻²)` over `ℤ[A, A⁻¹]`. -/
noncomputable def δZ : LaurentPolynomial ℤ := -(T 2 + T (-2))

/-- The framing factor `μ_n^{-writhe}`, `μ_n = (-1)^n A^{n²+2n}`, as a unit. -/
noncomputable def frameZ (n : ℕ) (w : List ℤ) : (LaurentPolynomial ℤ)ˣ :=
  ((-1) ^ n * unitT ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w)

/-- **The coloured Jones Laurent polynomial of a 3-braid knot word**: the framing times the identity
coefficient of the (1,1)-tangle of the cabled braid, computed over `ℤ[A, A⁻¹]`. -/
noncomputable def jonesPoly (w : List ℤ) (n : ℕ) : LaurentPolynomial ℤ :=
  ↑(frameZ n w) * (cutR δZ n (cableR δZ unitT n w)) (did admissible_nc n)

variable {K : Type*} [Field K]

theorem eval_T (A : K) (hA : A ≠ 0) (k : ℤ) :
    eval₂ (Int.castRingHom K) (Units.mk0 A hA) (T k) = A ^ k := by
  rw [eval₂_T, Units.val_zpow_eq_zpow_val, Units.val_mk0]

theorem eval_unitT (A : K) (hA : A ≠ 0) : eval₂ (Int.castRingHom K) (Units.mk0 A hA) ↑unitT = A := by
  rw [unitT, IsUnit.unit_spec, eval_T, zpow_one]

theorem eval_δZ (A : K) (hA : A ≠ 0) :
    eval₂ (Int.castRingHom K) (Units.mk0 A hA) δZ = -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) := by
  rw [δZ, map_neg, map_add, eval_T, eval_T]

theorem eval_frameZ (A : K) (hA : A ≠ 0) (n : ℕ) (w : List ℤ) :
    eval₂ (Int.castRingHom K) (Units.mk0 A hA) ↑(frameZ n w) =
      ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) := by
  set φ := eval₂ (Int.castRingHom K) (Units.mk0 A hA)
  have h : Units.map (φ : LaurentPolynomial ℤ →* K) (frameZ n w) =
      ((-1) ^ n * (Units.mk0 A hA) ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) := by
    have hu : Units.map (φ : LaurentPolynomial ℤ →* K) unitT = Units.mk0 A hA :=
      Units.ext (by rw [Units.coe_map]; exact eval_unitT A hA)
    have hm : Units.map (φ : LaurentPolynomial ℤ →* K) (-1) = -1 := Units.ext (by simp)
    simp only [frameZ, map_zpow, map_mul, map_pow, hu, hm]
  have h2 := congrArg Units.val h
  rw [Units.coe_map] at h2
  rw [show φ ↑(frameZ n w) = _ from h2, Units.val_zpow_eq_zpow_val, Units.val_mul, Units.val_pow_eq_pow_val,
    Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one, Units.val_mk0]

/-- **Integrality and specialisation of the coloured Jones values of a 3-braid knot.** One integral Laurent
polynomial `jonesPoly w n` gives `Engine.jones A w n` at every engine-generic point of every field. -/
theorem jones_eq_eval (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) [DecidableEq K] (A : K) (hA : A ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint A k ≠ 0) :
    Engine.jones A w n = eval₂ (Int.castRingHom K) (Units.mk0 A hA) (jonesPoly w n) := by
  set φ := eval₂ (Int.castRingHom K) (Units.mk0 A hA)
  set δ : K := -(A ^ (2 : ℤ) + A ^ (-2 : ℤ)) with hδdef
  have hd : φ δZ = δ := eval_δZ A hA
  have hu : φ ↑unitT = A := eval_unitT A hA
  have hδ0 : δ ≠ 0 := δ_ne_of_qint A rfl (hq 1 le_rfl (by omega)) (hq 2 (by omega) (by omega))
  have hΔ := Δ_ne_of_qint A hA (δ := δ) rfl (3 * n) (fun k h1 h2 => hq k h1 (by omega))
  rw [jones_eq_klJones_match A hA n hq w, klJones]
  rw [tr_Pout_knot (matchCat δ) A hA rfl n (fun k hk => hΔ k (by omega)) w hw]
  have hx := cut_mem_A (matchCat δ) n (cable_mem_A (matchCat δ) A n w)
  rw [tr_f_cable (matchCat δ) hδ0 A n (fun k hk => hΔ k (by omega)) w (sub_idCoeff_mem_I δ n hx)]
  have hΔn : JW.Δ (matchCat δ).δ n ≠ 0 := hΔ n (by omega)
  rw [mul_div_assoc, mul_div_cancel_right₀ _ hΔn]
  have hc : (matchCat δ).cable A n w = bc φ (cableR δZ unitT n w) := by rw [bc_cableR φ δZ δ hd, hu]
  rw [hc, ← bc_cutR φ δZ δ hd, idCoeff_bc, jonesPoly, map_mul, eval_frameZ]

/-- **Mod `p`.** The engine's value at `g ∈ GF(p)` is the reduction of the one integral polynomial. -/
theorem jones_zmod (p : ℕ) [Fact p.Prime] (w : List ℤ) (hw : IsKnotWord w) (n : ℕ) (g : ZMod p) (hg : g ≠ 0)
    (hq : ∀ k, 1 ≤ k → k ≤ 30 * n + 8 → Engine.qint g k ≠ 0) :
    Engine.jones g w n = eval₂ (Int.castRingHom (ZMod p)) (Units.mk0 g hg) (jonesPoly w n) :=
  jones_eq_eval w hw n g hg hq

end JonesRec.Recon

#print axioms JonesRec.Recon.eval_frameZ
#print axioms JonesRec.Recon.jones_eq_eval
#print axioms JonesRec.Recon.jones_zmod
