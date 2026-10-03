import JonesRec.Ore.Sys.System
import JonesRec.Ore.Sys.WitnessPacked

/-! Separate arithmetic side conditions from witness invertibility. The latter
can be proved using L9 packed certificates, while retaining the exact identity
between the supplied matrix and the actual orbit witness. -/
namespace JonesRec.Ore.Sys
open Polynomial Matrix JonesRec.Ore JonesRec.Ore.ListPoly JonesRec.Ore.DCurv

/-- All class, point, and regularity checks; the matrix inverse is separate. -/
def WitSideCheck (c : SysCert) (r : ℕ → List ℤ) (w : WitHint) : Prop :=
  c.dcl (List.replicate c.orbits.length 0) w.t0 = w.d ∧ c.classConst w.t0 = w.phi ∧
  gammaOf c.roots0 w.t0 = w.gam ∧ 2 < w.p ∧ w.p < 2 ^ 64 ∧ ((w.x0 : ℕ) : ZMod w.p) ≠ 0 ∧
  ((c.g : ℤ) : ZMod w.p) ≠ 0 ∧ (∀ y ∈ ptsL ((c.g : ℤ) : ZMod w.p) ((c.g : ℤ) : ZMod w.p) w.d, y ≠ 1) ∧
  (∀ y ∈ ptsL ((c.g : ℤ) : ZMod w.p) ((w.x0 : ℕ) : ZMod w.p) (w.d + 1),
    hornerZ (r c.n) y ≠ 0 ∧ w.numv y ≠ 0 ∧ DvOf w.p c.g c.orbits (List.replicate c.orbits.length 0) y ≠ 0)

instance (c : SysCert) (r : ℕ → List ℤ) (w : WitHint) : Decidable (WitSideCheck c r w) := by
  unfold WitSideCheck; infer_instance

/-- The actual kernel-computable orbit matrix, not an arbitrary invertible matrix. -/
def WitHint.actualMatrix (c : SysCert) (r : ℕ → List ℤ) (w : WitHint) :
    Matrix (Fin (subsL (c.k - 1 + 1) c.n).length) (Fin (subsL (c.k - 1 + 1) c.n).length) (ZMod w.p) :=
  toMat _ (witnessML (c.k - 1) c.n (fun l y => hornerZ (r l) y) w.numv w.denv
    (DvOf w.p c.g c.orbits (List.replicate c.orbits.length 0)) (invZ w.p)
    ((c.g : ℤ) : ZMod w.p) ((w.x0 : ℕ) : ZMod w.p) w.d)

theorem not_hasPolySol_of_witSideCheck (c : SysCert) (hg0 : (c.g : ℚ) ≠ 0) (hk1 : 1 ≤ c.k) (P : Dg (c.g : ℚ))
    (r : ℕ → List ℤ) (hPc : ∀ i ≤ c.n, P.coeff i = ιZx c.g (polyOfList (r i))) (hn : P.coeff c.n ≠ 0)
    (w : WitHint) (hp : w.p.Prime) (hchk : WitSideCheck c r w)
    (hdet : (WitHint.actualMatrix c r w).det ≠ 0) :
    ¬ HasPolySol P c.n c.k (c.ratio (List.replicate c.orbits.length 0) w.t0)
      (DOf c.g c.orbits (List.replicate c.orbits.length 0)) (c.dcl (List.replicate c.orbits.length 0) w.t0) := by
  haveI : Fact w.p.Prime := ⟨hp⟩
  obtain ⟨hd, hphi, hgam, hp2, hp64, hx₀, hg0p, hpows, hpts⟩ := hchk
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
    have hmatrix := toMat_witnessML (k' := c.k - 1) (n := c.n)
      (rv := fun l y => hornerZ (r l) y) (numv := w.numv) (denv := w.denv)
      (Dv := DvOf w.p c.g c.orbits zs) (iv := invZ w.p) hiv
      (fun l y => (eval_polyOfList (r l) y).symm)
      (r := fun l => (polyOfList (r l)).map (Int.castRingHom (ZMod w.p)))
      (num := (C w.phi.num * X ^ w.gam.toNat).map (Int.castRingHom (ZMod w.p)))
      (den := (C (w.phi.den : ℤ) * X ^ (-w.gam).toNat).map (Int.castRingHom (ZMod w.p)))
      (D := (DZOf c.g c.orbits zs).map (Int.castRingHom (ZMod w.p)))
      (fun y => by simp [WitHint.numv])
      (fun y => by simp [WitHint.denv])
      (fun y => (eval_DZOf w.p c.g y _ _).symm)
      (g := ((c.g : ℤ) : ZMod w.p)) (x₀ := ((w.x0 : ℕ) : ZMod w.p)) (d := w.d)
    have hh := hdet
    change (toMat _ (witnessML (c.k - 1) c.n (fun l y => hornerZ (r l) y)
      w.numv w.denv (DvOf w.p c.g c.orbits zs) (invZ w.p)
      ((c.g : ℤ) : ZMod w.p) ((w.x0 : ℕ) : ZMod w.p) w.d)).det ≠ 0 at hh
    rw [hmatrix, det_submatrix_equiv_self] at hh
    exact hh

end JonesRec.Ore.Sys
#print axioms JonesRec.Ore.Sys.not_hasPolySol_of_witSideCheck
