import JonesRec.Recon.PackedModularCircuit

/-! Polynomial leaves with separately verified packed values.  The binding equations
are essential: a packed literal alone does not identify the input polynomial. -/
namespace JonesRec.Recon.SuppliedPolynomialCircuit
open Polynomial PolynomialCircuit

theorem weighted_parts_mass {r : ℕ} (xs : Fin r → ℕ) (e : Expr r) :
    (parts xs e).1 + (parts xs e).2 = bound xs e := by
  induction e with
  | int c => simp [parts, bound]; split_ifs <;> simp
  | var i => simp [parts, bound]
  | add a b ha hb => simp only [parts, bound]; omega
  | mul a b ha hb =>
    simp only [parts, pairMul, bound]
    calc
      _ = ((parts xs a).1 + (parts xs a).2) *
          ((parts xs b).1 + (parts xs b).2) := by ring
      _ = _ := by rw [ha, hb]
  | pow a n ha => simp only [parts, bound, pairPow_sum, ha]

theorem parts_coeff_sum_le {r : ℕ} (P : Fin r → ℕ[X]) (e : Expr r) (k : ℕ) :
    (parts P e).1.coeff k + (parts P e).2.coeff k ≤
      bound (fun j => (P j).eval 1) e := by
  have h := parts_map (Polynomial.evalRingHom (1 : ℕ)) P e
  have hs := congrArg (fun z : ℕ × ℕ => z.1 + z.2) h
  change (parts P e).1.eval 1 + (parts P e).2.eval 1 =
    (parts (fun j => (P j).eval 1) e).1 + (parts (fun j => (P j).eval 1) e).2 at hs
  rw [weighted_parts_mass] at hs
  rw [← hs]
  exact Nat.add_le_add (nat_coeff_le_eval_one _ k) (nat_coeff_le_eval_one _ k)

theorem supplied_parts {r : ℕ} (P : Fin r → ℕ[X]) (e : Expr r)
    (base : ℕ) (pa : Fin r → ℕ) (hpa : ∀ j, pa j = (P j).eval base) :
    ((parts P e).1.eval base, (parts P e).2.eval base) = fastParts pa e := by
  rw [fastParts_eq]
  have h := parts_map (Polynomial.evalRingHom base) P e
  change ((parts P e).1.eval base, (parts P e).2.eval base) =
    parts (fun j => (P j).eval base) e at h
  rw [← funext hpa] at h
  exact h

/-- Kernel digit checks apply to a small outer circuit, with dense polynomial
inputs packed once. The mass budget controls coefficients, not the packed value. -/
theorem zero_of_supplied_checks {r : ℕ} (P : Fin r → ℕ[X]) (e : Expr r)
    (base B : ℕ) (pa : Fin r → ℕ)
    (hpa : ∀ j, pa j = (P j).eval base)
    (hB : bound (fun j => (P j).eval 1) e ≤ B) (hbase : B < base)
    (ms : List ℕ) (hcop : ms.Pairwise Nat.Coprime) (hprod : B < ms.prod)
    (fuel : ℕ) (hc : ∀ p ∈ ms,
      digitsCheck base p fuel (fastParts pa e).1 (fastParts pa e).2 = true) :
    PolynomialCircuit.eval (fun j => (P j).map (Nat.castRingHom ℤ)) e = 0 := by
  have hd := parts_diff (Polynomial.mapRingHom (Nat.castRingHom ℤ)) P e
  change (parts P e).1.map (Nat.castRingHom ℤ) -
    (parts P e).2.map (Nat.castRingHom ℤ) =
    PolynomialCircuit.eval (fun j => (P j).map (Nat.castRingHom ℤ)) e at hd
  rw [← hd]
  apply Polynomial.ext
  intro k
  simp only [coeff_sub, coeff_map, coeff_zero]
  change ((parts P e).1.coeff k : ℤ) - ((parts P e).2.coeff k : ℤ) = 0
  have hsum := (parts_coeff_sum_le P e k).trans hB
  refine int_eq_zero_of_moduli hcop (B := B) ?_ hprod ?_
  · exact (Int.natAbs_sub_le _ _).trans (by simpa using hsum)
  · intro p hp
    have hh := digitsCheck_spec (hc p hp) k
    have hs := supplied_parts P e base pa hpa
    rw [← hs] at hh
    dsimp only at hh
    rw [← JonesRec.Ore.PackedNat.coeff_eq_digit (parts P e).1 base
      (by omega) (fun i => by have hi := (parts_coeff_sum_le P e i).trans hB; omega) k,
      ← JonesRec.Ore.PackedNat.coeff_eq_digit (parts P e).2 base
      (by omega) (fun i => by have hi := (parts_coeff_sum_le P e i).trans hB; omega) k] at hh
    have he := (ZMod.natCast_eq_natCast_iff' _ _ p).mpr hh
    simpa only [Int.cast_sub, Int.cast_natCast, sub_eq_zero] using he

/-- Transport an established polynomial identity to any commutative ring. -/
theorem eval_zero_of_polynomial_zero {r : ℕ} {R : Type*} [CommRing R]
    (P : Fin r → ℤ[X]) (e : Expr r)
    (h : PolynomialCircuit.eval P e = 0) (x : R) :
    PolynomialCircuit.eval (fun j => (P j).eval₂ (Int.castRingHom R) x) e = 0 := by
  have hm (a : Expr r) :
      (Polynomial.eval₂RingHom (Int.castRingHom R) x) (PolynomialCircuit.eval P a) =
        PolynomialCircuit.eval (fun j => (P j).eval₂ (Int.castRingHom R) x) a := by
    induction a with
    | int c => simp [PolynomialCircuit.eval]
    | var j => rfl
    | add a b ha hb => simp only [PolynomialCircuit.eval, map_add, ha, hb]
    | mul a b ha hb => simp only [PolynomialCircuit.eval, map_mul, ha, hb]
    | pow a n ha => simp only [PolynomialCircuit.eval, map_pow, ha]
  rw [← hm, h, map_zero]

end JonesRec.Recon.SuppliedPolynomialCircuit
