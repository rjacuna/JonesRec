import JonesRec.Recon.ModularCircuitSpecialization

/-! Modular interpolation at any one variable of a finite integer circuit.
All remaining variables stay symbolic, packed injectively inside a checked
degree box. No exponent is replaced by a finite-field index orbit. -/
namespace JonesRec.Recon.ModularVariableSpecialization
open PolynomialCircuit Polynomial

private theorem eval_map {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (xs : Fin r → R) (e : Expr r) :
    f (PolynomialCircuit.eval xs e) = PolynomialCircuit.eval (fun i => f (xs i)) e := by
  induction e with
  | int c => simp [PolynomialCircuit.eval]
  | var i => rfl
  | add a b ha hb => simp [PolynomialCircuit.eval,ha,hb]
  | mul a b ha hb => simp [PolynomialCircuit.eval,ha,hb]
  | pow a n ha => simp [PolynomialCircuit.eval,ha]

noncomputable def inVariable {r : ℕ} {R : Type*} [CommRing R]
    (e : Expr r) (i : Fin r) (xs : Fin r → R) : Polynomial R :=
  PolynomialCircuit.eval (fun j => if i=j then X else C (xs j)) e

theorem degree_bound {r : ℕ} {R : Type*} [CommRing R]
    (e : Expr r) (i : Fin r) (xs : Fin r → R) :
    (inVariable e i xs).natDegree ≤ PolynomialCircuit.degree e i := by
  induction e with
  | int c => simp [inVariable,PolynomialCircuit.eval,PolynomialCircuit.degree]
  | var j =>
    by_cases h : i=j
    · simp only [inVariable,PolynomialCircuit.eval,PolynomialCircuit.degree,h,if_pos]
      exact natDegree_X_le
    · simp [inVariable,PolynomialCircuit.eval,PolynomialCircuit.degree,h]
  | add a b ha hb => exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact natDegree_mul_le.trans (Nat.add_le_add ha hb)
  | pow a n ha =>
    exact natDegree_pow_le.trans (by
      simpa [Nat.mul_comm,inVariable,PolynomialCircuit.degree] using Nat.mul_le_mul_left n ha)

theorem eval_inVariable {r : ℕ} {R : Type*} [CommRing R]
    (e : Expr r) (i : Fin r) (xs : Fin r → R) (g : R) :
    Polynomial.eval g (inVariable e i xs) =
      PolynomialCircuit.eval (fun j => if i=j then g else xs j) e := by
  induction e with
  | int c => simp [inVariable,PolynomialCircuit.eval]
  | var j => by_cases h : i=j <;> simp [inVariable,PolynomialCircuit.eval,h]
  | add a b ha hb => simpa [inVariable,PolynomialCircuit.eval] using congrArg₂ (·+·) ha hb
  | mul a b ha hb => simpa [inVariable,PolynomialCircuit.eval] using congrArg₂ (·*·) ha hb
  | pow a n ha => simpa [inVariable,PolynomialCircuit.eval] using congrArg (·^n) ha

/-- Only the selected variable is specialized. The remaining polynomial
variables are retained in the degree-separated packed representation. -/
theorem packed_zero_of_points {r : ℕ} (e : Expr r) (i : Fin r) (L p : ℕ)
    [Fact p.Prime] (points : Finset (ZMod p))
    (hpoints : PolynomialCircuit.degree e i < points.card)
    (hzero : ∀ g ∈ points,
      PolynomialCircuit.eval (fun j => if i=j then C g else X^((L+1)^j.val)) e =
        (0 : Polynomial (ZMod p))) :
    (pack r L (denote e)).map (Int.castRingHom (ZMod p)) = 0 := by
  let R := Polynomial (ZMod p)
  let xs : Fin r → R := fun j => X^((L+1)^j.val)
  have hz : inVariable e i xs = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun g : points => C g.val)
      (Polynomial.C_injective.comp Subtype.val_injective)
    · intro g
      rw [eval_inVariable]
      exact hzero g.val g.property
    · rw [Fintype.card_coe]
      exact (degree_bound e i xs).trans_lt hpoints
  have he : PolynomialCircuit.eval xs e = (0 : R) := by
    have h := congrArg (Polynomial.eval (xs i)) hz
    rw [eval_inVariable,Polynomial.eval_zero] at h
    convert h using 1
    congr 1
    funext j
    by_cases hij : i=j
    · subst j; simp
    · simp [hij]
  rw [pack_denote]
  have hm := eval_map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
    (fun j : Fin r => (X : Polynomial ℤ)^((L+1)^j.val)) e
  change Polynomial.map _ _ = _ at hm
  rw [hm]
  simpa [xs,R] using he

/-- Deterministic identity certificate for an arbitrary finite number of
variables. The same retained circuit supplies both budgets and checks. -/
theorem zero_of_specializations {r : ℕ} (e : Expr r) (i : Fin r)
    (L : ℕ) (hL : 0 < L) (hdegree : ∀ j, PolynomialCircuit.degree e j < L)
    (ps : List ℕ) (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (hmass : mass e < ps.prod) (points : ∀ p, Finset (ZMod p))
    (hpoints : ∀ p ∈ ps, PolynomialCircuit.degree e i < (points p).card)
    (hzero : ∀ p ∈ ps, ∀ g ∈ points p,
      PolynomialCircuit.eval (fun j => if i=j then C g else X^((L+1)^j.val)) e =
        (0 : Polynomial (ZMod p))) :
    ∀ {R : Type*} [CommRing R] (xs : Fin r → R), PolynomialCircuit.eval xs e = 0 := by
  have hp : pack r L (denote e) = 0 := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply int_eq_zero_of_moduli (pairwise_coprime_of_primes hprime hnodup)
      (packed_coeff_bound L e k) hmass
    intro p hpm
    letI : Fact p.Prime := ⟨hprime p hpm⟩
    have h := congrArg (fun P : Polynomial (ZMod p) => P.coeff k)
      (packed_zero_of_points e i L p (points p) (hpoints p hpm) (hzero p hpm))
    simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,Int.coe_castRingHom] using h
  have he := eq_zero_of_pack (denote e) L hL
    (fun s hs j => (MvPolynomial.le_degreeOf_of_mem_support j hs).trans
      (PolynomialCircuit.degree_bound e j) |>.trans_lt (hdegree j)) hp
  intro R _ xs
  rw [← eval_denote,he]
  simp

#print axioms packed_zero_of_points
#print axioms zero_of_specializations
end JonesRec.Recon.ModularVariableSpecialization
