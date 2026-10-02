import JonesRec.Recon.PackedModularCircuit

/-! A circuit-facing v-specialization test retaining N symbolically. Polynomial
interpolation is performed separately in each prime field; mass and CRT then
recover the characteristic-zero identity via the existing injective packing. -/
namespace JonesRec.Recon.ModularCircuitSpecialization
open PolynomialCircuit Polynomial
open scoped Matrix

private theorem eval_map {r : ℕ} {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (xs : Fin r → R) (e : Expr r) :
    f (PolynomialCircuit.eval xs e) = PolynomialCircuit.eval (fun i => f (xs i)) e := by
  induction e with
  | int c => simp [PolynomialCircuit.eval]
  | var i => rfl
  | add a b ha hb => simp [PolynomialCircuit.eval,ha,hb]
  | mul a b ha hb => simp [PolynomialCircuit.eval,ha,hb]
  | pow a n ha => simp [PolynomialCircuit.eval,ha]

noncomputable def inV {R : Type*} [CommRing R] (e : Expr 2) (N : R) : Polynomial R :=
  PolynomialCircuit.eval ![X,C N] e

theorem inV_degree {R : Type*} [CommRing R] (e : Expr 2) (N : R) :
    (inV e N).natDegree ≤ PolynomialCircuit.degree e 0 := by
  induction e with
  | int c => simp [inV,PolynomialCircuit.eval,PolynomialCircuit.degree]
  | var i =>
    fin_cases i <;> simp [inV,PolynomialCircuit.eval,PolynomialCircuit.degree]
    exact natDegree_X_le
  | add a b ha hb =>
    exact (natDegree_add_le _ _).trans (max_le_max ha hb)
  | mul a b ha hb => exact (natDegree_mul_le).trans (Nat.add_le_add ha hb)
  | pow a n ha =>
    exact (natDegree_pow_le).trans (by simpa [Nat.mul_comm,inV,PolynomialCircuit.degree] using Nat.mul_le_mul_left n ha)

theorem eval_inV {R : Type*} [CommRing R] (e : Expr 2) (N v : R) :
    Polynomial.eval v (inV e N) = PolynomialCircuit.eval ![v,N] e := by
  induction e with
  | int c => simp [inV,PolynomialCircuit.eval]
  | var i => fin_cases i <;> simp [inV,PolynomialCircuit.eval]
  | add a b ha hb => simpa [inV,PolynomialCircuit.eval] using congrArg₂ (·+·) ha hb
  | mul a b ha hb => simpa [inV,PolynomialCircuit.eval] using congrArg₂ (·*·) ha hb
  | pow a n ha => simpa [inV,PolynomialCircuit.eval] using congrArg (·^n) ha

/-- More distinct v-values than the circuit's v-degree force the packed
polynomial to vanish modulo p, while N stays a formal polynomial variable. -/
theorem packed_zero_of_points (e : Expr 2) (L p : ℕ) [Fact p.Prime]
    (points : Finset (ZMod p)) (hpoints : PolynomialCircuit.degree e 0 < points.card)
    (hzero : ∀ g ∈ points, PolynomialCircuit.eval ![C g,X] e = (0 : Polynomial (ZMod p))) :
    (pack 2 L (denote e)).map (Int.castRingHom (ZMod p)) = 0 := by
  let R := Polynomial (ZMod p)
  let y : R := X^(L+1)
  have hz : inV e y = 0 := by
    apply Polynomial.eq_zero_of_natDegree_lt_card_of_eval_eq_zero _
      (f := fun g : points => C g.val)
      (Polynomial.C_injective.comp Subtype.val_injective)
    · intro g
      rw [eval_inV]
      let f : R →+* R := Polynomial.eval₂RingHom C y
      have hh := congrArg f (hzero g.val g.property)
      rw [eval_map] at hh
      have hx : (fun i => f (![C g.val,X] i)) = ![C g.val,y] := by
        funext i
        fin_cases i <;> simp [f,Polynomial.eval₂RingHom]
      rw [hx] at hh
      simpa using hh
    · rw [Fintype.card_coe]
      exact (inV_degree e y).trans_lt hpoints
  have he : PolynomialCircuit.eval ![X,y] e = (0 : R) := by
    rw [← eval_inV e y X,hz,Polynomial.eval_zero]
  rw [pack_denote]
  have hm := eval_map (Polynomial.mapRingHom (Int.castRingHom (ZMod p)))
    (fun i : Fin 2 => (X : Polynomial ℤ)^((L+1)^i.val)) e
  change Polynomial.map _ _ = _ at hm
  rw [hm]
  convert he using 1
  congr 1
  funext i
  fin_cases i <;> simp [y]

/-- Deterministic characteristic-zero circuit identity. The only data-dependent
bounds are the computable circuit mass and degrees. No sequence is sampled. -/
theorem zero_of_specializations (e : Expr 2) (L : ℕ) (hL : 0 < L)
    (hdegree : ∀ i, PolynomialCircuit.degree e i < L) (ps : List ℕ)
    (hprime : ∀ p ∈ ps, p.Prime) (hnodup : ps.Nodup)
    (hmass : mass e < ps.prod) (points : ∀ p, Finset (ZMod p))
    (hpoints : ∀ p ∈ ps, PolynomialCircuit.degree e 0 < (points p).card)
    (hzero : ∀ p ∈ ps, ∀ g ∈ points p,
      PolynomialCircuit.eval ![C g,X] e = (0 : Polynomial (ZMod p))) :
    ∀ {R : Type*} [CommRing R] (xs : Fin 2 → R), PolynomialCircuit.eval xs e = 0 := by
  have hp : pack 2 L (denote e) = 0 := by
    apply Polynomial.ext
    intro k
    rw [Polynomial.coeff_zero]
    apply int_eq_zero_of_moduli (pairwise_coprime_of_primes hprime hnodup)
      (packed_coeff_bound L e k) hmass
    intro p hpm
    letI : Fact p.Prime := ⟨hprime p hpm⟩
    have hh := congrArg (fun P : Polynomial (ZMod p) => P.coeff k)
      (packed_zero_of_points e L p (points p) (hpoints p hpm) (hzero p hpm))
    simpa only [Polynomial.coeff_map,Polynomial.coeff_zero,Int.coe_castRingHom] using hh
  have he := eq_zero_of_pack (denote e) L hL
    (fun s hs i => (MvPolynomial.le_degreeOf_of_mem_support i hs).trans
      (degree_bound e i) |>.trans_lt (hdegree i)) hp
  intro R _ xs
  rw [← eval_denote,he]
  simp

end JonesRec.Recon.ModularCircuitSpecialization
