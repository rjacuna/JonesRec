import JonesRec.Holonomic.ColorPrefixSource811

/-! Telescoped provenance of the producer's negative-leaf diagonal product.
All intermediate q-only denominators are guarded. Point-factor denominators
remain explicit and are separately shown regular on the actual lattice. -/
namespace JonesRec.Holonomic.Component3LeafProduct811
open Component3LeafColor811
noncomputable section
variable {K : Type*} [Field K]
def qFactor (v N : K) (r : ℕ) := v^(4*r+6)*N^4-1
def pointFactor (v N Y : K) (j : ℕ) :=
  (1-v^(2*j+4)*N^2*Y)/(v^(2*j+4)*N^2-Y)
def prefactor (v N : K) (r : ℕ) :=
  v^(-((3 : ℤ)*(r : ℤ)^2+11*r))*N^(-((6 : ℤ)*r))

theorem step_factor (v N Y : K) (hv : v ≠ 0) (j : ℕ) :
    step v N (v^j) Y = v^(-((6 : ℤ)*j+14))*N^(-6 : ℤ)*
      (qFactor v N (j+1)/qFactor v N j)*pointFactor v N Y j := by
  have he : v^(-14 : ℤ)*(v^j)^(-6 : ℤ) = v^(-((6 : ℤ)*j+14)) := by
    rw [← zpow_natCast v j,← zpow_mul,← zpow_add₀ hv]
    congr 1
    ring
  have hnum : v^10*(v^j)^4 = v^(4*(j+1)+6) := by
    rw [show 4*(j+1)+6=10+j*4 by omega,pow_add,pow_mul]
  have hden : v^6*(v^j)^4 = v^(4*j+6) := by
    rw [show 4*j+6=6+j*4 by omega,pow_add,pow_mul]
  have hpoint : v^4*(v^j)^2 = v^(2*j+4) := by
    rw [show 2*j+4=4+j*2 by omega,pow_add,pow_mul]
  unfold step qFactor pointFactor
  rw [he,hnum,hden,hpoint]
  ring

theorem prefactor_succ (v N : K) (hv : v ≠ 0) (hN : N ≠ 0) (r : ℕ) :
    prefactor v N (r+1) = prefactor v N r*v^(-((6 : ℤ)*r+14))*N^(-6 : ℤ) := by
  unfold prefactor
  rw [show -((3 : ℤ)*((r+1 : ℕ) : ℤ)^2+11*(r+1 : ℕ)) =
      -((3 : ℤ)*(r : ℤ)^2+11*r)+ -((6 : ℤ)*r+14) by push_cast; ring,
    show -((6 : ℤ)*(r+1 : ℕ)) = -((6 : ℤ)*r)+(-6) by push_cast; ring,
    zpow_add₀ hv,zpow_add₀ hN]
  ring

/-- The product telescopes only after checking every q-only cancellation factor,
including the base factor. No assertion about generic final denominators suffices. -/
theorem product_formula (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) (r : ℕ)
    (hq : ∀ j ≤ r, qFactor v N j ≠ 0) :
    (∏ j ∈ Finset.range r, step v N (v^j) Y) =
      prefactor v N r*(qFactor v N r/qFactor v N 0)*
        ∏ j ∈ Finset.range r, pointFactor v N Y j := by
  induction r with
  | zero => simp [prefactor,hq 0 (by omega)]
  | succ r ih =>
    rw [Finset.prod_range_succ,ih (fun j hj => hq j (by omega)),step_factor v N Y hv r,
      prefactor_succ v N hv hN,Finset.prod_range_succ]
    have hc : (qFactor v N r/qFactor v N 0)*(qFactor v N (r+1)/qFactor v N r) =
        qFactor v N (r+1)/qFactor v N 0 := by
      field_simp [hq r (by omega),hq 0 (by omega)]
    calc
      _ = (prefactor v N r*v^(-((6 : ℤ)*r+14))*N^(-6 : ℤ))*
          ((qFactor v N r/qFactor v N 0)*(qFactor v N (r+1)/qFactor v N r))*
          ((∏ j ∈ Finset.range r, pointFactor v N Y j)*pointFactor v N Y r) := by ring
      _ = _ := by rw [hc]

theorem lattice_qFactor_ne (v : K) [Ore.QGeneric v] (n j : ℕ) : qFactor v (v^n) j ≠ 0 := by
  unfold qFactor
  rw [← pow_mul,← pow_add]
  exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))

theorem lattice_point_denominator_ne (v : K) [Ore.QGeneric v] (n k j : ℕ)
    (hk : k ≤ n+1) : v^(2*j+4)*(v^n)^2-v^(2*k) ≠ 0 := by
  apply sub_ne_zero.mpr
  rw [← pow_mul,← pow_add]
  intro h
  have he := Ore.qpow_injective v h
  omega

/-- Lattice specialization derives every q-only cancellation guard. Point-factor
regularity is supplied separately by lattice_point_denominator_ne. -/
theorem lattice_product (v : K) [Ore.QGeneric v] (n k r : ℕ) :
    (∏ j ∈ Finset.range r, step v (v^n) (v^j) (v^(2*k))) =
      prefactor v (v^n) r*(qFactor v (v^n) r/qFactor v (v^n) 0)*
        ∏ j ∈ Finset.range r, pointFactor v (v^n) (v^(2*k)) j :=
  product_formula v (v^n) _ Ore.QGeneric.ne_zero
    (pow_ne_zero _ Ore.QGeneric.ne_zero) r (fun j _ => lattice_qFactor_ne v n j)
/-- Exact formula used by diag_product_node, with no finite-offset restriction. -/
theorem producer_formula (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0) (r : ℕ)
    (hq : ∀ j ≤ r, v^(4*j+6)*N^4-1 ≠ 0) :
    (∏ j ∈ Finset.range r, step v N (v^j) Y) =
      v^(-((3 : ℤ)*(r : ℤ)^2+11*r))*N^(-((6 : ℤ)*r))*
        ((v^(4*r+6)*N^4-1)/(v^6*N^4-1))*
        ∏ j ∈ Finset.range r, (1-v^(2*j+4)*N^2*Y)/(v^(2*j+4)*N^2-Y) := by
  simpa only [prefactor,qFactor,pointFactor,Nat.mul_zero,zero_add] using
    product_formula v N Y hv hN r hq

/-- The actual ordered negative-leaf local diagonal equals the closed product. -/
theorem local_diagonal_closed (v : K) [Ore.QGeneric v] (n k1 k2 k3 r : ℕ) :
    FactoredColorSource811.localTransport v (v^n) (v^k1) (v^k2) (v^k3) r 3 1 1 =
      prefactor v (v^n) r*(qFactor v (v^n) r/qFactor v (v^n) 0)*
        ∏ j ∈ Finset.range r, pointFactor v (v^n) ((v^k3)^2) j := by
  rw [ColorPrefixSource811.last_localTransport]
  change (∏ j ∈ Finset.range r, step v (v^n) (v^j) ((v^k3)^2)) = _
  exact product_formula _ _ _ Ore.QGeneric.ne_zero
    (pow_ne_zero _ Ore.QGeneric.ne_zero) r (fun j _ => lattice_qFactor_ne v n j)

/-- Binding to the actual top summand, with the original support condition.
Every q-only factor and every point denominator is nonzero on this domain. -/
theorem actual_top_closed (v : K) [Ore.QGeneric v] (n k r : ℕ) (hk : k ≤ n+1) :
    QSeries.TwistedChannel.term false v k (n+r+1) =
      (prefactor v (v^n) r*(qFactor v (v^n) r/qFactor v (v^n) 0)*
        ∏ j ∈ Finset.range r, pointFactor v (v^n) (v^(2*k)) j)*
      QSeries.TwistedChannel.term false v k (n+1) := by
  rw [actual_top_product v n r k hk]
  rw [show (v^k)^2=v^(2*k) by rw [← pow_mul]; congr 1; omega]
  rw [lattice_product]

end
end JonesRec.Holonomic.Component3LeafProduct811
