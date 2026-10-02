import JonesRec.Holonomic.ChannelNetwork811Support

/-! Exact scalar source ratios. Interior restrictions are retained where a
moving factorial denominator would vanish at the upper support face. -/
namespace JonesRec.Holonomic.ChannelNetwork811
open QSeries QSeries.RacahNewton
variable {K : Type*} [Field K]

theorem edge_color (v : K) (n k : ℕ) (hk : k ≤ n) :
    NewtonSource811.edgeWeight v (n+1) k =
      qn v ((n : ℤ)+1-k)/qn v ((n : ℤ)+k+2)*NewtonSource811.edgeWeight v n k := by
  have he : n+1-k=(n-k)+1 := by omega
  have hz : ((n-k : ℕ) : ℤ)=(n : ℤ)-k := by omega
  unfold NewtonSource811.edgeWeight
  rw [he,qfac_succ,show n+1+k+1=(n+k+1)+1 by omega,qfac_succ]
  simp only [Nat.cast_add,Nat.cast_one,hz,div_eq_mul_inv,mul_inv_rev]
  rw [show (n : ℤ)+k+1+1=(n : ℤ)+k+2 by ring]
  ring

/-- This ratio is asserted only before the singular upper support face. -/
theorem edge_index_interior (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k < n) :
    NewtonSource811.edgeWeight v n (k+1) =
      -NewtonSource811.edgeWeight v n k /
        (qn v ((k : ℤ)+1)^2*qn v ((n : ℤ)-k)*qn v ((n : ℤ)+k+2)) := by
  have hf (m : ℕ) : qfac v m ≠ 0 :=
    qfac_ne_zero (quantum_generic v m) m le_rfl
  have hkn : qn v ((n : ℤ)-k) ≠ 0 := by
    rw [show (n : ℤ)-k=((n-k : ℕ) : ℤ) by omega]
    exact quantum_generic v (n-k) (n-k) (by omega) le_rfl
  have hk1 : qn v ((k : ℤ)+1) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      quantum_generic v (k+1) (k+1) (by omega) le_rfl
  have hnk : qn v ((n : ℤ)+k+2) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      quantum_generic v (n+k+2) (n+k+2) (by omega) le_rfl
  unfold NewtonSource811.edgeWeight
  conv_rhs => rw [show n-k=(n-(k+1))+1 by omega,qfac_succ]
  rw [pow_succ,qfac_succ,show n+(k+1)+1=(n+k+1)+1 by omega,qfac_succ]
  have hz : ((n-(k+1) : ℕ) : ℤ)+1=(n : ℤ)-k := by omega
  simp only [Nat.cast_add,Nat.cast_one,hz]
  rw [show (n : ℤ)+k+1+1=(n : ℤ)+k+2 by ring]
  field_simp [hf k,hf (n+k+1),hk1,hkn,hnk]

theorem scale_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedSource811.scale v (n+1) =
      v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2)*
        TwistedSource811.scale v n := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hn : qn v ((n : ℤ)+1) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_one] using
      quantum_generic v (n+1) (n+1) (by omega) le_rfl
  unfold TwistedSource811.scale
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show -((2 : ℤ)*(n+1)*(n+1+2)) =
    -((4 : ℤ)*n+6)+(-((2 : ℤ)*n*(n+2))) by ring,zpow_add₀ hv,
    show (n : ℤ)+1+1=(n : ℤ)+2 by ring]
  simp only [div_eq_mul_inv]
  field_simp [hn]

#print axioms edge_color
#print axioms edge_index_interior
#print axioms scale_color
end JonesRec.Holonomic.ChannelNetwork811
