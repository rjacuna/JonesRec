import JonesRec.Holonomic.LowerFirstState811

/-! The auxiliary alpha3 source keeps its defining finite vertex sum and
the genuine next summand. Both color laws follow from range extension and
the literal vertex weight; no auxiliary source recurrence is assumed. -/
namespace JonesRec.Holonomic.LowerFirstAlpha811
open QSeries QSeries.RacahNewton LowerFirstState811
open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def gaugeRatio (v : K) (n : ℕ) : K := -v^(-2*(n:ℤ)-3)
def topRatio (v : K) (n : ℕ) : K :=
  v^(4*(n:ℤ)+9)*qn v (2*(n:ℤ)+5)/qn v (2*(n:ℤ)+3)
def colorMatrix (v : K) (n : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  !![gaugeRatio v n,gaugeRatio v n;0,topRatio v n]

theorem prefactor_color (v : K) (hv : v≠0) (n : ℕ) :
    LowerQBinomialSource811.prefactor v (n+1)=
      gaugeRatio v n*LowerQBinomialSource811.prefactor v n := by
  unfold LowerQBinomialSource811.prefactor gaugeRatio
  rw [pow_succ (-1:K) n]
  push_cast
  rw [show -((n:ℤ)+1)^2-2*((n:ℤ)+1)=(-2*(n:ℤ)-3)+(-(n:ℤ)^2-2*n) by ring,
    zpow_add₀ hv]
  ring

theorem alpha3_source_color (v : K) (hv : v≠0) (n : ℕ) :
    alpha3Source v (n+1)=gaugeRatio v n*(alpha3Source v n+alpha3Top v n) := by
  unfold alpha3Source alpha3Top ChannelWeights811.vertexOne
  rw [Finset.sum_range_succ,prefactor_color v hv n]
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show 2*((n:ℤ)+1)+1=2*n+3 by ring]
  ring

private theorem vertex_weight_three (v : K) (j : ℕ) :
    TwistedSource811.vertexWeight v 3 j=(-1)^j*v^(3*(j:ℤ)*(j+1)) := by
  have hs : ((-1:K)^j)^3=(-1)^j := by
    rw [pow_right_comm]
    norm_num
  unfold TwistedSource811.vertexWeight TwistedSource811.basicWeight
  rw [zpow_ofNat,mul_pow,hs,← zpow_natCast (v^((j:ℤ)*(j+1))) 3,← zpow_mul]
  congr 1
  ring

theorem vertex_weight_three_color (v : K) (hv : v≠0) (j : ℕ) :
    TwistedSource811.vertexWeight v 3 (j+1)=
      -v^(6*(j:ℤ)+6)*TwistedSource811.vertexWeight v 3 j := by
  rw [vertex_weight_three,vertex_weight_three,pow_succ (-1:K) j]
  push_cast
  rw [show 3*((j:ℤ)+1)*((j:ℤ)+1+1)=(6*(j:ℤ)+6)+3*j*(j+1) by ring,
    zpow_add₀ hv]
  ring

theorem label_zero (v : K) [Ore.QGeneric v] (j : ℕ) :
    NewtonSource811.labelFactor v j 0=1 := by
  simpa [NewtonSource811.labelFactor] using ChannelBoundary811.factorial_reciprocal v j

theorem alpha3_top_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    alpha3Top v (n+1)=topRatio v n*alpha3Top v n := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hq : qn v (2*(n:ℤ)+3)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat] using
      quantum_generic v (2*n+3) (2*n+3) (by omega) le_rfl
  unfold alpha3Top
  rw [prefactor_color v hv n,vertex_weight_three_color v hv (n+1),
    label_zero,label_zero]
  simp only [Nat.cast_add,Nat.cast_one,mul_one]
  unfold gaugeRatio topRatio
  rw [show 6*((n:ℤ)+1)+6=6*n+12 by ring,
    show 2*((n:ℤ)+1)+3=2*n+5 by ring]
  have he : v^(-2*(n:ℤ)-3)*v^(6*(n:ℤ)+12)=v^(4*(n:ℤ)+9) := by
    rw [← zpow_add₀ hv]
    congr 1
    ring
  field_simp [hq]
  linear_combination LowerQBinomialSource811.prefactor v n*
    TwistedSource811.vertexWeight v 3 (n+1)*qn v (2*(n:ℤ)+5)*he

theorem actual_alpha3_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    alpha3State2 v (n+1)=(colorMatrix v n).mulVec (alpha3State2 v n) := by
  ext a
  fin_cases a
  · simpa [alpha3State2,colorMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ,
      mul_add] using alpha3_source_color v Ore.QGeneric.ne_zero n
  · simpa [alpha3State2,colorMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_succ] using
      alpha3_top_color v n

#print axioms prefactor_color
#print axioms alpha3_source_color
#print axioms vertex_weight_three_color
#print axioms label_zero
#print axioms alpha3_top_color
#print axioms actual_alpha3_color
end
end JonesRec.Holonomic.LowerFirstAlpha811
