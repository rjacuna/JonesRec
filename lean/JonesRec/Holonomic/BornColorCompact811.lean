import JonesRec.Holonomic.PhysicalColorCompact811

/-! Quantum-to-rational bindings for the genuine born color coefficients.
No source vanishing or reconstructed recurrence is an input. -/
namespace JonesRec.Holonomic.BornColorCompact811
open QSeries QSeries.RacahNewton BornPhysicalColor811 ChannelState811Rational
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem qn_affine (v : K) (hv : v ≠ 0) (a b : ℤ) (n : ℕ) :
    qn v (a*(n : ℤ)+b) = Q v (v^b*(v^n)^a) := by
  rw [qn_eq_Q,TwistedChannel.power_affine v hv]

theorem reciprocal_top (v : K) [Ore.QGeneric v] (n : ℕ) :
    (qn v (2*(n : ℤ)+3))⁻¹ = v^2*(v^n)^2*(v^2-1)/(v^6*(v^n)^4-1) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  rw [qn_affine v hv]
  unfold Q
  simp only [zpow_ofNat]
  field_simp [hv,hN,hC] <;> ring

theorem scale_ratio (v : K) [Ore.QGeneric v] (n : ℕ) :
    v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2) =
      (v^2*(v^n)^2-1)/(v^5*(v^n)^4*(v^4*(v^n)^2-1)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hs : qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2) =
      v*(v^2*(v^n)^2-1)/(v^4*(v^n)^2-1) := by
    have h := edge_color_profile v n 0
    simpa [WeightedChannelState811.edgeColorRatio,colorEdge,mul_div_assoc] using h
  rw [show v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2) =
    v^(-((4 : ℤ)*n+6))*(qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2)) by ring,hs]
  rw [show -((4 : ℤ)*n+6)=(-4 : ℤ)*n+(-6) by ring,TwistedChannel.power_affine v hv]
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hT]

theorem born_weight_ratio (v : K) [Ore.QGeneric v] (n : ℕ) :
    bornWeightRatio v n = -(v^6*(v^n)^4-1)*(v^8*(v^n)^4-1)/
      (v^3*(v^n)^2*(v^4*(v^n)^2-1)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hd : v^2-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by decide))
  have hd' : -1+v^2 ≠ 0 := by convert hd using 1 <;> ring
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  unfold bornWeightRatio
  rw [qn_affine v hv,qn_affine v hv]
  rw [show (n : ℤ)+2=1*(n : ℤ)+2 by ring,qn_affine v hv]
  unfold Q
  simp only [zpow_one,zpow_ofNat]
  field_simp [hv,hN,hT,hd,hd'] <;> ring

theorem upper_profile (v : K) (hv : v ≠ 0) (positive : Bool) (k j : ℕ) :
    TwistedChannel.upperRatio positive v k j =
      TwistedChannel.shiftWeight positive v (v^j)*Q v (v^3*(v^j)^2)*
        Q v (v*(v^j)*(v^k))/(Q v (v*(v^j)^2)*Q v (v*(v^j)/(v^k))) := by
  have ht : qn v (2*((j : ℤ)+1)+1)=Q v (v^3*(v^j)^2) := by
    rw [show 2*((j : ℤ)+1)+1=2*(j : ℤ)+3 by ring,qn_affine v hv]
    simp only [zpow_ofNat]
  have hb : qn v (2*(j : ℤ)+1)=Q v (v*(v^j)^2) := by
    rw [qn_affine v hv]
    simp only [zpow_ofNat,pow_one]
  have hp : qn v ((j : ℤ)+k+1)=Q v (v*(v^j)*(v^k)) := by
    simpa only [zpow_one] using TwistedChannel.qn_sum_nat v hv j k 1
  have hm : qn v ((j : ℤ)+1-k)=Q v (v*(v^j)/(v^k)) := by
    have h := TwistedChannel.qn_difference_nat v hv j k 1
    simpa only [zpow_one,show (j : ℤ)-k+1=(j : ℤ)+1-k by ring] using h
  unfold TwistedChannel.upperRatio
  rw [ht,hb,hp,hm]

theorem positive_upper (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    TwistedChannel.upperRatio true v k (n+1) =
      v^6*(v^n)^4*(v^10*(v^n)^4-1)*(v^4*(v^n)^2*(v^k)^2-1)/
        ((v^6*(v^n)^4-1)*(v^4*(v^n)^2-(v^k)^2)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hV : v^k ≠ 0 := pow_ne_zero _ hv
  have hd : v^2-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by decide))
  have hd' : -1+v^2 ≠ 0 := by convert hd using 1 <;> ring
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hP : v^4*(v^n)^2-(v^k)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  rw [upper_profile v hv]
  simp only [pow_succ,TwistedChannel.shiftWeight,↓reduceIte]
  unfold Q
  field_simp [hv,hN,hV,hd,hd',hC,hP] <;> ring

theorem negative_upper (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedChannel.upperRatio false v 0 (n+1) =
      -(v^10*(v^n)^4-1)/(v^14*(v^n)^6*(v^6*(v^n)^4-1)) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hd : v^2-1 ≠ 0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by decide))
  have hd' : -1+v^2 ≠ 0 := by convert hd using 1 <;> ring
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  rw [upper_profile v hv]
  simp only [pow_succ,pow_zero,mul_one,div_one,TwistedChannel.shiftWeight,
    Bool.false_eq_true,↓reduceIte,zpow_neg,zpow_ofNat]
  unfold Q
  field_simp [hv,hN,hd,hd',hC,hT] <;> ring

def outside (v N Y : K) : K :=
  (v^2*N^2-1)*(v^4*N^2+1)*(v^10*N^4-1)^2*(v^2*N^2-Y)/
    (v^15*N^8*(v^4*N^2-1)^2*(v^6*N^4-1)*(v^4*N^2-Y))

theorem actual_outside_ratio (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    outsideColorRatio v n k = outside v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hT : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hP : v^4*(v^n)^2-(v^k)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)
  have hM : v^4*(v^n)^2*(v^k)^2-1 ≠ 0 :=
    (ThirdEndpointSource811.original_shape_denominators v n k).1
  unfold outsideColorRatio
  rw [scale_ratio,born_weight_ratio,edge_color_profile,positive_upper v n k hk,negative_upper]
  unfold outside colorEdge
  field_simp [hv,hN,hT,hC,hP,hM] <;> ring

def row (v N Y : K) (i : Fin 11) : K :=
  if h : i.val<10 then
    outside v N Y * v * PhysicalFirstColor811.firstCoefficients v N ⟨i.val,h⟩
  else outside v N Y * (v^2*N^2*(v^2-1)/(v^6*N^4-1))

theorem actual_row_coefficients (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    colorRow v n k = row v (v^n) ((v^k)^2) := by
  funext i
  unfold colorRow row
  rw [actual_outside_ratio v n k hk]
  split
  · rfl
  · rw [div_eq_mul_inv,reciprocal_top]

theorem actual_source_row (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    ThirdEndpointSource811.born3Source v (n+1) k 0 =
      dotProduct (row v (v^n) ((v^k)^2)) (ThirdEndpointSource811.born3Source v n k) := by
  rw [← actual_row_coefficients v n k hk]
  exact BornPhysicalColor811.actual_color_row v n k hk

#print axioms qn_affine
#print axioms reciprocal_top
#print axioms scale_ratio
#print axioms born_weight_ratio
#print axioms upper_profile
#print axioms positive_upper
#print axioms negative_upper
#print axioms actual_outside_ratio
#print axioms actual_row_coefficients
#print axioms actual_source_row
end
end JonesRec.Holonomic.BornColorCompact811
