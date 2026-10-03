import JonesRec.Holonomic.PhysicalFirstBorn811

/-! Actual first-prefix color identities for the physical born3 source.
The outside weight is retained on both sides; no annihilation assertion is
used to relate colors. The first-created child is kept explicitly. -/
namespace JonesRec.Holonomic.BornPhysicalColor811
open QSeries QSeries.RacahNewton BirthStratumPrimitive811 ThirdEndpointSource811
open PhysicalFirstColor811 PhysicalFirstBorn811 FirstAxisColorOne811 ChannelState811Rational
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem edge_color_profile (v : K) [Ore.QGeneric v] (n k : ℕ) :
    WeightedChannelState811.edgeColorRatio v n k = v * colorEdge v (v^n) ((v^k)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hV : v^k ≠ 0 := pow_ne_zero _ hv
  have hd : v-v⁻¹ ≠ 0 := by
    intro h
    have hq := quantum_generic v 1 1 (by omega) le_rfl
    simp [qn,h] at hq
  have ht := TwistedChannel.qn_difference_nat v hv n k 1
  rw [show (n : ℤ)-k+1=(n : ℤ)+1-k by ring] at ht
  simp only [zpow_one] at ht
  have hb : qn v ((n : ℤ)+k+2)=Q v (v^2*(v^n)*(v^k)) := by
    simpa only [zpow_ofNat] using TwistedChannel.qn_sum_nat v hv n k 2
  have hq : Q v (v^2*(v^n)*(v^k)) ≠ 0 := by
    rw [← hb]
    convert quantum_generic v (n+k+2) (n+k+2) (by omega) le_rfl using 1 <;> push_cast <;> ring
  have hm : v^2*(v^n)*(v^k)-(v^2*(v^n)*(v^k))⁻¹ ≠ 0 := by
    intro h
    apply hq
    simp only [Q,h,zero_div]
  have hp := (original_shape_denominators v n k).1
  have hv2 : v^2-1 ≠ 0 := by
    apply sub_ne_zero.mpr
    exact Ore.QGeneric.pow_ne_one _ (by decide)
  have hv2' : -1+v^2 ≠ 0 := by
    convert hv2 using 1 <;> ring
  unfold WeightedChannelState811.edgeColorRatio
  rw [ht,hb]
  unfold Q colorEdge
  field_simp [hv,hN,hV,hd,hm,hp,hv2,hv2'] <;> ring

theorem actual_old_prefix (v : K) [Ore.QGeneric v] (n k2 : ℕ) :
    born3Outside v n k2 *
      (∑ k1 ∈ Finset.range (n+1), NewtonSource811.edgeWeight v (n+1) k1 *
        TwistedChannel.source true v (n+1) k1 * TwoIndexChannel.source false v (n+1) k1 k2) =
      v * ∑ i : Fin 10, firstCoefficients v (v^n) i * born3Volume v n k2 i := by
  have hpoint (k1 : ℕ) (hk : k1 ∈ Finset.range (n+1)) :
      born3Outside v n k2 * (NewtonSource811.edgeWeight v (n+1) k1 *
        TwistedChannel.source true v (n+1) k1 * TwoIndexChannel.source false v (n+1) k1 k2) =
      v * ∑ i : Fin 10, firstCoefficients v (v^n) i *
        originalShape v (v^n) ((v^k1)^2) i *
          born3Atom v n k1 k2 (Boundary13State811.incident (originalIncident i)).1
            (Boundary13State811.incident (originalIncident i)).2 := by
    rw [ChannelNetwork811.edge_color v n k1 (by simpa using hk),
      TwistedChannel.source_n_succ,TwoIndexChannel.source_n_succ]
    change born3Outside v n k2 * ((WeightedChannelState811.edgeColorRatio v n k1 *
      NewtonSource811.edgeWeight v n k1) * _ * _) = _
    rw [edge_color_profile,edge_profile v (v^n) ((v^k1)^2) Ore.QGeneric.ne_zero
      (pow_ne_zero _ Ore.QGeneric.ne_zero) (original_shape_denominators v n k1).1]
    simp_rw [original_shape_binding v n k1]
    simp [firstCoefficients,born3Atom,ChannelState811.vec,TwoIndexChannel.state,
      TwistedChannel.state,Boundary13State811.shape,Boundary13State811.incident,
      originalIncident,Fin.sum_univ_succ,pole,div_eq_mul_inv]
    ring
  rw [Finset.mul_sum]
  rw [Finset.sum_congr rfl hpoint,← Finset.mul_sum,Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  simp only [born3Volume,Finset.mul_sum,mul_assoc]

theorem actual_complete_prefix (v : K) [Ore.QGeneric v] (n k2 : ℕ) :
    born3Outside v n k2 *
      (∑ k1 ∈ Finset.range (n+2), NewtonSource811.edgeWeight v (n+1) k1 *
        TwistedChannel.source true v (n+1) k1 * TwoIndexChannel.source false v (n+1) k1 k2) =
      v * (∑ i : Fin 10, firstCoefficients v (v^n) i * born3Volume v n k2 i) +
        child v (born3Outside v n k2) n k2 / qn v (2*(n : ℤ)+3) := by
  rw [show n+2=(n+1)+1 by omega,Finset.sum_range_succ,mul_add,
    actual_old_prefix,actual_created_prefix]
  unfold child
  ring

theorem volume_readout (v : K) (n k2 : ℕ) (i : Fin 10) :
    born3Source v n k2 i.castSucc = born3Volume v n k2 i := by
  simp [born3Source,i.isLt]

theorem child_readout (v : K) (n k2 : ℕ) :
    born3Source v n k2 10 = child v (born3Outside v n k2) n k2 := by
  simp [born3Source]

theorem physical_readout (v : K) (n k2 : ℕ) :
    born3Source v n k2 0 = born3Outside v n k2 *
      ∑ k1 ∈ Finset.range (n+1), NewtonSource811.edgeWeight v n k1 *
        TwistedChannel.source true v n k1 * TwoIndexChannel.source false v n k1 k2 := by
  simp [born3Source,born3Volume,originalShape,born3Atom,originalIncident,
    Boundary13State811.incident,ChannelState811.vec,TwistedChannel.state,
    TwoIndexChannel.state,Finset.mul_sum,mul_assoc]

/-- A cross-multiplied actual born color row, retaining both outside gauges
and the genuine first-created child. No outside ratio or source law is assumed. -/
theorem actual_born_color_cleared (v : K) [Ore.QGeneric v] (n k2 : ℕ) :
    born3Outside v n k2 * born3Source v (n+1) k2 0 =
      born3Outside v (n+1) k2 *
        (v*(∑ i : Fin 10, firstCoefficients v (v^n) i * born3Source v n k2 i.castSucc) +
          born3Source v n k2 10 / qn v (2*(n : ℤ)+3)) := by
  rw [physical_readout]
  simp_rw [volume_readout]
  rw [child_readout,← mul_assoc,
    mul_comm (born3Outside v n k2) (born3Outside v (n+1) k2),mul_assoc,
    actual_complete_prefix]

private theorem term_ne (v : K) [Ore.QGeneric v] (p : Bool) (k j : ℕ) (hk : k≤j) :
    TwistedChannel.term p v k j ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hw : TwistedChannel.weight p v j ≠ 0 := by
    cases p <;> simp [TwistedChannel.weight,zpow_ne_zero _ hv]
  have hr : rf v ((j : ℤ)-k) ≠ 0 := by
    rw [rf_of_nonneg v (by omega)]
    exact inv_ne_zero (hf _)
  have hq : qn v (2*(j : ℤ)+1) ≠ 0 := by
    convert quantum_generic v (2*j+1) (2*j+1) (by omega) le_rfl using 1 <;> push_cast <;> ring
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero hw (hf _)) hr) hq

theorem outside_ne (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2≤n) :
    born3Outside v n k2 ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hs (m : ℕ) : (-1 : K)^m ≠ 0 := pow_ne_zero m (neg_ne_zero.mpr one_ne_zero)
  have hq : qn v ((n : ℤ)+1) ≠ 0 := by
    convert quantum_generic v (n+1) (n+1) (by omega) le_rfl using 1 <;> push_cast <;> ring
  have hscale : TwistedSource811.scale v n ≠ 0 :=
    div_ne_zero (zpow_ne_zero _ hv) hq
  have hborn : RankFourPrimitive811.bornWeight v n ≠ 0 :=
    div_ne_zero (mul_ne_zero (hs _) (hf _)) (pow_ne_zero 2 (hf _))
  have hedge : NewtonSource811.edgeWeight v n k2 ≠ 0 :=
    div_ne_zero (mul_ne_zero (hs _) (hf _))
      (mul_ne_zero (pow_ne_zero 2 (hf _)) (hf _))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero hscale hborn) hedge)
    (term_ne v true k2 (n+1) (by omega))) (term_ne v false 0 (n+1) (by omega))

def bornWeightRatio (v : K) (n : ℕ) : K :=
  -qn v (2*(n : ℤ)+3)*qn v (2*(n : ℤ)+4) / qn v ((n : ℤ)+2)^2

theorem born_weight_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    RankFourPrimitive811.bornWeight v (n+1) =
      bornWeightRatio v n * RankFourPrimitive811.bornWeight v n := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hq : qn v ((n : ℤ)+2) ≠ 0 := by
    convert quantum_generic v (n+2) (n+2) (by omega) le_rfl using 1 <;> push_cast <;> ring
  have h1 : qfac v (2*n+3)=qfac v (2*n+2)*qn v (2*(n : ℤ)+3) := by
    convert qfac_succ v (2*n+2) using 1 <;> congr 1 <;> omega
  have h2 : qfac v (2*n+4)=qfac v (2*n+3)*qn v (2*(n : ℤ)+4) := by
    convert qfac_succ v (2*n+3) using 1 <;> congr 1 <;> omega
  have hn : qfac v (n+2)=qfac v (n+1)*qn v ((n : ℤ)+2) := by
    convert qfac_succ v (n+1) using 1 <;> congr 1 <;> omega
  unfold RankFourPrimitive811.bornWeight bornWeightRatio
  rw [show 2*(n+1)+2=2*n+4 by omega,show n+1+1=n+2 by omega,
    h2,h1,hn,show n+2=(n+1)+1 by omega,pow_succ]
  field_simp [hf (n+1),hq] <;> ring

def outsideColorRatio (v : K) (n k2 : ℕ) : K :=
  (v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2))*
    bornWeightRatio v n * WeightedChannelState811.edgeColorRatio v n k2 *
    TwistedChannel.upperRatio true v k2 (n+1) * TwistedChannel.upperRatio false v 0 (n+1)

theorem actual_outside_color (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2≤n) :
    born3Outside v (n+1) k2 = outsideColorRatio v n k2 * born3Outside v n k2 := by
  unfold born3Outside
  rw [ChannelNetwork811.scale_color,born_weight_color,ChannelNetwork811.edge_color v n k2 h2,
    TwistedChannel.term_j_forward true v k2 (n+1) (by omega),
    TwistedChannel.term_j_forward false v 0 (n+1) (by omega)]
  unfold outsideColorRatio WeightedChannelState811.edgeColorRatio
  ring

theorem actual_born_color (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2≤n) :
    born3Source v (n+1) k2 0 = outsideColorRatio v n k2 *
      (v*(∑ i : Fin 10, firstCoefficients v (v^n) i * born3Source v n k2 i.castSucc) +
        born3Source v n k2 10 / qn v (2*(n : ℤ)+3)) := by
  have h := actual_born_color_cleared v n k2
  rw [actual_outside_color v n k2 h2,
    mul_comm (outsideColorRatio v n k2) (born3Outside v n k2),mul_assoc] at h
  exact mul_left_cancel₀ (outside_ne v n k2 h2) h

def colorRow (v : K) (n k2 : ℕ) (i : Fin 11) : K :=
  if h : i.val<10 then outsideColorRatio v n k2 * v * firstCoefficients v (v^n) ⟨i.val,h⟩
  else outsideColorRatio v n k2 / qn v (2*(n : ℤ)+3)

theorem color_row_readout (v : K) (n k2 : ℕ) :
    dotProduct (colorRow v n k2) (born3Source v n k2) = outsideColorRatio v n k2 *
      (v*(∑ i : Fin 10, firstCoefficients v (v^n) i * born3Source v n k2 i.castSucc) +
        born3Source v n k2 10 / qn v (2*(n : ℤ)+3)) := by
  unfold dotProduct
  rw [Fin.sum_univ_castSucc]
  simp [colorRow,Finset.mul_sum,mul_add,mul_assoc,mul_comm,mul_left_comm,div_eq_mul_inv]

/-- The physical born color row is derived from actual finite sources, with
the true first-created child and proved outside cancellation. -/
theorem actual_color_row (v : K) [Ore.QGeneric v] (n k2 : ℕ) (h2 : k2≤n) :
    born3Source v (n+1) k2 0 = dotProduct (colorRow v n k2) (born3Source v n k2) := by
  rw [color_row_readout]
  exact actual_born_color v n k2 h2

#print axioms edge_color_profile
#print axioms actual_old_prefix
#print axioms actual_complete_prefix
#print axioms volume_readout
#print axioms child_readout
#print axioms physical_readout
#print axioms actual_born_color_cleared
#print axioms outside_ne
#print axioms born_weight_color
#print axioms actual_outside_color
#print axioms actual_born_color
#print axioms color_row_readout
#print axioms actual_color_row
end
end JonesRec.Holonomic.BornPhysicalColor811
