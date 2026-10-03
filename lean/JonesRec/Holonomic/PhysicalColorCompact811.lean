import JonesRec.Holonomic.BornPhysicalColor811

/-! Compact rational coefficients for actual physical color rows. These
identities retain the actual quantum factors before binding stored fractions. -/
namespace JonesRec.Holonomic.PhysicalColorCompact811
open QSeries ChannelState811Rational BornPhysicalColor811 PhysicalFirstBorn811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

def commonChild (v N Y Z : K) : K :=
  v^(-1 : ℤ)*N^(-2 : ℤ)*(v^2-1)*(v^2*N^2-1)/
    ((v^4*N^2-1)*(v^6*N^4-1))*colorEdge v N Y*colorEdge v N Z

theorem actual_face_coefficient (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    faceCoefficient v n k2 k3 = commonChild v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hN : v^n ≠ 0 := pow_ne_zero _ hv
  have hp : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hC : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hs : qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2) =
      v*(v^2*(v^n)^2-1)/(v^4*(v^n)^2-1) := by
    have h := edge_color_profile v n 0
    simpa [WeightedChannelState811.edgeColorRatio,colorEdge,mul_div_assoc] using h
  have ht : qn v (2*(n : ℤ)+3) = Q v (v^3*(v^n)^2) := by
    have h := TwistedChannel.qn_sum_nat v hv n n 3
    simpa only [zpow_ofNat,pow_two,mul_assoc,show (n : ℤ)+n+3=2*(n : ℤ)+3 by ring] using h
  unfold faceCoefficient
  rw [edge_color_profile,edge_color_profile,
    show v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2) =
      v^(-((4 : ℤ)*n+6))*(qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2)) by ring,hs,ht]
  rw [show -((4 : ℤ)*n+6)=(-4 : ℤ)*n+(-6) by ring,
    TwistedChannel.power_affine v hv]
  unfold commonChild Q
  simp only [zpow_neg,zpow_ofNat]
  field_simp [hv,hN,hp,hC] <;> ring

#print axioms actual_face_coefficient

def firstRow (v N Y Z : K) (it : Fin 11 × Fin 4) : K :=
  if h : it.1.val < 10 then
    FirstAxisColorOne811.remainingColor v N Y Z * PhysicalFirstColor811.firstCoefficients v N ⟨it.1.val,h⟩
  else commonChild v N Y Z

theorem actual_first_row_coefficients (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) :
    firstSourceRow v n k2 k3 = firstRow v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  funext it
  simp only [firstSourceRow,firstRow,actual_face_coefficient]

/-- Full new first-index box in compact physical coefficients. New second
and third faces are separate obligations. -/
theorem actual_first_source_row (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n) (h3 : k3 ≤ n) :
    (∑ k1 ∈ Finset.range (n+2), TwistedSource811.scale v (n+1)*
      ChannelNetwork811.term v (n+1) k1 k2 k3) =
      dotProduct (firstRow v (v^n) ((v^k2)^2) ((v^k3)^2))
        (ThirdEndpointSource811.source44 v n k2 k3) := by
  rw [← actual_first_row_coefficients]
  exact PhysicalFirstBorn811.actual_first_source_row v n k2 k3 h2 h3

#print axioms actual_first_row_coefficients
#print axioms actual_first_source_row
end
end JonesRec.Holonomic.PhysicalColorCompact811
