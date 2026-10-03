import JonesRec.Holonomic.BornDiagonalPhysical811
import JonesRec.Holonomic.BornColorCompact811

/-! The genuine diagonal source coefficient in quantum and rational forms.
Each ratio is derived from defining factorial/channel expressions, not from
finite samples or a supplied diagonal recurrence. -/
namespace JonesRec.Holonomic.BornDiagonalCompact811
open QSeries QSeries.RacahNewton BirthStratumPrimitive811 BornDiagonalPhysical811
open ThirdEndpointTail811 BornPhysicalColor811 BornColorCompact811
noncomputable section
variable {K : Type*} [Field K]

def edgeDiagonalRatio (v : K) (n : ℕ) : K :=
  -1/(qn v ((n : ℤ)+1)^2*qn v (2*(n : ℤ)+2)*qn v (2*(n : ℤ)+3))

theorem edge_diagonal_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    NewtonSource811.edgeWeight v (n+1) (n+1)=
      edgeDiagonalRatio v n*NewtonSource811.edgeWeight v n n := by
  have hf (m : ℕ) : qfac v m ≠ 0 := qfac_ne_zero (quantum_generic v m) m le_rfl
  have hq (m : ℕ) (hm : 0 < m) : qn v (m : ℤ) ≠ 0 := quantum_generic v m m hm le_rfl
  have h2 : qfac v (2*n+2)=qfac v (2*n+1)*qn v (2*(n : ℤ)+2) := by
    convert qfac_succ v (2*n+1) using 1 <;> congr 1 <;> omega
  have h3 : qfac v (2*n+3)=qfac v (2*n+2)*qn v (2*(n : ℤ)+3) := by
    convert qfac_succ v (2*n+2) using 1 <;> congr 1 <;> omega
  have hn : qfac v (n+1)=qfac v n*qn v ((n : ℤ)+1) := by
    exact qfac_succ v n
  have hq1 : qn v ((n : ℤ)+1) ≠ 0 := by convert hq (n+1) (by omega) using 1 <;> push_cast <;> ring
  have hq2 : qn v (2*(n : ℤ)+2) ≠ 0 := by convert hq (2*n+2) (by omega) using 1 <;> push_cast <;> ring
  have hq3 : qn v (2*(n : ℤ)+3) ≠ 0 := by convert hq (2*n+3) (by omega) using 1 <;> push_cast <;> ring
  unfold NewtonSource811.edgeWeight edgeDiagonalRatio
  rw [Nat.sub_self,Nat.sub_self,qfac_zero,
    show n+1+(n+1)+1=2*n+3 by omega,show n+n+1=2*n+1 by omega,h3,h2,hn,pow_succ]
  field_simp [hf n,hf (2*n+1),hq1,hq2,hq3]

def diagonalOutsideRatio (v : K) (n : ℕ) : K :=
  (v^(-((4 : ℤ)*n+6))*qn v ((n : ℤ)+1)/qn v ((n : ℤ)+2))*
    bornWeightRatio v n*edgeDiagonalRatio v n*
    (qn v (2*(n : ℤ)+2)*qn v (2*(n : ℤ)+3))*
    TwistedChannel.upperRatio true v 0 (n+1)*TwistedChannel.upperRatio false v 0 (n+1)

theorem actual_diagonal_outside (v : K) [Ore.QGeneric v] (n : ℕ) :
    born3Outside v (n+1) (n+1)=diagonalOutsideRatio v n*born3Outside v n n := by
  have h2 : qfac v (2*n+2)=qfac v (2*n+1)*qn v (2*(n : ℤ)+2) := by
    convert qfac_succ v (2*n+1) using 1 <;> congr 1 <;> omega
  have h3 : qfac v (2*n+3)=qfac v (2*n+2)*qn v (2*(n : ℤ)+3) := by
    convert qfac_succ v (2*n+2) using 1 <;> congr 1 <;> omega
  unfold born3Outside
  rw [ChannelNetwork811.scale_color,born_weight_color,edge_diagonal_color,
    leaf_top_removed true v (n+1),leaf_top_removed true v n,
    show 2*(n+1)+1=2*n+3 by omega,h3,h2,
    TwistedChannel.term_j_forward true v 0 (n+1) (by omega),
    TwistedChannel.term_j_forward false v 0 (n+1) (by omega)]
  unfold diagonalOutsideRatio
  ring

theorem actual_diagonal_coefficient (v : K) [Ore.QGeneric v] (n : ℕ) :
    diagonalCoefficient v n = qn v (2*(n : ℤ)+2)*diagonalOutsideRatio v n := by
  rw [diagonal_coefficient_ratio,actual_diagonal_outside]
  field_simp [BornPhysicalColor811.outside_ne v n n le_rfl]

def gamma (v N : K) : K :=
  -(v^2-1)*(v^10*N^4-1)^2*(v^2*N^2+1)*(v^4*N^2+1)/
    (v^17*N^8*(v^4*N^2-1)^2*(v^6*N^4-1))

theorem actual_rational_coefficient (v : K) [Ore.QGeneric v] (n : ℕ) :
    diagonalCoefficient v n = gamma v (v^n) := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hN : v^n≠0 := pow_ne_zero _ hv
  have hA : v^2*(v^n)^2-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hT : v^4*(v^n)^2-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hC : v^6*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hK : v^4*(v^n)^4-1≠0 := by
    rw [← pow_mul,← pow_add]
    exact sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by omega))
  have hB : v^2-1≠0 := sub_ne_zero.mpr (Ore.QGeneric.pow_ne_one _ (by decide))
  have hB' : -1+v^2≠0 := by convert hB using 1 <;> ring
  rw [actual_diagonal_coefficient]
  unfold diagonalOutsideRatio
  rw [scale_ratio,born_weight_ratio,positive_upper v n 0 (by omega),negative_upper]
  unfold edgeDiagonalRatio
  rw [qn_affine v hv 2 2 n,qn_affine v hv 2 3 n,
    show (n : ℤ)+1=1*(n : ℤ)+1 by ring,qn_affine v hv]
  unfold Q gamma
  simp only [zpow_ofNat,pow_zero,pow_one]
  field_simp [hv,hN,hA,hT,hC,hK,hB,hB'] <;> ring

/-- Genuine diagonal physical source readout, with the coefficient derived
symbolically from channels. This is not yet the stored D11 row comparison. -/
theorem actual_rational_diagonal_upper (v : K) [Ore.QGeneric v] (n : ℕ) :
    ThirdEndpointSource811.born3Source v (n+1) (n+1) 0 =
      gamma v (v^n)*dotProduct (PhysicalSecondCreatedPrefix811.prefixRow v n)
        (BornUpperConstraints811.upperSource8 v n) := by
  rw [← actual_rational_coefficient]
  exact actual_diagonal_upper v n

#print axioms actual_rational_diagonal_upper
#print axioms actual_rational_coefficient
#print axioms edge_diagonal_color
#print axioms actual_diagonal_outside
#print axioms actual_diagonal_coefficient
end
end JonesRec.Holonomic.BornDiagonalCompact811
