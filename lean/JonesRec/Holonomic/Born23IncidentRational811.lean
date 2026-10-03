import JonesRec.Holonomic.Born23Incident811

/-! Factored scalar recipe for the actual born23 selected color source.
The outside scalar and separate incident edge gauge match the retained
original-law provenance, with no affine matrix expansion. -/
namespace JonesRec.Holonomic.Born23IncidentRational811
open QSeries QSeries.RacahNewton Born23Incident811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def scaleColor (v N : K) : K := v^(-6:ℤ)*N^(-4:ℤ)*Q v (v*N)/Q v (v^2*N)
def Ucolor (v N : K) : K := -Q v (v^3*N^2)*Q v (v^4*N^2)/(Q v (v^2*N))^2
def forcedPositiveMiddleColor (v N : K) : K :=
  v^8*N^4*Q v (v^5*N^2)/Q v (v^3*N^2)
def forcedNegativeLeafColor (v N : K) : K :=
  -v^(-12:ℤ)*N^(-6:ℤ)*Q v (v^5*N^2)/Q v (v^3*N^2)
def literalOutsideColor (v N : K) : K :=
  scaleColor v N*(Ucolor v N)^2*forcedPositiveMiddleColor v N*forcedNegativeLeafColor v N
def originalOutsideColorFactor (v N : K) : K := incidentEdgeGauge v*literalOutsideColor v N

private theorem qn_color (v : K) (hv : v ≠ 0) (n : ℕ) (r : ℤ) :
    qn v (2*(n:ℤ)+r)=Q v (v^r*(v^n)^2) := by
  rw [show 2*(n:ℤ)+r=(n:ℤ)+n+r by ring,TwistedChannel.qn_sum_nat v hv]
  congr 1
  ring

private theorem positive_shift (v : K) (n : ℕ) :
    TwistedChannel.shiftWeight true v (v^(n+1))=v^8*(v^n)^4 := by
  simp only [TwistedChannel.shiftWeight,↓reduceIte,pow_succ]
  ring

private theorem negative_shift (v : K) (hv : v ≠ 0) (n : ℕ) :
    TwistedChannel.shiftWeight false v (v^(n+1))=-v^(-12:ℤ)*(v^n)^(-6:ℤ) := by
  simp only [TwistedChannel.shiftWeight,Bool.false_eq_true,↓reduceIte,pow_succ,
    zpow_neg,zpow_ofNat]
  field_simp [hv]

theorem outside_ratio_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    outsideRatio v n=literalOutsideColor v (v^n) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hq1 := TwistedChannel.qn_sum_nat v hv n 0 1
  have hq2 := TwistedChannel.qn_sum_nat v hv n 0 2
  simp only [Nat.cast_zero,add_zero,pow_zero,mul_one,zpow_ofNat,pow_one] at hq1 hq2
  unfold outsideRatio leafRatio literalOutsideColor scaleColor Ucolor
    forcedPositiveMiddleColor forcedNegativeLeafColor
  rw [hq1,hq2,qn_color v hv n 3,qn_color v hv n 4,qn_color v hv n 5,
    positive_shift,negative_shift v hv n,
    show -((4:ℤ)*n+6)=(-4)*(n:ℤ)+(-6) by ring,TwistedChannel.power_affine v hv]
  norm_num only [zpow_ofNat]

/-- The provenance outside factor is exactly `v` times the literal actual
outside color ratio; the separate unit is the first incident edge gauge. -/
theorem outside_factor_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    outsideColorFactor v n=originalOutsideColorFactor v (v^n) := by
  unfold outsideColorFactor originalOutsideColorFactor
  rw [outside_ratio_at]

def topQuantumRatio (v N V : K) : K :=
  Q v (v^5*N^2)*Q v (v^2*N*V)/(Q v (v^3*N^2)*Q v (v^2*N/V))
def positiveTopColor (v N V : K) : K := v^8*N^4*topQuantumRatio v N V
def negativeTopColor (v N V : K) : K := -v^(-4:ℤ)*N^(-2:ℤ)*topQuantumRatio v N V

theorem positive_top_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    positiveTopRatio v n k=positiveTopColor v (v^n) (v^k) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hqp := TwistedChannel.qn_sum_nat v hv n k 2
  have hqm := TwistedChannel.qn_difference_nat v hv n k 2
  simp only [zpow_ofNat] at hqp hqm
  rw [show (n:ℤ)-k+2=(n:ℤ)+2-k by ring] at hqm
  unfold positiveTopRatio TwistedChannel.upperRatio positiveTopColor topQuantumRatio
  simp only [Nat.cast_add,Nat.cast_one]
  rw [show 2*((n:ℤ)+1+1)+1=2*(n:ℤ)+5 by ring,
    show 2*((n:ℤ)+1)+1=2*(n:ℤ)+3 by ring,
    show (n:ℤ)+1+k+1=(n:ℤ)+k+2 by ring,
    show (n:ℤ)+1+1-k=(n:ℤ)+2-k by ring,
    qn_color v hv n 5,qn_color v hv n 3,hqp,hqm,positive_shift]
  norm_num only [zpow_ofNat]
  ring

theorem negative_top_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    negativeTopRatio v n k=negativeTopColor v (v^n) (v^k) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hq : qn v ((n:ℤ)+2) ≠ 0 := by
    simpa only [Nat.cast_add,Nat.cast_ofNat] using
      quantum_generic v (n+2) (n+2) (by omega) le_rfl
  have hqp := TwistedChannel.qn_sum_nat v hv n k 2
  have hqm := TwistedChannel.qn_difference_nat v hv n k 2
  simp only [zpow_ofNat] at hqp hqm
  rw [show (n:ℤ)-k+2=(n:ℤ)+2-k by ring] at hqm
  have hw : TwoIndexChannel.shiftWeight false v (v^(n+1))=-v^(-4:ℤ)*(v^n)^(-2:ℤ) := by
    simp only [TwoIndexChannel.shiftWeight,Bool.false_eq_true,↓reduceIte,pow_succ,
      zpow_neg,zpow_ofNat]
    field_simp [hv]
  unfold negativeTopRatio TwoIndexChannel.upperRatio
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,add_zero,sub_zero]
  rw [show 2*((n:ℤ)+1+1)+1=2*(n:ℤ)+5 by ring,
    show 2*((n:ℤ)+1)+1=2*(n:ℤ)+3 by ring,
    show (n:ℤ)+1+k+1=(n:ℤ)+k+2 by ring,
    show (n:ℤ)+1+1-k=(n:ℤ)+2-k by ring,
    show (n:ℤ)+1+1=(n:ℤ)+2 by ring,hw]
  have hc :
      -v^(-4:ℤ)*(v^n)^(-2:ℤ)*qn v (2*(n:ℤ)+5)*qn v ((n:ℤ)+k+2)*qn v ((n:ℤ)+2)/
        (qn v (2*(n:ℤ)+3)*qn v ((n:ℤ)+2-k)*qn v ((n:ℤ)+2))=
      -v^(-4:ℤ)*(v^n)^(-2:ℤ)*qn v (2*(n:ℤ)+5)*qn v ((n:ℤ)+k+2)/
        (qn v (2*(n:ℤ)+3)*qn v ((n:ℤ)+2-k)) := by
    field_simp [hq]
  rw [hc,qn_color v hv n 5,qn_color v hv n 3,hqp,hqm]
  unfold negativeTopColor topQuantumRatio
  norm_num only [zpow_ofNat]
  ring

/-- Selected source vectors of original records 15, 21, and 24, before their
scalar quotient reduction. The removed incident edge gauge is outside. -/
def originalSourceZero (v N V : K) : Fin 2 → K :=
  fun _ => fr v N (V^2)*negativeTopColor v N V
def originalSourceOne (v N V : K) : Fin 2 → K :=
  ![0,fr v N (V^2)*positiveTopColor v N V*negativeTopColor v N V]
def originalSourceTwo (v N V : K) : Fin 2 → K :=
  ![0,fr v N (V^2)*positiveTopColor v N V*negativeTopColor v N V/(V^2-v^(-2:ℤ))]

theorem original_source_zero (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    weighted v (n+1) k 0=originalOutsideColorFactor v (v^n)*
      dotProduct (originalSourceZero v (v^n) (v^k)) (weighted v n k) := by
  rw [weighted_color_zero v n k hk]
  unfold colorScalar
  rw [outside_factor_at,negative_top_at]
  simp only [dotProduct,originalSourceZero,Fin.sum_univ_two]
  ring

theorem original_source_one (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    weighted v (n+1) k 1=originalOutsideColorFactor v (v^n)*
      dotProduct (originalSourceOne v (v^n) (v^k)) (weighted v n k) := by
  rw [weighted_color_one v n k hk]
  unfold colorScalar
  rw [outside_factor_at,negative_top_at,positive_top_at]
  simp [dotProduct,originalSourceOne,Fin.sum_univ_two]
  ring

theorem original_source_two (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) :
    weighted v (n+1) k 1/((v^k)^2-v^(-2:ℤ))=originalOutsideColorFactor v (v^n)*
      dotProduct (originalSourceTwo v (v^n) (v^k)) (weighted v n k) := by
  rw [weighted_color_one v n k hk]
  unfold colorScalar
  rw [outside_factor_at,negative_top_at,positive_top_at]
  simp [dotProduct,originalSourceTwo,Fin.sum_univ_two]
  ring

#print axioms outside_ratio_at
#print axioms outside_factor_at
#print axioms positive_top_at
#print axioms negative_top_at
#print axioms original_source_zero
#print axioms original_source_one
#print axioms original_source_two
end
end JonesRec.Holonomic.Born23IncidentRational811
