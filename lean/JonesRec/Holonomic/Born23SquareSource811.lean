import JonesRec.Holonomic.Born23Incident811

/-! The concrete finite self-square moment on the joint-born stratum.
Its elimination retains both the actual lower source and the actual child. -/
namespace JonesRec.Holonomic.Born23SquareSource811
open Born23Incident811 BirthStratumPrimitive811 RankFourPrimitive811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def squareSource (v : K) (n : ℕ) : K :=
  ∑ k ∈ Finset.range (n+1), weighted v n k 1/((v^k)^2-v^(-2:ℤ))^2

private theorem weighted_value (v : K) [Ore.QGeneric v] (n k : ℕ) :
    weighted v n k 1=value v (born23Outside v n) n k 0 := by
  simp [weighted,selected,value,forced_incident,mul_assoc]

theorem square_constraint (v : K) [Ore.QGeneric v] (n : ℕ) :
    gConst v (v^n)*Born23State811.source v n 1+
      gSelf v (v^n)*Born23State811.source v n 2+squareSource v n+
      forcedLowerCoefficient v (v^n)*forcedLower v (born23Outside v n) n+
      RankFourPrimitiveBinding811.literalBirth v (v^n)*Born23State811.source v n 3=0 := by
  have h := born23_source_constraint v n
  have hs : (∑ k ∈ Finset.range (n+1), shape v (v^n) ((v^k)^2)*
      value v (born23Outside v n) n k 0)=
      gConst v (v^n)*Born23State811.source v n 1+
        gSelf v (v^n)*Born23State811.source v n 2+squareSource v n := by
    rw [source_one,source_two]
    unfold squareSource
    rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k _
    rw [weighted_value]
    unfold shape
    ring
  rw [hs] at h
  exact h

theorem square_elimination (v : K) [Ore.QGeneric v] (n : ℕ) :
    squareSource v n=
      -(gConst v (v^n)*Born23State811.source v n 1+
        gSelf v (v^n)*Born23State811.source v n 2+
        forcedLowerCoefficient v (v^n)*forcedLower v (born23Outside v n) n+
        RankFourPrimitiveBinding811.literalBirth v (v^n)*Born23State811.source v n 3) := by
  linear_combination square_constraint v n

/-- An equality between concrete actual source combinations. The lower
coefficient is left visible until its specific outgoing-zero law is proved. -/
theorem row_reduction (v : K) [Ore.QGeneric v] (n : ℕ)
    (a0 a1 a2 aSquare aLower aChild : K) :
    a0*Born23State811.source v n 0+a1*Born23State811.source v n 1+
      a2*Born23State811.source v n 2+aSquare*squareSource v n+
      aLower*forcedLower v (born23Outside v n) n+aChild*Born23State811.source v n 3=
    a0*Born23State811.source v n 0+
      (a1-aSquare*gConst v (v^n))*Born23State811.source v n 1+
      (a2-aSquare*gSelf v (v^n))*Born23State811.source v n 2+
      (aLower-aSquare*forcedLowerCoefficient v (v^n))*forcedLower v (born23Outside v n) n+
      (aChild-aSquare*RankFourPrimitiveBinding811.literalBirth v (v^n))*Born23State811.source v n 3 := by
  rw [square_elimination]
  ring

#print axioms square_constraint
#print axioms square_elimination
#print axioms row_reduction
end
end JonesRec.Holonomic.Born23SquareSource811
