import JonesRec.Holonomic.Born23SourceSnapshot811
import JonesRec.Holonomic.Born23FluxTransport811
import JonesRec.Holonomic.Born23LowerCancellation811

/-! Finite assembly of the actual joint-born color sources.
The remaining premise is an explicit pointwise coefficient identity. It can
be supplied by the original scalar laws; no sequence annihilator or source
dimension premise occurs in this finite assembly theorem. -/
namespace JonesRec.Holonomic.Born23ColorAssembly811
open Born23Incident811 Born23IncidentRational811 Born23SourceSnapshot811
open Born23FluxTransport811 Born23LowerCancellation811 Born23SquareSource811
open Born23IncidentTelescope811 BirthStratumPrimitive811 RankFourPrimitive811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def sourceTerm (v : K) (n k : ℕ) : Fin 3 → K := ![
  (literalNumeratorZero v (v^n) ((v^k)^2)/literalDenominatorZero v (v^n) ((v^k)^2))*
    (weighted v n k 0+weighted v n k 1),
  (literalNumeratorOne v (v^n) ((v^k)^2)/literalDenominatorOne v (v^n) ((v^k)^2))*weighted v n k 1,
  (literalNumeratorTwo v (v^n) ((v^k)^2)/literalDenominatorTwo v (v^n) ((v^k)^2))*weighted v n k 1]
def created (v : K) (n : ℕ) : Fin 3 → K := ![
  createdCoefficientZero v n,createdCoefficientOne v n,
  createdCoefficientOne v n/((v^(n+1))^2-v^(-2:ℤ))]

theorem finite_sources (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3) :
    Born23State811.source v (n+1) r.castSucc=
      originalOutsideColorFactor v (v^n)*(∑ k ∈ Finset.range (n+1), sourceTerm v n k r)+
        created v n r*Born23State811.source v n 3 := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  have h0 : (0 : Fin 3).castSucc=(0 : Fin 4) := by decide
  have h1 : (1 : Fin 3).castSucc=(1 : Fin 4) := by decide
  have h2 : (2 : Fin 3).castSucc=(2 : Fin 4) := by decide
  rcases hr with rfl | rfl | rfl
  · simpa only [h0,sourceTerm,created,Matrix.cons_val_zero] using finite_literal_zero v n
  · simpa only [h1,sourceTerm,created,Matrix.cons_val_one,Matrix.cons_val_zero] using finite_literal_one v n
  · simpa only [h2,sourceTerm,created,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,
      div_mul_eq_mul_div] using finite_literal_two v n

/-- Pointwise scalar coefficient algebra is the only unbound input here.
The finite source definitions, lower endpoint, singular transport, actual
square moment, and created child have already been proved. -/
theorem assemble_actual_row (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3)
    (a0 a1 a2 : K)
    (hlocal : ∀ k, k ≤ n → sourceTerm v n k r=
      a0*weighted v n k 0+a1*weighted v n k 1+
        a2*(weighted v n k 1/((v^k)^2-v^(-2:ℤ)))+
        squareCoefficient v (v^n) r*(weighted v n k 1/((v^k)^2-v^(-2:ℤ))^2)+
        dotProduct (pullback v n (actualFlux v n r) (actualTerminal v n r) k) (weighted v n k)) :
    Born23State811.source v (n+1) r.castSucc=
      (originalOutsideColorFactor v (v^n)*a0)*Born23State811.source v n 0+
      (originalOutsideColorFactor v (v^n)*(a1-squareCoefficient v (v^n) r*gConst v (v^n)))*
        Born23State811.source v n 1+
      (originalOutsideColorFactor v (v^n)*(a2-squareCoefficient v (v^n) r*gSelf v (v^n)))*
        Born23State811.source v n 2+
      (created v n r-originalOutsideColorFactor v (v^n)*squareCoefficient v (v^n) r*
        RankFourPrimitiveBinding811.literalBirth v (v^n))*Born23State811.source v n 3 := by
  have hp := finite_actual_flux v n r
  simp only [actualFlux,pow_zero,one_pow] at hp
  rw [actual_lower_square_bridge] at hp
  have hs : (∑ k ∈ Finset.range (n+1), sourceTerm v n k r)=
      a0*Born23State811.source v n 0+a1*Born23State811.source v n 1+
        a2*Born23State811.source v n 2+squareCoefficient v (v^n) r*squareSource v n+
        (squareCoefficient v (v^n) r*forcedLowerCoefficient v (v^n))*
          forcedLower v (born23Outside v n) n := by
    rw [← hp,source_zero,source_one,source_two]
    unfold squareSource
    rw [Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,Finset.mul_sum,
      ← Finset.sum_add_distrib,← Finset.sum_add_distrib,← Finset.sum_add_distrib,
      ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro k hk
    exact hlocal k (Nat.le_of_lt_succ (Finset.mem_range.mp hk))
  rw [finite_sources v n r,hs,square_elimination]
  ring

#print axioms finite_sources
#print axioms assemble_actual_row
end
end JonesRec.Holonomic.Born23ColorAssembly811
