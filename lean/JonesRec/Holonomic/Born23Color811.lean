import JonesRec.Holonomic.Born23LocalCoefficients811
import JonesRec.Holonomic.Born23FluxBinding811

/-! The actual four-coordinate joint-born source color law.
The first three rows integrate the immutable selected incident scalar laws;
the fourth row is the already bound actual created-child color law. -/
namespace JonesRec.Holonomic.Born23Color811
open Born23CoefficientRecipes811 Born23LocalCoefficients811
open Born23ColorAssembly811 Born23Incident811 Born23IncidentRational811
open Born23FluxFactors811 Born23LowerCancellation811 RankFourPrimitive811
open scoped Matrix
noncomputable section
variable {K : Type*} [Field K]

def formalCreatedZero (v N : K) : K :=
  literalOutsideColor v N*negativeTopColor v N (v*N)/QSeries.Q v (v^3*N^2)
def formalCreatedOne (v N : K) : K :=
  positiveTopColor v N (v*N)*formalCreatedZero v N
def formalCreated (v N : K) : Fin 3 → K :=
  ![formalCreatedZero v N,formalCreatedOne v N,
    formalCreatedOne v N/((v*N)^2-v^(-2 : ℤ))]

theorem created_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    created v n=formalCreated v (v^n) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hq : QSeries.qn v (2*(n : ℤ)+3)=QSeries.Q v (v^3*(v^n)^2) := by
    have h := QSeries.TwistedChannel.qn_sum_nat v hv n n 3
    rw [show 2*(n : ℤ)+3=(n : ℤ)+n+3 by ring]
    rw [h]
    congr 1
    simp only [zpow_ofNat]
    ring
  have h0 : createdCoefficientZero v n=formalCreatedZero v (v^n) := by
    unfold createdCoefficientZero formalCreatedZero
    rw [outside_ratio_at,negative_top_at,hq,
      show v^(n+1)=v*(v^n) by rw [pow_succ]; ring]
  have h1 : createdCoefficientOne v n=formalCreatedOne v (v^n) := by
    unfold createdCoefficientOne formalCreatedOne
    rw [positive_top_at,h0,show v^(n+1)=v*(v^n) by rw [pow_succ]; ring]
  simp only [created,formalCreated,h0,h1,
    show v^(n+1)=v*(v^n) by rw [pow_succ]; ring]

theorem actual_local (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n) (r : Fin 3) :
    sourceTerm v n k r=
      a0 v (v^n) r*weighted v n k 0+a1 v (v^n) r*weighted v n k 1+
        a2 v (v^n) r*(weighted v n k 1/((v^k)^2-v^(-2 : ℤ)))+
        squareCoefficient v (v^n) r*(weighted v n k 1/((v^k)^2-v^(-2 : ℤ))^2)+
        dotProduct (Born23IncidentTelescope811.pullback v n
          (Born23FluxTransport811.actualFlux v n r)
          (Born23FluxTransport811.actualTerminal v n r) k) (weighted v n k) := by
  have h := Born23FluxFactors811.regular_at v n k (by omega : k ≤ n+1)
  have h1 : Born23FluxFactors811.Regular v (v^n) 1 := by
    simpa only [pow_zero,one_pow] using Born23FluxFactors811.regular_at v n 0 (by omega)
  have hlower := RankFourPrimitiveBinding811.lower_pole_ne v n k hk
  apply actual_local_of_row v n k hk r
  exact coefficient_row v (v^n) ((v^k)^2) h h1 r
    (fun c => Born23FluxBinding811.original_term_two v (v^n) ((v^k)^2) h hlower r c)
    (fun c => Born23FluxBinding811.original_term_four v (v^n) ((v^k)^2) h hlower r c)

def rowCoefficients (v : K) (n : ℕ) (r : Fin 3) : Fin 4 → K :=
  ![originalOutsideColorFactor v (v^n)*a0 v (v^n) r,
    originalOutsideColorFactor v (v^n)*(a1 v (v^n) r-squareCoefficient v (v^n) r*gConst v (v^n)),
    originalOutsideColorFactor v (v^n)*(a2 v (v^n) r-squareCoefficient v (v^n) r*gSelf v (v^n)),
    created v n r-originalOutsideColorFactor v (v^n)*squareCoefficient v (v^n) r*
      RankFourPrimitiveBinding811.literalBirth v (v^n)]

theorem actual_color_row (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3) :
    Born23State811.source v (n+1) r.castSucc=
      dotProduct (rowCoefficients v n r) (Born23State811.source v n) := by
  rw [assemble_actual_row v n r (a0 v (v^n) r) (a1 v (v^n) r) (a2 v (v^n) r)
    (fun k hk => actual_local v n k hk r)]
  simp only [rowCoefficients,dotProduct,Fin.sum_univ_four,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
    Matrix.head_cons,Matrix.tail_cons]

def colorMatrix (v : K) (n : ℕ) : Matrix (Fin 4) (Fin 4) K :=
  ![rowCoefficients v n 0,rowCoefficients v n 1,rowCoefficients v n 2,
    ![0,0,0,Born23State811.literal33 v (v^n)]]

theorem actual_color (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v (n+1)=(colorMatrix v n).mulVec (Born23State811.source v n) := by
  funext r
  have hr : r=0 ∨ r=1 ∨ r=2 ∨ r=3 := by omega
  rcases hr with rfl | rfl | rfl | rfl
  · exact actual_color_row v n 0
  · exact actual_color_row v n 1
  · exact actual_color_row v n 2
  · simpa only [colorMatrix,Matrix.mulVec,dotProduct,Fin.sum_univ_four,
      Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three,
      Matrix.head_cons,Matrix.tail_cons,zero_mul,zero_add,add_zero] using
      Born23State811.actual_last_row v n

def rowCoefficientsAt (v N : K) (r : Fin 3) : Fin 4 → K :=
  ![originalOutsideColorFactor v N*a0 v N r,
    originalOutsideColorFactor v N*(a1 v N r-squareCoefficient v N r*gConst v N),
    originalOutsideColorFactor v N*(a2 v N r-squareCoefficient v N r*gSelf v N),
    formalCreated v N r-originalOutsideColorFactor v N*squareCoefficient v N r*
      RankFourPrimitiveBinding811.literalBirth v N]

def colorMatrixAt (v N : K) : Matrix (Fin 4) (Fin 4) K :=
  ![rowCoefficientsAt v N 0,rowCoefficientsAt v N 1,rowCoefficientsAt v N 2,
    ![0,0,0,Born23State811.literal33 v N]]

theorem color_matrix_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    colorMatrix v n=colorMatrixAt v (v^n) := by
  unfold colorMatrix colorMatrixAt rowCoefficients rowCoefficientsAt
  rw [created_at]

theorem actual_color_at (v : K) [Ore.QGeneric v] (n : ℕ) :
    Born23State811.source v (n+1)=(colorMatrixAt v (v^n)).mulVec (Born23State811.source v n) := by
  rw [← color_matrix_at]
  exact actual_color v n

#print axioms created_at
#print axioms actual_local
#print axioms actual_color_row
#print axioms actual_color
#print axioms color_matrix_at
#print axioms actual_color_at
end
end JonesRec.Holonomic.Born23Color811
