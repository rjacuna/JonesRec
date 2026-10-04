import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.SourceBindings
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.ActualCoefficient
open Fractions SourceBindings ThirdSourceTensorSelectedBinding811 ThirdSourceTensorCanonicalBinding811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxRecDepth 100000
set_option maxHeartbeats 1000000

def coefficient (v N Z Y : K) (i : Fin 4) : K := a v N Z Y i.castSucc / b v N Z Y i.castSucc

theorem negative_target_left (v N Z Y : K) : a v N Z Y 4 / b v N Z Y 4 = -1 := by
  simp [a,b,Recon.PolynomialCircuit.eval,Matrix.cons_val_four,Matrix.cons_val_three,Matrix.cons_val_two]

theorem actual_coefficient (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
  coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 0 * coreSelected v (v^n) ((v^k2)^2) 1 2 +
  coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 1 * coreSelected v (v^n) ((v^k2)^2) 7 2 +
  coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 2 * coreSelected v (v^n) ((v^k2)^2) 29 2 +
  coefficient v (v^n) ((v^k3)^2) ((v^k2)^2) 3 * coreWeight 1 v (v^n) ((v^k2)^2) ((v^k3)^2) 2 2 =
  ThirdSourceTensorNodeAffine811.a1 v (v^n) ((v^k3)^2) / ((v^k2)^2) := by
  have ho : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k3)^2) := by
    simpa using ThirdSourceIndex811.regular_at v n 0 k3 hk
  have hm := ThirdSourceMoments811.regular_at v n k2
  have hy : (v^k2)^2 ≠ 0 := pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)
  have h := fraction_identity v n k2 k3 hk
  rw [Fin.sum_univ_five] at h
  rw [← selected1,← selected7,← selected29,← weight22 _ _ _ _ ho hm hy,
    target _ _ _ _ ho hy,negative_target_left] at h
  simp only [neg_one_mul] at h
  apply sub_eq_zero.mp
  have h0 : (0:Fin 4).castSucc=(0:Fin 5) := rfl
  have h1 : (1:Fin 4).castSucc=(1:Fin 5) := rfl
  have h2 : (2:Fin 4).castSucc=(2:Fin 5) := rfl
  have h3 : (3:Fin 4).castSucc=(3:Fin 5) := rfl
  simpa only [coefficient,h0,h1,h2,h3,sub_eq_add_neg] using h
#print axioms actual_coefficient
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.ActualCoefficient
