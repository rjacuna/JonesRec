import JonesRec.Holonomic.SecondSourceTwoPrimitiveCanonical811
namespace JonesRec.Holonomic.ThirdSourceFluxLiteralPilot811
open Recon.PolynomialCircuit SecondSourceTwoPrimitive811
noncomputable section
variable {K : Type*} [Field K]
def denominator0 : Expr 3 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (-1)) (.pow (.var 2) 1))))))

def originalFlux0 (v N Y Z : K) : K :=
  ((v^2*N^2*Z)/eval ![v,N,Z] denominator0 +
    (-Z/eval ![v,N,Z] denominator0)*Y)/Y

def linear0 (_v _N _Z : K) : K := 0
def zero0 (v N Z : K) : K := v^2*N^2*Z/eval ![v,N,Z] denominator0

theorem elementary (c t Y : K) (hc : c ≠ 0) (hY : Y ≠ 0) :
    (c*t-t*Y)/Y=c*t*(1/Y-1/c) := by
  field_simp [hc,hY] <;> ring

theorem literal_flux0 (v N Y Z : K) (hv : v ≠ 0) (hN : N ≠ 0) (hY : Y ≠ 0) :
    originalFlux0 v N Y Z=linear0 v N Z*primitive 0 v N Y+
      zero0 v N Z*primitive 1 v N Y := by
  have hc : v^2*N^2 ≠ 0 := mul_ne_zero (pow_ne_zero _ hv) (pow_ne_zero _ hN)
  convert elementary (v^2*N^2) (Z/eval ![v,N,Z] denominator0) Y hc hY using 1 <;>
    simp [originalFlux0,linear0,zero0,primitive,div_eq_mul_inv] <;> (ring_nf <;> simp)

#print axioms literal_flux0
end
end JonesRec.Holonomic.ThirdSourceFluxLiteralPilot811
