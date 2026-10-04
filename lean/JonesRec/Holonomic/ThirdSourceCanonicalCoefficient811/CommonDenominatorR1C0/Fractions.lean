import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.Fractions
import JonesRec.Holonomic.ThirdSourceMoments811
import JonesRec.Holonomic.ThirdSourceIndex811
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.Denominator0
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.Denominator1
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.Denominator2
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.Denominator3
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.Numerator
import JonesRec.Recon.CommonDenominatorCertificate
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.Fractions
noncomputable section
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def a (v N Z Y : K) : Fin 4 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 2))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2)))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.mul (.int (1)) (.pow (.var 2) 1)))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 2)))]
def b (v N Z Y : K) : Fin 4 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 3)))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.mul (.int (-1)) (.pow (.var 2) 1)))))]
def c (v N Z Y : K) : Fin 4 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.int (1)),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.mul (.int (1)) (.pow (.var 0) 2)),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 3) 1))))]
def d (v N Z Y : K) : Fin 4 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.int (1)),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 3) 1))) (.int (-1))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 3) 1))) (.int (-1))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1))) (.mul (.int (1)) (.pow (.var 2) 1))))]
def m (v N Z Y : K) : Fin 4 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1))) (.mul (.int (-1)) (.pow (.var 2) 1))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))]
def D (v N Z Y : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 4) (.pow (.var 3) 2))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 3) (.pow (.var 3) 1)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 4) (.pow (.var 3) 1)))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 4) (.pow (.var 3) 2)))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 2) (.pow (.var 3) 1))))))) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 3) (.pow (.var 3) 1))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 1)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))))))) (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 1))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 4) (.pow (.var 3) 1)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.pow (.var 3) 1)))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4)))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.pow (.var 3) 1)))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))))
theorem denominator_identities (v N Z Y : K) (i : Fin 4) : (b v N Z Y i*d v N Z Y i)*m v N Z Y i = D v N Z Y := by
  fin_cases i
  · have h := Denominator0.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,D,Denominator0.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
  · have h := Denominator1.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,D,Denominator1.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
  · have h := Denominator2.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,D,Denominator2.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
  · have h := Denominator3.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,D,Denominator3.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
theorem numerator_zero (v N Z Y : K) : (∑ i : Fin 4, (a v N Z Y i*c v N Z Y i)*m v N Z Y i) = 0 := by
  have h := Numerator.checked v N Z Y
  convert h using 1 <;> norm_num [Fin.sum_univ_succ,a,c,m,Numerator.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
theorem denominator_factor (v N Z Y : K) :
    ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.Fractions.D v N Z Y = D v N Z Y * (v^4*N^2*Y) := by
  simp only [D,ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.Fractions.D,
    Recon.PolynomialCircuit.eval,Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.cons_val_three]
  ring!
theorem denominator_ne_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    D v (v^n) ((v^k3)^2) ((v^k2)^2) ≠ 0 := by
  have h := ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C2.Fractions.denominator_ne_at v n k2 k3 hk
  rw [denominator_factor] at h
  exact (mul_ne_zero_iff.mp h).1

theorem fraction_identity (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) : (∑ i : Fin 4, (a v (v^n) ((v^k3)^2) ((v^k2)^2) i / b v (v^n) ((v^k3)^2) ((v^k2)^2) i)*(c v (v^n) ((v^k3)^2) ((v^k2)^2) i / d v (v^n) ((v^k3)^2) ((v^k2)^2) i)) = 0 := by
  exact Recon.CommonDenominatorCertificate.products_eq_zero _ _ _ _ _ _ (denominator_ne_at v n k2 k3 hk) (denominator_identities _ _ _ _) (numerator_zero _ _ _ _)
#print axioms denominator_identities
#print axioms numerator_zero
#print axioms denominator_factor
#print axioms denominator_ne_at
#print axioms fraction_identity
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR1C0.Fractions
