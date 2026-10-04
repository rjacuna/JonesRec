import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.DirectGuard
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Denominator0
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Denominator1
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Denominator2
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Denominator3
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Denominator4
import JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Numerator
import JonesRec.Recon.CommonDenominatorCertificate
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Fractions
noncomputable section
open scoped BigOperators
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def a (v N Z Y : K) : Fin 5 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 10))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 2)))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.pow (.var 2) 2)))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2)))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.int (-1))]
def b (v N Z Y : K) : Fin 5 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 18) (.pow (.var 1) 12))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 12))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (1)) (.pow (.var 2) 1)))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.int (1))]
def c (v N Z Y : K) : Fin 5 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.mul (.int (1)) (.pow (.var 0) 2)),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.mul (.int (1)) (.pow (.var 0) 4)),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 3) 1))) (.mul (.int (1)) (.pow (.var 3) 2)))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 3) 1)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.pow (.var 3) 1)))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.pow (.var 2) 2))))]
def d (v N Z Y : K) : Fin 5 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 3) 1))) (.int (-1))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 3) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 3) 1))) (.int (1)))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 3) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 3) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 3) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))))]
def m (v N Z Y : K) : Fin 5 → K := ![Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 3) 1))) (.mul (.int (-1)) (.pow (.var 0) 2))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.int (1)),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.mul (.int (1)) (.pow (.var 0) 8)),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 3) 1))) (.mul (.int (-1)) (.pow (.var 0) 6))),
Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 4) (.pow (.var 3) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 4) (.pow (.var 3) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 4)))))]
theorem denominator_identities (v N Z Y : K) (i : Fin 5) :
    (b v N Z Y i*d v N Z Y i)*m v N Z Y i = CommonDenominatorR17C1.DirectGuard.denominator v N Z Y := by
  fin_cases i
  · have h := Denominator0.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,CommonDenominatorR17C1.DirectGuard.denominator,Denominator0.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
  · have h := Denominator1.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,CommonDenominatorR17C1.DirectGuard.denominator,Denominator1.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
  · have h := Denominator2.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,CommonDenominatorR17C1.DirectGuard.denominator,Denominator2.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
  · have h := Denominator3.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,CommonDenominatorR17C1.DirectGuard.denominator,Denominator3.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
  · have h := Denominator4.checked v N Z Y
    apply sub_eq_zero.mp
    convert h using 1 <;> norm_num [b,d,m,CommonDenominatorR17C1.DirectGuard.denominator,Denominator4.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!
theorem numerator_zero (v N Z Y : K) :
    (∑ i : Fin 5, (a v N Z Y i*c v N Z Y i)*m v N Z Y i) = 0 := by
  have h := Numerator.checked v N Z Y
  convert h using 1 <;>
    norm_num [Fin.sum_univ_succ, a,c,m,Numerator.circuit,Recon.PolynomialCircuit.eval,Matrix.cons_val,Fin.succ] <;> ring!

theorem fraction_identity (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    (∑ i : Fin 5, (a v (v^n) ((v^k3)^2) ((v^k2)^2) i /
      b v (v^n) ((v^k3)^2) ((v^k2)^2) i) *
      (c v (v^n) ((v^k3)^2) ((v^k2)^2) i /
      d v (v^n) ((v^k3)^2) ((v^k2)^2) i)) = 0 := by
  exact Recon.CommonDenominatorCertificate.products_eq_zero _ _ _ _ _ _
    (CommonDenominatorR17C1.DirectGuard.nonzero_at v n k2 k3 hk)
    (denominator_identities _ _ _ _) (numerator_zero _ _ _ _)
#print axioms denominator_identities
#print axioms numerator_zero
#print axioms fraction_identity
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR18C3.Fractions
