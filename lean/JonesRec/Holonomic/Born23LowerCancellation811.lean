import JonesRec.Holonomic.Born23FluxFactors811
import JonesRec.Holonomic.Born23SquareSource811
import JonesRec.Holonomic.Born23IncidentTelescope811

/-! Original self-square coefficients and the actual outgoing lower source.
Source records15,21,24 are retained from the immutable source bindings
SHA256 d4cb0df9683e3408480be5ce255ac262ae81341eaa83d87d7b04e6890001c80d.
The lower cancellation follows the actual square primitive, without rank
or annihilation assumptions. -/
namespace JonesRec.Holonomic.Born23LowerCancellation811
open Born23FluxFactors811 BirthStratumPrimitive811
open Recon.PolynomialCircuit
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def R8 (v N : K) : K := v^8*N^4+v^4*N^2-v^2*N^2-1
def R11 (v N : K) : K := 2*v^14*N^6-v^12*N^6+v^10*N^4-2*v^8*N^4-2*v^6*N^2+v^2*N^2+1

def squareNumerators (v N : K) : Fin 3 → K := ![
  (v^2*N^2-1)^2*(v^10*N^4-1)*(v^4*N^2-1),
  (v^2*N^2-1)^2*(v^10*N^4-1)^2*R8 v N*(v^4*N^2-1),
  (v^2*N^2-1)^2*(v^10*N^4-1)^2*R11 v N*(v^4*N^2-1)]
def squareDenominators (v N : K) : Fin 3 → K := ![
  -v^16*N^6*(v^2-1)*(v^6*N^4-1),
  -v^12*N^4*(v^2-1)^2*(v^6*N^4-1)^2,
  -v^10*N^4*(v^2-1)^2*(v^6*N^2-1)^2*(v^6*N^4-1)^2]
def squareCoefficient (v N : K) (r : Fin 3) : K := squareNumerators v N r/squareDenominators v N r

def originalNumeratorCircuitZero : Expr 4 := (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.var 3)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.var 3)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.var 3))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.var 3)))) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.var 3)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)))))) (.add (.add (.add (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.var 3)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.var 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.var 3))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.var 3)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.int (-1)))))))

def originalDenominatorCircuitZero : Expr 4 := (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 12))) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.var 3)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.var 3)))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 8)) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 8))) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.var 3)))))

def originalNumeratorCircuitOne : Expr 4 := (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.var 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.var 3))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.var 3)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.var 3))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.var 3)) (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 14)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.add (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.var 3)) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.var 3)))))) (.add (.add (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.var 3)) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.var 3)))) (.add (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.var 3)) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 12))))) (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.var 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.var 3)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.var 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.var 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.add (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.var 3))))) (.add (.add (.mul (.mul (.int (6)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.int (-4)) (.pow (.var 0) 14)) (.pow (.var 1) 6)))) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.var 3)) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)))))) (.add (.add (.add (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.var 3)) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)))) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.var 3)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.var 3))))) (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.var 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.int (-1))))))))

def originalDenominatorCircuitOne : Expr 4 := (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 14))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.var 3)))) (.add (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.var 3)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.pow (.var 1) 10)) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 10)))))) (.add (.add (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.var 3))) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.pow (.var 1) 6)))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.pow (.var 1) 6)) (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 6))) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.pow (.var 1) 4)) (.var 3)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.var 3)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.var 3)))))))

def originalNumeratorCircuitTwo : Expr 4 := (.add (.add (.add (.add (.add (.add (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 46)) (.pow (.var 1) 22)) (.var 3)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 44)) (.pow (.var 1) 22)) (.var 3))) (.add (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 44)) (.pow (.var 1) 20)) (.var 3)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 42)) (.pow (.var 1) 20)) (.var 3)) (.mul (.mul (.int (-2)) (.pow (.var 0) 42)) (.pow (.var 1) 20))))) (.add (.add (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 42)) (.pow (.var 1) 18)) (.var 3)) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 40)) (.pow (.var 1) 20)) (.var 3)) (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 20)))) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 40)) (.pow (.var 1) 18)) (.var 3)) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 40)) (.pow (.var 1) 18)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.var 3)))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 38)) (.pow (.var 1) 18)) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 38)) (.pow (.var 1) 16)) (.var 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.var 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 38)) (.pow (.var 1) 16)) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 36)) (.pow (.var 1) 18)) (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.var 3))))) (.add (.add (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 34)) (.pow (.var 1) 18)) (.var 3)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.var 3)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.add (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 34)) (.pow (.var 1) 14)) (.var 3)) (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 32)) (.pow (.var 1) 16)) (.var 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 14)) (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.add (.mul (.mul (.mul (.int (-6)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.var 3)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.var 3)) (.mul (.mul (.int (-5)) (.pow (.var 0) 32)) (.pow (.var 1) 14))))) (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 30)) (.pow (.var 1) 16)) (.add (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.var 3)) (.mul (.mul (.int (-6)) (.pow (.var 0) 30)) (.pow (.var 1) 14)))) (.add (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 30)) (.pow (.var 1) 12)) (.var 3)) (.add (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.var 3)) (.mul (.mul (.int (3)) (.pow (.var 0) 30)) (.pow (.var 1) 12)))))) (.add (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.add (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.var 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.var 3)))) (.add (.mul (.mul (.int (6)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.mul (.mul (.mul (.int (-9)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.var 3))))) (.add (.add (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 14)) (.var 3)) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.pow (.var 1) 10)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.add (.mul (.mul (.mul (.int (5)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.var 3)) (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.var 3)))))))) (.add (.add (.add (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.pow (.var 1) 12))) (.add (.mul (.mul (.mul (.int (6)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.var 3)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.var 3)) (.mul (.mul (.int (9)) (.pow (.var 0) 22)) (.pow (.var 1) 10))))) (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.pow (.var 1) 12)) (.add (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.var 3)) (.mul (.mul (.mul (.int (-4)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.var 3)))) (.add (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.pow (.var 1) 10)) (.var 3)) (.add (.mul (.mul (.int (-5)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.pow (.var 1) 10)))))) (.add (.add (.add (.mul (.mul (.mul (.int (-3)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.var 3)) (.add (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.var 3)) (.mul (.mul (.int (-6)) (.pow (.var 0) 18)) (.pow (.var 1) 8)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.pow (.var 1) 10)) (.add (.mul (.mul (.mul (.int (3)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 10)) (.var 3))))) (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.int (4)) (.pow (.var 0) 16)) (.pow (.var 1) 6)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.pow (.var 1) 8)) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.pow (.var 1) 8)) (.var 3))))))) (.add (.add (.add (.add (.mul (.mul (.int (3)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 8))) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 6)) (.var 3)) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.pow (.var 1) 6))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 8)) (.add (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 6)))) (.add (.mul (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.var 3)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)))))) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 6)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.pow (.var 1) 4)) (.var 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 6)) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4)) (.var 3)) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.pow (.var 1) 4))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.pow (.var 1) 2)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 4)) (.mul (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.pow (.var 1) 2)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.pow (.var 1) 2)) (.int (1)))))))))

def originalDenominatorCircuitTwo : Expr 4 := (.add (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 42)) (.pow (.var 1) 18)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 40)) (.pow (.var 1) 18)) (.mul (.mul (.int (-1)) (.pow (.var 0) 38)) (.pow (.var 1) 18)))) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 38)) (.pow (.var 1) 16)) (.var 3)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 36)) (.pow (.var 1) 16)) (.var 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 36)) (.pow (.var 1) 16))))) (.add (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 34)) (.pow (.var 1) 16)) (.var 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 36)) (.pow (.var 1) 14)) (.mul (.mul (.int (-4)) (.pow (.var 0) 34)) (.pow (.var 1) 16)))) (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 34)) (.pow (.var 1) 14)) (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 16))) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 14)) (.var 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 32)) (.pow (.var 1) 14)))))) (.add (.add (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 32)) (.pow (.var 1) 12)) (.var 3)) (.add (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 30)) (.pow (.var 1) 14)) (.var 3)) (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 14)))) (.add (.add (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 30)) (.pow (.var 1) 12)) (.var 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 14)) (.var 3))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 30)) (.pow (.var 1) 12)) (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 14))))) (.add (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 28)) (.pow (.var 1) 12)) (.var 3)) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 30)) (.pow (.var 1) 10)) (.mul (.mul (.int (8)) (.pow (.var 0) 28)) (.pow (.var 1) 12)))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 14)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 12)) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 28)) (.pow (.var 1) 10)) (.mul (.mul (.int (-4)) (.pow (.var 0) 26)) (.pow (.var 1) 12))))))) (.add (.add (.add (.add (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 26)) (.pow (.var 1) 10)) (.var 3)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 12)) (.var 3)) (.mul (.mul (.int (-1)) (.pow (.var 0) 26)) (.pow (.var 1) 10)))) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 26)) (.pow (.var 1) 8)) (.var 3)) (.add (.mul (.mul (.mul (.int (-8)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.var 3)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 12)) (.var 3))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 10)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 24)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 22)) (.pow (.var 1) 10)) (.var 3)))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 24)) (.pow (.var 1) 8)) (.mul (.mul (.int (-4)) (.pow (.var 0) 22)) (.pow (.var 1) 10))) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.int (-4)) (.pow (.var 0) 22)) (.pow (.var 1) 8)))))) (.add (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 10)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 8)) (.var 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.pow (.var 1) 8)))) (.add (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.pow (.var 1) 8)) (.var 3))) (.add (.mul (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 8)) (.var 3))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.pow (.var 1) 6)) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.pow (.var 1) 6)) (.var 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.pow (.var 1) 6)))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.pow (.var 1) 6)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.pow (.var 1) 4)) (.var 3))) (.add (.mul (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.pow (.var 1) 4)) (.var 3)) (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.pow (.var 1) 4)) (.var 3))))))))

def originalNumeratorCircuits : Fin 3 → Expr 4 := ![
  originalNumeratorCircuitZero,originalNumeratorCircuitOne,originalNumeratorCircuitTwo]
def originalDenominatorCircuits : Fin 3 → Expr 4 := ![
  originalDenominatorCircuitZero,originalDenominatorCircuitOne,originalDenominatorCircuitTwo]
def literalNumerator (v N : K) (r : Fin 3) : K :=
  eval (![v,N,1,1] : Fin 4 → K) (originalNumeratorCircuits r)
def literalDenominator (v N : K) (r : Fin 3) : K :=
  eval (![v,N,1,1] : Fin 4 → K) (originalDenominatorCircuits r)

theorem literal_numerators (v N : K) (r : Fin 3) :
    literalNumerator v N r=squareNumerators v N r*(v^4*N^2-1) := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;>
    simp [literalNumerator,originalNumeratorCircuits,originalNumeratorCircuitZero,
      originalNumeratorCircuitOne,originalNumeratorCircuitTwo,eval,squareNumerators,R8,R11] <;> ring

theorem literal_denominators (v N : K) (r : Fin 3) :
    literalDenominator v N r=squareDenominators v N r*(v^4*N^2-1) := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;>
    simp [literalDenominator,originalDenominatorCircuits,originalDenominatorCircuitZero,
      originalDenominatorCircuitOne,originalDenominatorCircuitTwo,eval,squareDenominators] <;> ring

theorem literal_square_coefficient (v N : K) (h : Regular v N 1) (r : Fin 3) :
    literalNumerator v N r/literalDenominator v N r=squareCoefficient v N r := by
  rw [literal_numerators,literal_denominators]
  exact mul_div_mul_right _ _ h.color2

theorem square_denominators_ne (v N : K) (h : Regular v N 1) (r : Fin 3) :
    squareDenominators v N r ≠ 0 := by
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;> simp only [squareDenominators,
    Matrix.cons_val_zero,Matrix.cons_val_one,Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons]
  all_goals apply_rules [h.v_ne,h.N_ne,h.quantum,h.odd,h.color3,mul_ne_zero,pow_ne_zero,neg_ne_zero.mpr]

theorem literal_denominators_ne (v N : K) (h : Regular v N 1) (r : Fin 3) :
    literalDenominator v N r ≠ 0 := by
  rw [literal_denominators]
  exact mul_ne_zero (square_denominators_ne v N h r) h.color2

def negativeLowerCoefficient (v N : K) (r : Fin 3) : K :=
  -flux v N 1 r 1*v*((v^6*N^4-1)/(v-v⁻¹))

theorem forced_lower_factored (v N : K) (h : Regular v N 1) :
    forcedLowerCoefficient v N= -v^10*N^2*(v^6*N^4-1)/((v^2-1)*(v^4*N^2-1)^2) := by
  unfold forcedLowerCoefficient RankFourPrimitive811.fluxCoefficient RankFourPrimitive811.C
    RankFourPrimitive811.common
  field_simp [h.v_ne,h.color1,h.color2,h.quantum]
  ring

theorem outgoing_lower_zero (v N : K) (h : Regular v N 1) (r : Fin 3) :
    negativeLowerCoefficient v N r-squareCoefficient v N r*forcedLowerCoefficient v N=0 := by
  rw [forced_lower_factored v N h]
  have hb : 1-v^4*N^2 ≠ 0 := by
    intro he
    apply h.color2
    linear_combination -he
  have hr : r=0 ∨ r=1 ∨ r=2 := by omega
  rcases hr with rfl | rfl | rfl <;>
    simp only [negativeLowerCoefficient,flux,Matrix.cons_val_zero,Matrix.cons_val_one,
      Matrix.cons_val_two,Matrix.head_cons,Matrix.tail_cons,numeratorZeroZero,denominatorZeroZero,
      numeratorZeroOne,denominatorZeroOne,numeratorOneOne,denominatorOneOne,numeratorTwoOne,
      denominatorTwoOne,squareCoefficient,squareNumerators,squareDenominators,P,Q,R8,R11]
  all_goals field_simp [h.v_ne,h.N_ne,h.color2,h.odd,h.color3,h.quantum,hb]
  all_goals ring

theorem actual_outgoing_lower_zero (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3) :
    negativeLowerCoefficient v (v^n) r-squareCoefficient v (v^n) r*forcedLowerCoefficient v (v^n)=0 := by
  have h : Regular v (v^n) 1 := by
    simpa only [pow_zero,one_pow] using regular_at v n 0 (by omega)
  exact outgoing_lower_zero v (v^n) h r

theorem actual_negative_lower_flux (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3) :
    -dotProduct (flux v (v^n) 1 r) (Born23Incident811.weighted v n 0)=
      negativeLowerCoefficient v (v^n) r*forcedLower v (born23Outside v n) n := by
  rw [Born23IncidentTelescope811.lower_flux v n _ (lower_first_zero v (v^n) r)]
  unfold negativeLowerCoefficient
  ring

theorem actual_lower_square_bridge (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 3) :
    -dotProduct (flux v (v^n) 1 r) (Born23Incident811.weighted v n 0)=
      (squareCoefficient v (v^n) r*forcedLowerCoefficient v (v^n))*
        forcedLower v (born23Outside v n) n := by
  rw [actual_negative_lower_flux,sub_eq_zero.mp (actual_outgoing_lower_zero v n r)]

#print axioms literal_numerators
#print axioms literal_denominators
#print axioms literal_square_coefficient
#print axioms forced_lower_factored
#print axioms outgoing_lower_zero
#print axioms actual_outgoing_lower_zero
#print axioms square_denominators_ne
#print axioms literal_denominators_ne
#print axioms actual_negative_lower_flux
#print axioms actual_lower_square_bridge
end
end JonesRec.Holonomic.Born23LowerCancellation811
