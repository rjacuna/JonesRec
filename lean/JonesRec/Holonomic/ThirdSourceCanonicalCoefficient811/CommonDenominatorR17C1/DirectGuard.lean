import JonesRec.Recon.PackedModularCircuit
import JonesRec.Holonomic.ThirdSourceIndex811
namespace JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.DirectGuard
open ThirdSourceIndex811 QSeries QSeries.RacahNewton
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
def denominator (v N Z Y : K) : K := Recon.PolynomialCircuit.eval ![v,N,Z,Y] (.add (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 28)) (.mul (.pow (.var 1) 12) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 28)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 12) (.mul (.pow (.var 2) 2) (.pow (.var 3) 1)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 12) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 3) (.pow (.var 3) 1)))) (.mul (.mul (.int (2)) (.pow (.var 0) 26)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 12) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))) (.mul (.mul (.int (1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 12) (.pow (.var 3) 2))))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3))) (.mul (.mul (.int (-4)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 2) (.pow (.var 3) 1))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 24)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 12) (.pow (.var 3) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 10) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (1)) (.pow (.var 0) 22)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2))))))))) (.add (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 20) (.pow (.var 1) 12))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 2) (.pow (.var 3) 1)))) (.mul (.mul (.int (2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.pow (.var 3) 1)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 3) 2))))))) (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (4)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.pow (.var 3) 1))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 1) (.pow (.var 3) 2)))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 3) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 1) (.pow (.var 3) 1)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))))))
theorem factor (v N Z Y : K) : denominator v N Z Y =
    N^6*v^14*(N^2-Z)*(v^2*Z-1)^2*(v^6*N^4-1)*(v^2*Y-1)^2 := by
  norm_num [denominator, Recon.PolynomialCircuit.eval] <;> ring!

/-- Nonvanishing on the original strict third-index domain; the second
index is arbitrary. No source identity or annihilation is assumed. -/
theorem nonzero_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3<n) :
    denominator v (v^n) ((v^k3)^2) ((v^k2)^2) ≠ 0 := by
  have h := regular_at v n k2 k3 hk
  have hy : v^2*(v^k2)^2-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (2+k2*2) (by omega)
  rw [factor]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (pow_ne_zero _ h.N_ne) (pow_ne_zero _ h.v_ne)) h.interior)
    (pow_ne_zero _ h.self)) h.color3) (pow_ne_zero _ hy)
#print axioms factor
#print axioms nonzero_at
end
end JonesRec.Holonomic.ThirdSourceCanonicalCoefficient811.CommonDenominatorR17C1.DirectGuard
