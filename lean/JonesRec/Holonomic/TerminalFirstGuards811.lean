import JonesRec.Holonomic.TerminalFirstRecipes811
import JonesRec.Holonomic.ThirdSourceGuard811

/-! Original endpoint-safe primitive factors on the actual first finite box.
Transcendence handles the two chart polynomials; QGeneric handles the future
endpoint difference. The singular raw weighted factor X-N^2 is excluded and
is explicitly proved to vanish at the old endpoint. -/
namespace JonesRec.Holonomic.TerminalFirstGuards811
open QSeries.RacahNewton ThirdSourceGuard811 DominantExponentCone
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem factor_binding (v N X : K) (i : Fin 20) :
    factorValue v N X i=
      (![X,v^2*X-1,v^2*N^2+1,1-v^2+v^4*N^2,v^4*N^2*X-1,
        v^3*N^2-1,v^3*N^2+1,1-N^2-v^2*N^2+v^4*N^4,
        v^4*X-1,v^6*N^2*X-1,v*N-1,v*N+1,v^2*N-1,v^2*N+1,
        X-N^2,N,v,v-1,v+1,X-v^2*N^2] : Fin 20 → K) i := by
  fin_cases i <;>
    simp [factorValue,factorCircuit,factorCircuit0,factorCircuit1,factorCircuit2,
      factorCircuit3,factorCircuit4,factorCircuit5,factorCircuit6,factorCircuit7,
      factorCircuit8,factorCircuit9,factorCircuit10,factorCircuit11,factorCircuit12,
      factorCircuit13,factorCircuit14,factorCircuit15,factorCircuit16,factorCircuit17,
      factorCircuit18,factorCircuit19,eval] <;> ring

theorem actual_guard (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n k : ℕ) (hk : k≤n) :
    Regular v (v^n) ((v^k)^2) := by
  refine ⟨fun i hi => ?_⟩
  rw [factor_binding]
  fin_cases i
  · exact pow_ne_zero _ (pow_ne_zero _ Ore.QGeneric.ne_zero)
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 2 0 2 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 2 2 0 (by decide) 1 n k
  · have h := value_ne_zero v hv (((4,2),0),1)
      [(((2,0),0),-1),(((0,0),0),1)] (by decide) n k
    convert h using 1 <;> simp [value] <;> ring
  · simpa [sub_eq_add_neg,mul_assoc] using monomial_add_ne v hv 4 2 2 (by decide) (-1) n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 3 2 0 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 3 2 0 (by decide) 1 n k
  · have h := value_ne_zero v hv (((4,4),0),1)
      [(((2,2),0),-1),(((0,2),0),-1),(((0,0),0),1)] (by decide) n k
    convert h using 1 <;> simp [value] <;> ring
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 4 0 2 (by decide) (-1) n k
  · simpa [sub_eq_add_neg,mul_assoc] using monomial_add_ne v hv 6 2 2 (by decide) (-1) n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 1 1 0 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 1 1 0 (by decide) 1 n k
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 2 1 0 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 2 1 0 (by decide) 1 n k
  · exact (hi rfl).elim
  · exact pow_ne_zero _ Ore.QGeneric.ne_zero
  · exact Ore.QGeneric.ne_zero (q := v)
  · simpa [sub_eq_add_neg] using monomial_add_ne v hv 1 0 0 (by decide) (-1) n k
  · simpa using monomial_add_ne v hv 1 0 0 (by decide) 1 n k
  · change (v^k)^2-v^2*(v^n)^2≠0
    rw [← pow_mul,← pow_mul,← pow_add]
    exact power_difference_ne v _ _ (by omega)

theorem first_lower_guard (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) : Regular v (v^n) 1 := by
  simpa using actual_guard v hv n 0 (Nat.zero_le n)

theorem first_endpoint_guard (v : K) [Ore.QGeneric v] [Algebra ℚ K]
    (hv : Transcendental ℚ v) (n : ℕ) : Regular v (v^n) ((v^n)^2) :=
  actual_guard v hv n n le_rfl

theorem weighted_endpoint_factor_zero (v N : K) : factorValue v N (N^2) 14=0 := by
  rw [factor_binding]
  simp

#print axioms factor_binding
#print axioms actual_guard
#print axioms first_lower_guard
#print axioms first_endpoint_guard
#print axioms weighted_endpoint_factor_zero
end
end JonesRec.Holonomic.TerminalFirstGuards811
