import JonesRec.Engine.Algorithm
import JonesRec.SkeinUV.RuntimeFactorials
import JonesRec.SkeinUV.Twist

/-! Connect the symbolic runtime's regular specialization to the existing
integer-color engine definitions used by the TL correctness development. -/
namespace JonesRec.SkeinUV
variable {K : Type*} [Field K]

theorem balanced_eq_engine (A : Kˣ) (n : ℕ)
    (hden : (A : K)^2 - (A : K)^(-2 : ℤ) ≠ 0) :
    balanced A n = Engine.qint (A : K) n := by
  have h := balanced_mul A n
  have hv : balanced A n =
      ((A : K)^(2*(n : ℤ)) - (A : K)^(-(2*(n : ℤ)))) /
        ((A : K)^2 - (A : K)^(-2 : ℤ)) := by
    apply (eq_div_iff hden).mpr
    simpa only [mul_comm] using h
  simpa [Engine.qint, zpow_ofNat] using hv

theorem quantumFactorial_eq_engine (A : Kˣ) (n : ℕ)
    (hden : (A : K)^2 - (A : K)^(-2 : ℤ) ≠ 0) :
    quantumFactorial A n = Engine.qfact (A : K) n := by
  induction n with
  | zero => simp [quantumFactorial, Engine.qfact]
  | succ n ih => rw [quantumFactorial_succ, Engine.qfact, ih, balanced_eq_engine A _ hden]

theorem genericFactorial_eq_engine (A : Kˣ) (a b : ℤ) (n : ℕ)
    (hden : (A : K)^2 - (A : K)^(-2 : ℤ) ≠ 0) :
    genericConstantFactorial A (A^a) (A^b) n = Engine.qfact (A : K) n := by
  rw [genericConstantFactorial_specialize A a b n hden, quantumFactorial_eq_engine A n hden]

end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.balanced_eq_engine
#print axioms JonesRec.SkeinUV.quantumFactorial_eq_engine
