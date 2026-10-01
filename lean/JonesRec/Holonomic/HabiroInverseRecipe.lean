import JonesRec.Holonomic.AffineGuardRecipe
import JonesRec.Holonomic.MixedRecipe
import JonesRec.Holonomic.HabiroKernelSupport

/-! A factorial presentation of the whole integer-lattice inverse kernel.
The lower support wall is a factorial/reciprocal-factorial guard, so no
piecewise natural-index conversion remains in the source expression. -/
namespace JonesRec.Holonomic.HabiroInverseRecipe
open JonesRec.Ore JonesRec.QSeries HabiroKernel HabiroKernelSupport
noncomputable section
variable {K : Type*} [Field K]

theorem weight_inv (v : K) (k i : ℤ) : weight v⁻¹ k i = weight v k i := by
  unfold weight
  split_ifs <;> simp only [inverseWeight_inv]

/-- Entire-lattice expression with affine factorial arguments and geometric
factors. The factorial pair at i enforces i≥0 without losing its boundary. -/
def properWeight (v : K) (k i : ℤ) : K :=
  (-1 : K)^(k+i) * ((v-v⁻¹)^(-2 : ℤ))^k *
    qn v (i+1) * qn v (2*i+2) *
    factorialZ v i * rf v i * rf v (k-i) * rf v (k+i+2)

theorem properWeight_eq_weight (v : K) [QGeneric (v^2)] (k i : ℤ) :
    properWeight v k i = weight v k i := by
  have hq : ∀ m : ℤ, 0 ≤ m → qn v (m+1) ≠ 0 := qn_int_succ_ne_zero v
  have hg := FactorialRecipe.factorialZ_mul_rf v hq i
  by_cases hi : 0 ≤ i
  · rw [if_pos hi] at hg
    by_cases hk : 0 ≤ k
    · lift i to ℕ using hi with i
      lift k to ℕ using hk with k
      rw [weight_nat]
      have hp : ((v-v⁻¹)^(-2 : ℤ))^(k : ℤ) = ((v-v⁻¹)^(2*k))⁻¹ := by
        rw [← zpow_mul]
        have he : (-2 : ℤ)*(k : ℤ) = -((2*k : ℕ) : ℤ) := by omega
        rw [he, zpow_neg, zpow_natCast]
      have hs : (-1 : K)^((k : ℤ)+(i : ℤ)) = (-1 : K)^(k+i) := by
        rw [← Nat.cast_add, zpow_natCast]
      simp only [properWeight, hp, hs, inverseWeight]
      calc
        _ = (-1 : K)^(k+i) * ((v-v⁻¹)^(2*k))⁻¹ *
            qn v ((i : ℤ)+1) * qn v (2*(i : ℤ)+2) *
            (factorialZ v (i : ℤ) * rf v (i : ℤ)) *
            rf v ((k : ℤ)-i) * rf v ((k : ℤ)+i+2) := by ring
        _ = _ := by rw [hg]; ring
    · have hz : rf v (k-i) = 0 := rf_of_neg v (by omega)
      simp [properWeight, hz, weight_negative_k v k i (by omega)]
  · have hz : factorialZ v i = 0 := factorialZ_of_neg v (by omega)
    simp [properWeight, hz, weight_negative_i v k i (by omega)]

theorem factorialZ_next_ratio (v : K) [QGeneric (v^2)] (m : ℤ) (hm : 0 ≤ m) :
    factorialZ v (m+1) * rf v m = qn v (m+1) := by
  have hg := FactorialRecipe.factorialZ_mul_rf v (qn_int_succ_ne_zero v) m
  rw [if_pos hm] at hg
  have he : factorialZ v (m+1) = factorialZ v m * qn v (m+1) := by
    lift m to ℕ using hm with m
    rw [show (m : ℤ)+1 = ((m+1 : ℕ) : ℤ) by omega]
    simp only [factorialZ, if_neg (show ¬ ((m+1 : ℕ) : ℤ) < 0 by omega),
      if_neg (show ¬ (m : ℤ) < 0 by omega), Int.toNat_natCast, qfac_succ]
    congr 2
  rw [he]
  calc
    _ = (factorialZ v m * rf v m) * qn v (m+1) := by ring
    _ = _ := by rw [hg, one_mul]

/-- An entirely factorial expression: two numerator factorials and four
reciprocal factorials. In particular rf(i) enforces the lower support wall. -/
def factorialWeight (v : K) (k i : ℤ) : K :=
  (-1 : K)^(k+i) * ((v-v⁻¹)^(-2 : ℤ))^k *
    factorialZ v (i+1) * factorialZ v (2*i+2) *
    rf v i * rf v (2*i+1) * rf v (k-i) * rf v (k+i+2)

theorem factorialWeight_eq_weight (v : K) [QGeneric (v^2)] (k i : ℤ) :
    factorialWeight v k i = weight v k i := by
  rw [← properWeight_eq_weight]
  by_cases hi : 0 ≤ i
  · have h1 := factorialZ_next_ratio v i hi
    have h2 := factorialZ_next_ratio v (2*i+1) (by omega)
    have he : 2*i+1+1 = 2*i+2 := by ring
    rw [he] at h2
    have hg := FactorialRecipe.factorialZ_mul_rf v (qn_int_succ_ne_zero v) i
    rw [if_pos hi] at hg
    simp only [factorialWeight, properWeight]
    calc
      _ = (-1 : K)^(k+i) * ((v-v⁻¹)^(-2 : ℤ))^k *
          (factorialZ v (i+1) * rf v i) *
          (factorialZ v (2*i+2) * rf v (2*i+1)) *
          rf v (k-i) * rf v (k+i+2) := by ring
      _ = _ := by
        rw [h1, h2]
        calc
          _ = (-1 : K)^(k+i) * ((v-v⁻¹)^(-2 : ℤ))^k * qn v (i+1) *
              qn v (2*i+2) * (factorialZ v i * rf v i) *
              rf v (k-i) * rf v (k+i+2) := by rw [hg]; ring
          _ = _ := by ring
  · simp [factorialWeight, properWeight, rf_of_neg v (show i < 0 by omega)]

def affine2 (c a b : ℤ) : AffineIndex 2 := ⟨c, ![a,b]⟩

@[simp] theorem affine2_eval (c a b : ℤ) (n : Index 2) :
    (affine2 c a b).eval n = c+a*n 0+b*n 1 := by
  simp [affine2, AffineIndex.eval, AffineIndex.linear, Fin.sum_univ_two]
  ring

/-- Explicit recipe used by the mixed-factorial compiler. -/
def data : FactorialRecipe.Data 2 :=
  ⟨affine2 0 1 1, [affine2 1 0 1, affine2 2 0 2],
    [affine2 0 0 1, affine2 1 0 2, affine2 0 1 (-1), affine2 2 1 1]⟩

theorem data_value (v : K) (n : Index 2) :
    FactorialRecipe.value v data n * ((v-v⁻¹)^(-2 : ℤ))^(n 0) =
      factorialWeight v (n 0) (n 1) := by
  simp only [FactorialRecipe.value, data, List.map_cons, List.map_nil,
    List.prod_cons, List.prod_nil, affine2_eval]
  simp only [zero_add, one_mul, zero_mul, add_zero, neg_one_mul]
  have he : 2+n 0+n 1 = n 0+n 1+2 := by ring
  have he' : 1+2*n 1 = 2*n 1+1 := by ring
  have he'' : 2+2*n 1 = 2*n 1+2 := by ring
  have hi : 1+n 1 = n 1+1 := by ring
  rw [he, he', he'', hi]
  simp only [factorialWeight]
  ring

/-- Actual all-index inverse weight in compiled factorial form. -/
theorem compiled_eq_weight (v : K) [QGeneric (v^2)] (n : Index 2) :
    FactorialRecipe.compiled v data n * ((v-v⁻¹)^(-2 : ℤ))^(n 0) =
      weight v (n 0) (n 1) := by
  rw [FactorialRecipe.compiled_eq_value, data_value, factorialWeight_eq_weight]

/-- All compiler inputs for the inverse kernel, including its geometric unit.
No representation witness or recurrence is supplied by the caller. -/
def compiledSource (v : K) : Seq 2 K :=
  MixedFactorialRelation.source v (MvPolynomial.C 1)
    ![(-1 : K) * (v-v⁻¹)^(-2 : ℤ), -1] (FactorialRecipe.zeroPhase 2)
    Finset.univ (fun j : Fin data.numerator.length => data.numerator[j.val])
    Finset.univ (fun j : Fin data.reciprocal.length => data.reciprocal[j.val])

theorem compiledSource_eq_weight (v : K) [QGeneric (v^2)] (n : Index 2) :
    compiledSource v n = weight v (n 0) (n 1) := by
  rw [← compiled_eq_weight v n]
  simp only [compiledSource, MixedFactorialRelation.source, PolynomialPrefactor.source,
    GeometricFactor.source, PhaseReciprocalProduct.source, QuadraticIndex.phase,
    FactorialRecipe.zeroPhase_eval, zpow_zero, one_mul, MvPolynomial.eval_C,
    ReciprocalProduct.source, NumeratorFactorialProduct.source,
    FactorialRecipe.compiled, data, affine2]
  simp only [GeometricFactor.value, Fin.prod_univ_two, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_zpow, zpow_zero, one_mul]
  ring

/-- Inverse kernel in the generic product-closed mixed recipe datatype. -/
def mixedData (v : K) : MixedRecipe.Data K 2 :=
  ⟨MvPolynomial.C 1, ![(-1 : K) * (v-v⁻¹)^(-2 : ℤ), -1],
    FactorialRecipe.zeroPhase 2, data.numerator, data.reciprocal⟩

theorem mixedData_compiled_eq (v : K) [QGeneric (v^2)] (n : Index 2) :
    MixedRecipe.compiled v (mixedData v) n = weight v (n 0) (n 1) :=
  compiledSource_eq_weight v n

theorem mixedData_bases_nonzero (v : K) [QGeneric (v^2)] (i : Fin 2) :
    (mixedData v).bases i ≠ 0 := by
  fin_cases i
  · exact mul_ne_zero (by simp) (zpow_ne_zero _ (quantum_unit_ne_zero v))
  · simp [mixedData]

/-- Construct the full mixed recipe for an inverse-kernel factor times any
other mixed source, after mapping the two kernel coordinates affinely. -/
def inverseProduct {r : ℕ} (v : K) (D : MixedRecipe.Data K r)
    (b : Fin 2 → AffineIndex r) : MixedRecipe.Data K r :=
  MixedRecipe.mul (MixedRecipe.substitute v (mixedData v) b) D

theorem inverseProduct_compiled {r : ℕ} (v : K) [QGeneric (v^2)]
    (D : MixedRecipe.Data K r) (b : Fin 2 → AffineIndex r) (n : Index r) :
    MixedRecipe.compiled v (inverseProduct v D b) n =
      weight v ((b 0).eval n) ((b 1).eval n) * MixedRecipe.compiled v D n := by
  rw [inverseProduct, MixedRecipe.mul_compiled v (parameter_ne_zero v),
    MixedRecipe.substitute_compiled v (parameter_ne_zero v) _ (mixedData_bases_nonzero v),
    mixedData_compiled_eq]

theorem inverseProduct_bases_nonzero {r : ℕ} (v : K) [QGeneric (v^2)]
    (D : MixedRecipe.Data K r) (hD : ∀ i, D.bases i ≠ 0)
    (b : Fin 2 → AffineIndex r) (i : Fin r) :
    (inverseProduct v D b).bases i ≠ 0 := by
  apply MixedRecipe.mul_bases_nonzero _ D _ hD
  intro j
  exact MixedRecipe.substitute_bases_nonzero v (parameter_ne_zero v) _
    (mixedData_bases_nonzero v) b j

/-- This exact proper expression therefore inherits the finite-support proof. -/
theorem properWeight_finiteSupport (v : K) [QGeneric (v^2)] (k : ℤ) :
    Function.HasFiniteSupport (properWeight v k) := by
  have he : properWeight v k = weight v k := funext (properWeight_eq_weight v k)
  rw [he]
  exact weight_finiteSupport v k

end
end JonesRec.Holonomic.HabiroInverseRecipe

#print axioms JonesRec.Holonomic.HabiroInverseRecipe.properWeight_eq_weight
#print axioms JonesRec.Holonomic.HabiroInverseRecipe.properWeight_finiteSupport
#print axioms JonesRec.Holonomic.HabiroInverseRecipe.compiled_eq_weight
#print axioms JonesRec.Holonomic.HabiroInverseRecipe.compiledSource_eq_weight

#print axioms JonesRec.Holonomic.HabiroInverseRecipe.mixedData_compiled_eq

#print axioms JonesRec.Holonomic.HabiroInverseRecipe.inverseProduct_compiled
