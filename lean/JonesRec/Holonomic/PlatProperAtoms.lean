import JonesRec.Holonomic.PlatTerms
import JonesRec.Engine.Plat.Algorithm

/-! Actual engine primitives in admissible half-label coordinates. The
coordinate change removes truncated subtraction and integer division from
the proper factorial and quadratic-exponential formulas. -/
namespace JonesRec.Holonomic.PlatProperAtoms
open JonesRec.QSeries JonesRec.TLC
noncomputable section
variable {K : Type*} [Field K]

theorem adm_half (m n p : ℕ) : Engine.adm (m+p) (m+n) (n+p) = true := by
  rw [Engine.adm_iff]
  omega

/-- Every admissible triple has integral nonnegative half-label coordinates;
this accounts for parity rather than discarding inadmissible slices. -/
theorem adm_iff_half (a b c : ℕ) : Engine.adm a b c = true ↔
    ∃ m n p : ℕ, a = m+p ∧ b = m+n ∧ c = n+p := by
  constructor
  · intro h
    rw [Engine.adm_iff] at h
    refine ⟨(a+b-c)/2, (b+c-a)/2, (a+c-b)/2, ?_⟩
    omega
  · rintro ⟨m,n,p,rfl,rfl,rfl⟩
    exact adm_half m n p

theorem rf_nat (v : K) (n : ℕ) : rf v (n : ℤ) = (qfac v n)⁻¹ := by
  rw [rf_of_nonneg _ (by omega), Int.toNat_natCast]

/-- Theta is a product of factorials and reciprocal factorials with affine
arguments; the identity is valid even at special parameter values. -/
theorem theta_half (A : K) (m n p : ℕ) :
    Engine.theta A (m+p) (m+n) (n+p) =
      (-1 : K)^(m+n+p) * qfac (A^2) (m+n+p+1) * qfac (A^2) m *
      qfac (A^2) n * qfac (A^2) p * rf (A^2) ((m : ℤ)+n) *
      rf (A^2) ((n : ℤ)+p) * rf (A^2) ((m : ℤ)+p) := by
  have hm : (m+p+(m+n)-(n+p))/2 = m := by omega
  have hn : (m+n+(n+p)-(m+p))/2 = n := by omega
  have hp : (m+p+(n+p)-(m+n))/2 = p := by omega
  simp only [Engine.theta, hm, hn, hp, Table.engine_qfact_eq_sq]
  rw [show (m : ℤ)+n = ((m+n : ℕ) : ℤ) by omega,
    show (n : ℤ)+p = ((n+p : ℕ) : ℤ) by omega,
    show (m : ℤ)+p = ((m+p : ℕ) : ℤ) by omega, rf_nat, rf_nat, rf_nat]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The engine divides by theta; its reciprocal also has a proper factorial
formula, rather than being treated as a reciprocal of an arbitrary sequence. -/
theorem theta_half_inv (A : K) (m n p : ℕ) :
    (Engine.theta A (m+p) (m+n) (n+p))⁻¹ =
      (-1 : K)^(m+n+p) * qfac (A^2) (m+n) * qfac (A^2) (n+p) *
      qfac (A^2) (m+p) * rf (A^2) ((m : ℤ)+n+p+1) *
      rf (A^2) m * rf (A^2) n * rf (A^2) p := by
  rw [theta_half]
  have hmn : (m : ℤ)+n = ((m+n : ℕ) : ℤ) := by omega
  have hnp : (n : ℤ)+p = ((n+p : ℕ) : ℤ) := by omega
  have hmp : (m : ℤ)+p = ((m+p : ℕ) : ℤ) := by omega
  have hs : (m : ℤ)+n+p+1 = ((m+n+p+1 : ℕ) : ℤ) := by omega
  rw [hs, hmn, hnp, hmp]
  simp only [rf_nat, mul_inv_rev, inv_inv, ← inv_pow, inv_neg, inv_one]
  ring

def twistExponent (m n p : ℤ) : ℤ := n*p - m*m - m*n - m*p - 2*m

/-- The twist phase is a quadratic polynomial on half-label coordinates.
Its parity sign has the affine exponent m. -/
theorem twist_half (A : K) (m n p : ℕ) (pos : Bool) :
    Engine.twist A (m+p) (m+n) (n+p) pos =
      (-1 : K)^m * A^(if pos then twistExponent m n p else -twistExponent m n p) := by
  have hm : (m+p+(m+n)-(n+p))/2 = m := by omega
  unfold Engine.twist
  rw [hm]
  have he : (((n+p)*((n+p)+2) : ℕ) : ℤ) - (((m+p)*((m+p)+2) : ℕ) : ℤ) -
      (((m+n)*((m+n)+2) : ℕ) : ℤ) = 2*twistExponent m n p := by
    unfold twistExponent
    push_cast
    ring
  rw [he]
  dsimp only
  have hh : (2*twistExponent (m : ℤ) n p)/2 = twistExponent m n p := by omega
  rw [hh]

/-- Half-perimeters in the order required by tetP/tetK; the final three
slots are paired with faces 12, 13, 14 respectively. -/
def tetHalfParams (a b e c d f : ℕ) : Fin 7 → ℤ :=
  ![((a+d+e)/2 : ℕ), ((b+c+e)/2 : ℕ), ((a+b+f)/2 : ℕ), ((c+d+f)/2 : ℕ),
    ((a+b+c+d)/2 : ℕ), ((b+d+e+f)/2 : ℕ), ((a+c+e+f)/2 : ℕ)]

def tetProperSummand (A : K) (a b e c d f : ℕ) (k : ℤ) : K :=
  let h := tetHalfParams a b e c d f
  tetP (A^2) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) *
    tetK (A^2) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6) k

theorem tetProperSummand_finiteSupport (A : K) (a b e c d f : ℕ) :
    Function.HasFiniteSupport (tetProperSummand A a b e c d f) := by
  let h := tetHalfParams a b e c d f
  exact (PlatTerms.tetK_finite_support (A^2) (h 0) (h 1) (h 2) (h 3) (h 4) (h 5) (h 6)).mul_right _

/-- The engine tetrahedron itself, not merely an independently defined
Racah sum, equals the finite-support integer-lattice proper sum. -/
theorem tet_eq_finsum_proper (A : K) (a b e c d f : ℕ)
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true)
    (h3 : Engine.adm a b f = true) (h4 : Engine.adm c d f = true) :
    Engine.tet A a b e c d f = ∑ᶠ k : ℤ, tetProperSummand A a b e c d f k := by
  rw [TLC.tet_eq_tetZ A a b e c d f h1 h2 h3 h4,
    PlatTerms.tetZ_eq_finsum _ _ _ _ _ _ _ _ (by omega) (by omega) (by omega), mul_finsum]
  rfl

/-- Supplying exact half-perimeters replaces every floor in the source
by an affine coordinate. Parity is recorded in seven linear equalities. -/
theorem tetHalfParams_of_halves (a b e c d f : ℕ) (h : Fin 7 → ℕ)
    (h0 : a+d+e = 2*h 0) (h1 : b+c+e = 2*h 1)
    (h2 : a+b+f = 2*h 2) (h3 : c+d+f = 2*h 3)
    (h4 : a+b+c+d = 2*h 4) (h5 : b+d+e+f = 2*h 5)
    (h6 : a+c+e+f = 2*h 6) :
    tetHalfParams a b e c d f = fun i => (h i : ℤ) := by
  funext i
  fin_cases i <;> simp [tetHalfParams, h0, h1, h2, h3, h4, h5, h6]

/-- Admissibility guarantees all seven half-perimeters are exact integers,
including the three four-edge sums used by the prefactor. -/
theorem tet_half_perimeters (a b e c d f : ℕ)
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true)
    (h3 : Engine.adm a b f = true) (h4 : Engine.adm c d f = true) :
    2*((a+d+e)/2) = a+d+e ∧ 2*((b+c+e)/2) = b+c+e ∧
    2*((a+b+f)/2) = a+b+f ∧ 2*((c+d+f)/2) = c+d+f ∧
    2*((a+b+c+d)/2) = a+b+c+d ∧ 2*((b+d+e+f)/2) = b+d+e+f ∧
    2*((a+c+e+f)/2) = a+c+e+f := by
  simp only [Engine.adm_iff] at h1 h2 h3 h4
  omega

/-- All twelve numerator factorial arguments b_j-a_i in the actual
tetrahedral prefactor are nonnegative on its admissible domain. -/
theorem tet_half_inequalities (a b e c d f : ℕ)
    (h1 : Engine.adm a d e = true) (h2 : Engine.adm b c e = true)
    (h3 : Engine.adm a b f = true) (h4 : Engine.adm c d f = true)
    (i : Fin 4) (j : Fin 3) :
    tetHalfParams a b e c d f ⟨i.val, by omega⟩ ≤
      tetHalfParams a b e c d f ⟨4+j.val, by omega⟩ := by
  simp only [Engine.adm_iff] at h1 h2 h3 h4
  fin_cases i <;> fin_cases j <;> simp [tetHalfParams] <;> omega

def recoupleProperSummand (A : K) (a b i c d j : ℕ) (k : ℤ) : K :=
  if Engine.adm a b i && Engine.adm c d i && Engine.adm a d j && Engine.adm b c j then
    tetProperSummand A a d i c b j k * Engine.loop A j /
      (Engine.theta A a d j * Engine.theta A b c j)
  else 0

theorem recouple_eq_finsum_proper (A : K) (a b i c d j : ℕ) :
    Engine.recouple A a b i c d j = ∑ᶠ k : ℤ, recoupleProperSummand A a b i c d j k := by
  by_cases h : (Engine.adm a b i && Engine.adm c d i && Engine.adm a d j && Engine.adm b c j) = true
  · have hs := h
    simp only [Bool.and_eq_true, Engine.adm_iff] at hs
    have hdc : Engine.adm d c i = true := by rw [Engine.adm_iff]; omega
    have hcb : Engine.adm c b j = true := by rw [Engine.adm_iff]; omega
    have hab : Engine.adm a b i = true := by rw [Engine.adm_iff]; omega
    have had : Engine.adm a d j = true := by rw [Engine.adm_iff]; omega
    simp only [Engine.recouple, recoupleProperSummand, h, if_true]
    rw [tet_eq_finsum_proper A a d i c b j hab hdc had hcb]
    simp only [div_eq_mul_inv, finsum_mul]
  · simp [Engine.recouple, recoupleProperSummand, h]

theorem recoupleProperSummand_finiteSupport (A : K) (a b i c d j : ℕ) :
    Function.HasFiniteSupport (recoupleProperSummand A a b i c d j) := by
  by_cases h : (Engine.adm a b i && Engine.adm c d i && Engine.adm a d j && Engine.adm b c j) = true
  · have he : recoupleProperSummand A a b i c d j = fun k =>
        tetProperSummand A a d i c b j k * Engine.loop A j *
          (Engine.theta A a d j * Engine.theta A b c j)⁻¹ := by
      funext k
      simp [recoupleProperSummand, h, div_eq_mul_inv]
    rw [he]
    exact ((tetProperSummand_finiteSupport A a d i c b j).mul_left _).mul_left _
  · have he : recoupleProperSummand A a b i c d j = fun _ => 0 := by
      funext k
      simp [recoupleProperSummand, h]
    rw [he]
    simp [Function.HasFiniteSupport]

/-- One actual plat generator block is a finite channel sum of double
proper sums. Each 6j factor has been expanded into its proved engine source;
the remaining theta reciprocals and twist have the half-coordinate formulas
above. No new recurrence hypothesis is introduced. -/
theorem blk_eq_double_finsum (A : K) (x n z : ℕ) (pos : Bool) (y y' : ℕ) :
    Engine.Plat.blk A x n z pos y y' =
      ((Engine.Plat.chE x n z).map fun e =>
        ∑ᶠ r : ℤ, ∑ᶠ s : ℤ,
          recoupleProperSummand A x n y n z e s * Engine.twist A n n e pos *
          Engine.Plat.wE A x n z e * recoupleProperSummand A x n y' n z e r *
          Engine.Plat.dY A x n z y').sum := by
  unfold Engine.Plat.blk
  congr 1
  apply List.map_congr_left
  intro e he
  rw [recouple_eq_finsum_proper A x n y n z e,
    recouple_eq_finsum_proper A x n y' n z e]
  simp only [finsum_mul, mul_finsum]

#print axioms adm_iff_half
#print axioms theta_half
#print axioms theta_half_inv
#print axioms twist_half
#print axioms tet_eq_finsum_proper
#print axioms recouple_eq_finsum_proper
#print axioms blk_eq_double_finsum
end
end JonesRec.Holonomic.PlatProperAtoms
