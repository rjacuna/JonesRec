import JonesRec.Character.PolynomialCRT
import JonesRec.Character.Curves.K811
import Mathlib.FieldTheory.RatFunc.AsPolynomial

/-! Generated integral Bezout identities and the generic 1+3+10 CRT.
The nonvanishing hypotheses specify the localization explicitly.
This file proves polynomial algebra, not the skein comparison theorem. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace JonesRec.Character.Curves.K811CRT
open Polynomial
noncomputable section

def f0 {K : Type*} [CommRing K] (x : K) : K[X] :=
  X + C ((-1)*x^2+(2))

theorem f0_monic {K : Type*} [CommRing K] (x : K) : (f0 x).Monic := by
  unfold f0; monicity!

theorem f0_degree {K : Type*} [CommRing K] [Nontrivial K] (x : K) :
    (f0 x).natDegree = 1 := by unfold f0; compute_degree!

def f3 {K : Type*} [CommRing K] (x : K) : K[X] :=
  X^3 + C ((-2)*x^2)*X^2 + C (((1)*x^2+(2))*x^2+(-3))*X + C (((-2)*x^2+(4))*x^2+(-1))

theorem f3_monic {K : Type*} [CommRing K] (x : K) : (f3 x).Monic := by
  unfold f3; monicity!

theorem f3_degree {K : Type*} [CommRing K] [Nontrivial K] (x : K) :
    (f3 x).natDegree = 3 := by unfold f3; compute_degree!

def f10 {K : Type*} [CommRing K] (x : K) : K[X] :=
  X^10 + C ((-6)*x^2+(-1))*X^9 + C (((15)*x^2+(13))*x^2+(-9))*X^8 + C ((((-20)*x^2+(-50))*x^2+(41))*x^2+(9))*X^7 + C (((((15)*x^2+(90))*x^2+(-50))*x^2+(-92))*x^2+(27))*X^6 + C ((((((-6)*x^2+(-85))*x^2+(-30))*x^2+(276))*x^2+(-85))*x^2+(-27))*X^5 + C (((((((1)*x^2+(41))*x^2+(115))*x^2+(-334))*x^2+(-22))*x^2+(202))*x^2+(-30))*X^4 + C (((((((-8)*x^2+(-91))*x^2+(131))*x^2+(315))*x^2+(-448))*x^2+(55))*x^2+(30))*X^3 + C (((((((24)*x^2+(42))*x^2+(-343))*x^2+(321))*x^2+(110))*x^2+(-141))*x^2+(9))*X^2 + C (((((((-32)*x^2+(92))*x^2+(40))*x^2+(-297))*x^2+(213))*x^2+(-9))*x^2+(-10))*X + C (((((((16)*x^2+(-88))*x^2+(164))*x^2+(-106))*x^2+(-2))*x^2+(14))*x^2+(1))

theorem f10_monic {K : Type*} [CommRing K] (x : K) : (f10 x).Monic := by
  unfold f10; monicity!

theorem f10_degree {K : Type*} [CommRing K] [Nontrivial K] (x : K) :
    (f10 x).natDegree = 10 := by unfold f10; compute_degree!

theorem f3_character {K : Type*} [CommRing K] (x : K) :
    f3 x = K811.factor0 (C x) X := by
  simp only [f3, K811.factor0, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring

theorem f10_character {K : Type*} [CommRing K] (x : K) :
    f10 x = K811.factor1 (C x) X := by
  simp only [f10, K811.factor1, map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring

def a01 {R : Type*} [CommRing R] (x z : R) : R :=
  ((1)*z+(-2))*x^2+(((-1)*z+(2))*z+(-1))

def b01 {R : Type*} [CommRing R] (_x _z : R) : R :=
  1

def d01 {R : Type*} [CommRing R] (x : R) : R :=
  (1)*x^2+(-3)

theorem bezout01 {K : Type*} [CommRing K] (x : K) :
    a01 (C x) X * f0 x + b01 (C x) X * f3 x = C (d01 x) := by
  simp only [a01, b01, d01, f0, f3,
    map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring

theorem coprime01 {K : Type*} [Field K] (x : K) (hd : d01 x ≠ 0) :
    IsCoprime (f0 x) (f3 x) :=
  isCoprime_of_scaled_bezout _ _ _ _ _ hd (bezout01 x)

def md01 {R : Type*} [CommRing R] (x : R) : R :=
  ((1)*x^2+(-1))*x^2+(1)

theorem clear01 {K : Type*} [Field K] (m : K) (hm : m ≠ 0) :
    m^2 * d01 (m+m⁻¹) = md01 m := by
  simp only [d01, md01]
  field_simp [hm]
  ring

theorem md01_ne : md01 (RatFunc.X : RatFunc ℚ) ≠ 0 := by
  intro h
  have hp : md01 (X : ℚ[X]) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (by simpa [md01, map_ofNat] using h)
  have h0 := congrArg (Polynomial.eval (0 : ℚ)) hp
  norm_num [md01] at h0

theorem eigen_d01_ne : d01 ((RatFunc.X : RatFunc ℚ)+RatFunc.X⁻¹) ≠ 0 := by
  intro h
  have he := clear01 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  rw [h, mul_zero] at he
  exact md01_ne he.symm

def a02 {R : Type*} [CommRing R] (x z : R) : R :=
  (((((((((-1)*z+(8))*z+(-24))*z+(32))*z+(-16))*x^2+((((((5)*z+(-35))*z+(83))*z+(-58))*z+(-44))*z+(56)))*x^2+(((((((-10)*z+(60))*z+(-102))*z+(-23))*z+(183))*z+(-72))*z+(-52)))*x^2+((((((((10)*z+(-50))*z+(48))*z+(107))*z+(-178))*z+(-27))*z+(101))*z+(2)))*x^2+(((((((((-5)*z+(20))*z+(-2))*z+(-73))*z+(58))*z+(65))*z+(-63))*z+(-9))*z+(6)))*x^2+((((((((((1)*z+(-3))*z+(-3))*z+(15))*z+(-3))*z+(-21))*z+(12))*z+(6))*z+(-3))*z+(-4))

def b02 {R : Type*} [CommRing R] (_x _z : R) : R :=
  -1

def d02 {R : Type*} [CommRing R] (x : R) : R :=
  (2)*x^2+(-9)

theorem bezout02 {K : Type*} [CommRing K] (x : K) :
    a02 (C x) X * f0 x + b02 (C x) X * f10 x = C (d02 x) := by
  simp only [a02, b02, d02, f0, f10,
    map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring

theorem coprime02 {K : Type*} [Field K] (x : K) (hd : d02 x ≠ 0) :
    IsCoprime (f0 x) (f10 x) :=
  isCoprime_of_scaled_bezout _ _ _ _ _ hd (bezout02 x)

def md02 {R : Type*} [CommRing R] (x : R) : R :=
  ((2)*x^2+(-5))*x^2+(2)

theorem clear02 {K : Type*} [Field K] (m : K) (hm : m ≠ 0) :
    m^2 * d02 (m+m⁻¹) = md02 m := by
  simp only [d02, md02]
  field_simp [hm]
  ring

theorem md02_ne : md02 (RatFunc.X : RatFunc ℚ) ≠ 0 := by
  intro h
  have hp : md02 (X : ℚ[X]) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (by simpa [md02, map_ofNat] using h)
  have h0 := congrArg (Polynomial.eval (0 : ℚ)) hp
  norm_num [md02] at h0

theorem eigen_d02_ne : d02 ((RatFunc.X : RatFunc ℚ)+RatFunc.X⁻¹) ≠ 0 := by
  intro h
  have he := clear02 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  rw [h, mul_zero] at he
  exact md02_ne he.symm

def a12 {R : Type*} [CommRing R] (x z : R) : R :=
  (((((((((-4)*z+(24))*z+(-48))*z+(32))*x^2+(((((31)*z+(-172))*z+(300))*z+(-128))*z+(-64)))*x^2+((((((-93)*z+(438))*z+(-465))*z+(-482))*z+(920))*z+(-224)))*x^2+(((((((142)*z+(-522))*z+(12))*z+(1671))*z+(-1237))*z+(-824))*z+(656)))*x^2+((((((((-118)*z+(298))*z+(492))*z+(-1585))*z+(-116))*z+(2025))*z+(-595))*z+(-374)))*x^2+(((((((((51)*z+(-66))*z+(-372))*z+(519))*z+(744))*z+(-1173))*z+(-246))*z+(645))*z+(-102)))*x^2+((((((((-9)*z^2+(81))*z+(-27))*z+(-243))*z+(162))*z+(243))*z+(-243))*z^2+(63))

def b12 {R : Type*} [CommRing R] (x z : R) : R :=
  ((4)*x^2+((-15)*z+(6)))*x^2+(((9)*z+(9))*z+(-18))

def d12 {R : Type*} [CommRing R] (x : R) : R :=
  (((4)*x^2+(-36))*x^2+(108))*x^2+(-81)

theorem bezout12 {K : Type*} [CommRing K] (x : K) :
    a12 (C x) X * f3 x + b12 (C x) X * f10 x = C (d12 x) := by
  simp only [a12, b12, d12, f3, f10,
    map_add, map_mul, map_pow, map_neg, map_ofNat, map_one]; ring

theorem coprime12 {K : Type*} [Field K] (x : K) (hd : d12 x ≠ 0) :
    IsCoprime (f3 x) (f10 x) :=
  isCoprime_of_scaled_bezout _ _ _ _ _ hd (bezout12 x)

def md12 {R : Type*} [CommRing R] (x : R) : R :=
  ((((((4)*x^2+(-12))*x^2+(24))*x^2+(-1))*x^2+(24))*x^2+(-12))*x^2+(4)

theorem clear12 {K : Type*} [Field K] (m : K) (hm : m ≠ 0) :
    m^6 * d12 (m+m⁻¹) = md12 m := by
  simp only [d12, md12]
  field_simp [hm]
  ring

theorem md12_ne : md12 (RatFunc.X : RatFunc ℚ) ≠ 0 := by
  intro h
  have hp : md12 (X : ℚ[X]) = 0 :=
    (RatFunc.algebraMap_injective ℚ) (by simpa [md12, map_ofNat] using h)
  have h0 := congrArg (Polynomial.eval (0 : ℚ)) hp
  norm_num [md12] at h0

theorem eigen_d12_ne : d12 ((RatFunc.X : RatFunc ℚ)+RatFunc.X⁻¹) ≠ 0 := by
  intro h
  have he := clear12 (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero
  rw [h, mul_zero] at he
  exact md12_ne he.symm

noncomputable def decomposition {K : Type*} [Field K] (x : K)
    (h01 : d01 x ≠ 0) (h02 : d02 x ≠ 0) (h12 : d12 x ≠ 0) :
    AdjoinRoot (f0 x * (f3 x * f10 x)) ≃ₐ[K]
      (AdjoinRoot (f0 x) × (AdjoinRoot (f3 x) × AdjoinRoot (f10 x))) :=
  polynomialCRTThree _ _ _ (f0_monic x) (f3_monic x) (f10_monic x)
    (coprime01 x h01) (coprime02 x h02) (coprime12 x h12)

theorem ranks {K : Type*} [Field K] (x : K) :
    Module.finrank K (AdjoinRoot (f0 x)) = 1 ∧
    Module.finrank K (AdjoinRoot (f3 x)) = 3 ∧
    Module.finrank K (AdjoinRoot (f10 x)) = 10 := by
  simp only [(AdjoinRoot.powerBasis' (f0_monic x)).finrank,
    (AdjoinRoot.powerBasis' (f3_monic x)).finrank,
    (AdjoinRoot.powerBasis' (f10_monic x)).finrank]
  change (f0 x).natDegree = 1 ∧ (f3 x).natDegree = 3 ∧ (f10 x).natDegree = 10
  exact ⟨f0_degree x, f3_degree x, f10_degree x⟩

def genericMeridianTrace : RatFunc ℚ := RatFunc.X+RatFunc.X⁻¹

def eigenvalueDecomposition :
    AdjoinRoot (f0 genericMeridianTrace * (f3 genericMeridianTrace * f10 genericMeridianTrace)) ≃ₐ[RatFunc ℚ]
      (AdjoinRoot (f0 genericMeridianTrace) ×
        (AdjoinRoot (f3 genericMeridianTrace) × AdjoinRoot (f10 genericMeridianTrace))) :=
  decomposition genericMeridianTrace eigen_d01_ne eigen_d02_ne eigen_d12_ne

end
end JonesRec.Character.Curves.K811CRT
#print axioms JonesRec.Character.Curves.K811CRT.decomposition
#print axioms JonesRec.Character.Curves.K811CRT.eigenvalueDecomposition
#print axioms JonesRec.Character.Curves.K811CRT.ranks
