import JonesRec.Recon.Le.WindowP
import JonesRec.Recon.LaurentL1

/-! Support bounds and monomial gauges for candidate residuals.
These concern exact values at each index; they do not assert that a finite
prefix determines the sequence. The Laurent variable may be A or q. -/
namespace JonesRec.Holonomic
open LaurentPolynomial JonesRec.Recon

theorem supportedIn_finset_sum {ι : Type*} (s : Finset ι)
    (f : ι → ℤ[T;T⁻¹]) (lo hi : ℤ)
    (hf : ∀ i ∈ s, SupportedIn (f i) lo hi) :
    SupportedIn (∑ i ∈ s, f i) lo hi := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [SupportedIn]
  | @insert i s hnot ih =>
    rw [Finset.sum_insert hnot]
    exact (hf i (by simp)).add' (ih (fun j hj => hf j (by simp [hj])))

/-- Each summand is a coefficient times a Q-power times a shifted value.
The supplied common endpoints may be the min/max of the individual bands. -/
theorem residual_supportedIn {ι : Type*} (s : Finset ι)
    (F : ℕ → ℤ[T;T⁻¹]) (a : ι → ℤ[T;T⁻¹])
    (shift : ι → ℕ) (qpower : ι → ℤ)
    (flo fhi : ℕ → ℤ) (alo ahi : ι → ℤ) (n : ℕ) (lo hi : ℤ)
    (hF : ∀ m, SupportedIn (F m) (flo m) (fhi m))
    (ha : ∀ i ∈ s, SupportedIn (a i) (alo i) (ahi i))
    (hl : ∀ i ∈ s, lo ≤ alo i + qpower i * n + flo (n + shift i))
    (hh : ∀ i ∈ s, ahi i + qpower i * n + fhi (n + shift i) ≤ hi) :
    SupportedIn (∑ i ∈ s, a i * T (qpower i * n) * F (n + shift i)) lo hi := by
  apply supportedIn_finset_sum
  intro i his
  exact (((ha i his).mul' (supportedIn_T _)).mul' (hF _)).mono' (hl i his) (hh i his)

noncomputable def centerSequence (c : ℕ → ℤ) (F : ℕ → ℤ[T;T⁻¹]) (n : ℕ) : ℤ[T;T⁻¹] :=
  T (-c n) * F n

theorem centered_supportedIn (F : ℕ → ℤ[T;T⁻¹]) (c lo hi : ℕ → ℤ)
    (hF : ∀ n, SupportedIn (F n) (lo n) (hi n)) (n : ℕ) :
    SupportedIn (centerSequence c F n) (lo n - c n) (hi n - c n) := by
  have h := (supportedIn_T (-c n)).mul' (hF n)
  simpa [centerSequence, sub_eq_add_neg, add_comm] using h

/-- Monomial centering is invertible, including at the initial index. -/
theorem centerSequence_eq_zero_iff (F : ℕ → ℤ[T;T⁻¹]) (c : ℕ → ℤ) (n : ℕ) :
    centerSequence c F n = 0 ↔ F n = 0 := by
  constructor
  · intro h
    have h' := congrArg (fun p : ℤ[T;T⁻¹] => T (c n) * p) h
    simpa [centerSequence, ← mul_assoc, ← T_add] using h'
  · intro h
    simp [centerSequence, h]

/-- Conjugating the readout coefficients preserves the entire residual,
up to the invertible output monomial. No recurrence is assumed. -/
theorem centered_residual {ι : Type*} (s : Finset ι)
    (F : ℕ → ℤ[T;T⁻¹]) (c : ℕ → ℤ) (a : ι → ℕ → ℤ[T;T⁻¹])
    (shift : ι → ℕ) (n : ℕ) :
    (∑ i ∈ s, (a i n * T (c (n + shift i) - c n)) *
      centerSequence c F (n + shift i)) =
    T (-c n) * ∑ i ∈ s, a i n * F (n + shift i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i hi
  simp only [centerSequence]
  calc
    (a i n * T (c (n + shift i) - c n)) *
        (T (-c (n + shift i)) * F (n + shift i)) =
      a i n * (T (c (n + shift i) - c n) * T (-c (n + shift i))) *
        F (n + shift i) := by ring
    _ = T (-c n) * (a i n * F (n + shift i)) := by
      rw [← T_add]
      have he : c (n + shift i) - c n + -c (n + shift i) = -c n := by omega
      rw [he]
      ring

def quadraticCenter (a b c : ℤ) (n : ℕ) : ℤ := a * (n : ℤ)^2 + b * n + c

/-- A quadratic centering changes an Ore coefficient by a monomial in the
Laurent variable and Q: its exponent is affine in the index. -/
theorem quadraticCenter_difference (a b c : ℤ) (n i : ℕ) :
    quadraticCenter a b c (n + i) - quadraticCenter a b c n =
      (2 * a * i) * n + (a * (i : ℤ)^2 + b * i) := by
  simp only [quadraticCenter, Nat.cast_add]
  ring

def platCenterA (P : Engine.Plat) (n : ℕ) : ℤ :=
  (n : ℤ) * ((Recon.Le.platSA P : ℤ) - Recon.Le.platSB P) -
    Engine.Plat.platWrithe P * ((n : ℤ)^2 + 2 * n)

def platRadiusA (P : Engine.Plat) (n : ℕ) : ℤ :=
  (P.word.length : ℤ) * (n : ℤ)^2 +
    (n : ℤ) * ((Recon.Le.platSA P : ℤ) + Recon.Le.platSB P - 2)

theorem plat_center_quadratic (P : Engine.Plat) (n : ℕ) :
    platCenterA P n = quadraticCenter (-Engine.Plat.platWrithe P)
      ((Recon.Le.platSA P : ℤ) - Recon.Le.platSB P - 2 * Engine.Plat.platWrithe P) 0 n := by
  simp only [platCenterA, quadraticCenter]
  ring

/-- The existing centered plat band gives a symmetric band after the exact
A-monomial gauge. No parity or division by four is needed. -/
theorem centered_plat_supportedIn (P : Engine.Plat) (hP : Engine.Plat.IsPlat P) (n : ℕ) :
    SupportedIn (centerSequence (platCenterA P) (Recon.jonesPolyP P) n)
      (-platRadiusA P n) (platRadiusA P n) := by
  have h := centered_supportedIn (Recon.jonesPolyP P) (platCenterA P)
    (Recon.Le.leLoP P) (Recon.Le.leHiP P)
    (Recon.Le.jonesPolyP_supportedIn_le P hP) n
  convert h using 1 <;>
    simp only [platRadiusA, platCenterA, Recon.Le.leLoP, Recon.Le.leHiP] <;> ring

/-- Direct q-variable residual band for the formal plat Jones sequence.
This bounds exact sample certification, not the number of samples needed. -/
theorem residual_plat_q_supportedIn {ι : Type*} (s : Finset ι)
    (P : Engine.Plat) (hP : Engine.Plat.IsPlatKnot P)
    (hpar : Engine.Plat.PlatParity P)
    (a : ι → ℤ[T;T⁻¹]) (shift : ι → ℕ) (qpower : ι → ℤ)
    (alo ahi : ι → ℤ) (n : ℕ) (lo hi : ℤ)
    (ha : ∀ i ∈ s, SupportedIn (a i) (alo i) (ahi i))
    (hl : ∀ i ∈ s, lo ≤ alo i + qpower i * n + Recon.Le.qLoP P (n + shift i))
    (hh : ∀ i ∈ s, ahi i + qpower i * n + Recon.Le.qHiP P (n + shift i) ≤ hi) :
    SupportedIn (∑ i ∈ s, a i * T (qpower i * n) * Recon.jonesQP P (n + shift i)) lo hi :=
  residual_supportedIn s (Recon.jonesQP P) a shift qpower
    (Recon.Le.qLoP P) (Recon.Le.qHiP P) alo ahi n lo hi
    (Recon.Le.jonesQP_supportedIn_le P hP hpar) ha hl hh

end JonesRec.Holonomic

#print axioms JonesRec.Holonomic.residual_supportedIn
#print axioms JonesRec.Holonomic.centered_residual
#print axioms JonesRec.Holonomic.centered_plat_supportedIn
