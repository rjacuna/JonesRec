import JonesRec.Ore.Germ

/-! Literal sparse operator coefficients, with exact monomial clearing.
The two shift budgets encode original exponents, not estimates of a sequence.
No annihilation assertion is part of this interface. -/
namespace JonesRec.Recon.LaurentOperatorPayload
variable {K : Type*} [Field K]

abbrev Groups := List (ℕ × List (ℕ × ℤ))

def rowValue (W : K) : List (ℕ × ℤ) → K
  | [] => 0
  | (w,c)::rows => (c : K) * W^w + rowValue W rows

def originalRow (q : K) (maxE : ℕ) : List (ℕ × ℤ) → K
  | [] => 0
  | (w,c)::rows => (c : K) * q^((maxE : ℤ)-w) + originalRow q maxE rows

def value (W H : K) : Groups → K
  | [] => 0
  | (h,rows)::groups => H^h * rowValue W rows + value W H groups

/-- Decodes the original Laurent exponents from the retained sparse data. -/
def originalValue (q Q : K) (maxE maxJ : ℕ) : Groups → K
  | [] => 0
  | (h,rows)::groups => Q^((maxJ : ℤ)-h) * originalRow q maxE rows +
      originalValue q Q maxE maxJ groups

theorem shifted_power (v : K) (hv : v ≠ 0) (m w : ℕ) :
    (v^(-2 : ℤ))^((m : ℤ)-w) = v^(-2*(m : ℤ)) * (v^2)^w := by
  rw [← zpow_mul]
  have he : (-2 : ℤ)*((m : ℤ)-w) = -2*(m : ℤ)+(2*w : ℕ) := by
    push_cast
    ring
  rw [he,zpow_add₀ hv,zpow_natCast,pow_mul]

theorem row_normalization (v : K) (hv : v ≠ 0) (maxE : ℕ)
    (rows : List (ℕ × ℤ)) :
    originalRow (v^(-2 : ℤ)) maxE rows =
      v^(-2*(maxE : ℤ)) * rowValue (v^2) rows := by
  induction rows with
  | nil => simp [originalRow,rowValue]
  | cons term rows ih =>
    rcases term with ⟨w,c⟩
    simp only [originalRow,rowValue,shifted_power v hv,ih]
    ring

theorem source_normalization (v N : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (maxE maxJ : ℕ) (groups : Groups) :
    originalValue (v^(-2 : ℤ)) (N^(-2 : ℤ)) maxE maxJ groups =
      (v^(-2*(maxE : ℤ))*N^(-2*(maxJ : ℤ))) * value (v^2) (N^2) groups := by
  induction groups with
  | nil => simp [originalValue,value]
  | cons term groups ih =>
    rcases term with ⟨h,rows⟩
    simp only [originalValue,value,shifted_power N hN,row_normalization v hv,ih]
    ring

/-- This is the declared indexing convention QF(n)=q^nF(n). -/
theorem index_parameter (v : K) (n : ℕ) :
    (v^(-2 : ℤ))^n = (v^n)^(-2 : ℤ) := by
  rw [← zpow_natCast (v^(-2 : ℤ)) n,← zpow_mul,← zpow_natCast v n,← zpow_mul]
  congr 1
  ring

theorem sequence_normalization (v : K) (hv : v ≠ 0) (n maxE maxJ : ℕ)
    (groups : Groups) :
    originalValue (v^(-2 : ℤ)) ((v^(-2 : ℤ))^n) maxE maxJ groups =
      (v^(-2*(maxE : ℤ))*(v^n)^(-2*(maxJ : ℤ))) * value (v^2) ((v^n)^2) groups := by
  rw [index_parameter]
  exact source_normalization v (v^n) hv (pow_ne_zero n hv) maxE maxJ groups

#print axioms source_normalization
#print axioms sequence_normalization

end JonesRec.Recon.LaurentOperatorPayload
