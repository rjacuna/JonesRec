import JonesRec.Skein.PeripheralQOreGuards
import JonesRec.Ore.Check.Ann.A811StoredOperator

/-! Exact binding of the unchanged 457100 literal stored coefficients to the
ordered Laurent peripheral target. No coefficient is reconstructed here,
no raw content is divided, and no exterior-zero premise enters. -/
namespace JonesRec.Skein.K811RawPeripheralOreRewrite
open JonesRec.Ore PeripheralOreRewrite PeripheralQOre
noncomputable section
variable {K : Type*} [Field K]

/-- The exact stored coefficient at q=v^-2 and Q=v^2 M^-2. -/
def rawCoefficient (v : K) (i : Fin 14) : QRat K v :=
  Check.Ann.A811StoredOperator.coefficient ((V v)^(-2 : ℤ))
    ((V v)^2*(M v)^(-2 : ℤ)) i

def rawRows (v : K) : List (ℕ × QRat K v) :=
  List.ofFn (fun i : Fin 14 => (i.val,rawCoefficient v i))

theorem rawRows_order (v : K) : ∀ row ∈ rawRows v, row.1 ≤ 13 := by
  intro row hr
  obtain ⟨i,hi⟩ := List.mem_ofFn.mp hr
  rw [← hi]
  exact Nat.le_of_lt_succ i.isLt

/-- The unreduced conjugate of the stored raw operator, retaining all terms. -/
def rawUnreduced (v : K) : LaurentOre (QRat K v) :=
  ((rawRows v).map (fun row => monomial (row.1 : ℤ)
    (row.2*(Z v 0/Z v row.1)))).sum

/-- Concrete polynomial target in the actual ordered raising element. -/
def rawRaisingTarget (v : K) : LaurentOre (QRat K v) :=
  ((rawRows v).map (fun row => C (row.2*prefactor (t v) (Z v) 13 row.1) *
    H (t v) (Z v) ^ row.1)).sum

/-- Exact raw13 identity in a genuine Laurent Ore ring. This is a rewrite,
not an annihilation statement and not membership in an assumed ideal. -/
theorem stored_raw13_left_rewrite (v : K) (hv : v ≠ 0) :
    C (clearing (t v) (Z v) 13) * rawUnreduced v = rawRaisingTarget v :=
  qore_left_cleared_rows v hv 13 (rawRows v) (rawRows_order v)

theorem formal_stored_raw13_left_rewrite :
    C (clearing (t (RatFunc.X^2 : RatFunc ℚ)) (Z (RatFunc.X^2 : RatFunc ℚ)) 13) *
      rawUnreduced (RatFunc.X^2 : RatFunc ℚ) =
        rawRaisingTarget (RatFunc.X^2 : RatFunc ℚ) :=
  stored_raw13_left_rewrite _ (pow_ne_zero 2 RatFunc.X_ne_zero)

#print axioms formal_stored_raw13_left_rewrite
#print axioms rawRows_order
#print axioms stored_raw13_left_rewrite
end
end JonesRec.Skein.K811RawPeripheralOreRewrite
