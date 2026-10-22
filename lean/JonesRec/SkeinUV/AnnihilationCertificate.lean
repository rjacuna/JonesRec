import Mathlib.LinearAlgebra.Matrix.DotProduct
import Lean.Elab.Tactic.Omega

/-! A finite witness checker for the production empty-orbit residual loop in
`certify_knot.sage:check`. Coefficients and matrix entries live in the exact
field K; σ is the actual coefficient substitution. No commutative matrix-power
substitution is used. The checker is independent of knot, rank and order.

Its conclusion is annihilation in the supplied action. The construction of
that action from U/V, coefficient normalization, specialization regularity and
the topological pairing with colored Jones are separate obligations.
-/
namespace JonesRec.SkeinUV.AnnihilationCertificate
open Matrix
variable {K : Type*} [Field K] {n r : ℕ}

/-- The coefficient shift followed by the matrix is a Mathlib semilinear map. -/
def advanceMap (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K) :
    (Fin n → K) →ₛₗ[σ] (Fin n → K) where
  toFun v := D *ᵥ (fun i => σ (v i))
  map_add' v w := by
    simp only [Pi.add_apply, map_add]
    change D *ᵥ ((fun i => σ (v i)) + (fun i => σ (w i))) = _
    exact Matrix.mulVec_add D _ _
  map_smul' c v := by
    have h : (fun i => σ ((c • v) i)) = σ c • (fun i => σ (v i)) := by
      funext i
      simp [Pi.smul_apply, smul_eq_mul, map_mul]
    rw [h, Matrix.mulVec_smul]

@[simp] theorem advanceMap_apply (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) : advanceMap σ D v = D *ᵥ (fun i => σ (v i)) := rfl

/-- E acts by a matrix after shifting every coefficient. -/
def advance (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : Fin n → K :=
  advanceMap σ D v

theorem advance_smul (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (c : K) (v : Fin n → K) : advance σ D (c • v) = σ c • advance σ D v :=
  (advanceMap σ D).map_smulₛₗ c v

/-- Multiplication by Q followed by E obeys E Q = q Q E once the
coefficient shift has been transported to σ(Q)=qQ. -/
theorem advance_Q (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (q Q : K) (hQ : σ Q = q*Q) (v : Fin n → K) :
    advance σ D (Q • v) = q • (Q • advance σ D v) := by
  rw [advance_smul, hQ, mul_smul]

def orbit (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K) (v : Fin n → K) : ℕ → Fin n → K
  | 0 => v
  | i+1 => advance σ D (orbit σ D v i)

/-- Exact witness vectors, one for each exponent from 0 through r. -/
structure Witness (K : Type*) (n r : ℕ) where
  states : Fin (r+1) → Fin n → K

def residual (a : Fin (r+1) → K) (w : Witness K n r) : Fin n → K :=
  ∑ i, a i • w.states i

/-- All entries are checked, including the initial vector, each semilinear
transition, the leading coefficient and the final exact zero residual. -/
def Valid (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (a : Fin (r+1) → K) (w : Witness K n r) : Prop :=
  w.states ⟨0, by omega⟩ = v ∧
  (∀ i : Fin r, w.states ⟨i.val+1, by omega⟩ =
    advance σ D (w.states ⟨i.val, by omega⟩)) ∧
  a ⟨r, by omega⟩ ≠ 0 ∧ residual a w = 0

instance [DecidableEq K] (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (a : Fin (r+1) → K) (w : Witness K n r) :
    Decidable (Valid σ D v a w) := by unfold Valid; infer_instance

def check [DecidableEq K] (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (a : Fin (r+1) → K) (w : Witness K n r) : Bool :=
  decide (Valid σ D v a w)

theorem states_eq_orbit (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (a : Fin (r+1) → K) (w : Witness K n r)
    (h : Valid σ D v a w) (k : ℕ) (hk : k ≤ r) :
    w.states ⟨k, by omega⟩ = orbit σ D v k := by
  induction k with
  | zero => exact h.1
  | succ k ih =>
    have hs := h.2.1 ⟨k, by omega⟩
    change w.states ⟨k+1, by omega⟩ = advance σ D (w.states ⟨k, by omega⟩) at hs
    rw [hs, ih (by omega)]
    rfl

/-- Kernel-checking an accepted finite certificate establishes the exact stored
operator residual in the supplied semilinear action. No annihilation hypothesis
appears in the input. -/
theorem check_sound [DecidableEq K]
    (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (a : Fin (r+1) → K) (w : Witness K n r)
    (h : check σ D v a w = true) :
    a ⟨r, by omega⟩ ≠ 0 ∧ (∑ i : Fin (r+1), a i • orbit σ D v i.val) = 0 := by
  have hv : Valid σ D v a w := of_decide_eq_true h
  refine ⟨hv.2.2.1, ?_⟩
  have hs : (∑ i : Fin (r+1), a i • orbit σ D v i.val) = residual a w := by
    unfold residual
    apply Finset.sum_congr rfl
    intro i _
    rw [states_eq_orbit σ D v a w hv i.val (by omega)]
  exact hs.trans hv.2.2.2

/-- Any linear pairing sends an accepted vector residual to a zero scalar
residual. Identifying this pairing with shifted colored Jones values is the
separate geometric/intertwining theorem, not a checker assumption. -/
theorem check_sound_pairing [DecidableEq K]
    (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (a : Fin (r+1) → K) (w : Witness K n r)
    (h : check σ D v a w = true) (pairing : (Fin n → K) →ₗ[K] K) :
    (∑ i : Fin (r+1), a i * pairing (orbit σ D v i.val)) = 0 := by
  have hz := congrArg pairing (check_sound σ D v a w h).2
  simpa only [map_sum, map_smul, smul_eq_mul, map_zero] using hz

/-- Every finite-order exact zero residual with nonzero leading coefficient has
an accepted witness: the checker adds no mathematical restriction on the knot,
rank or order. This is existence, not a promise of practical resource bounds. -/
theorem check_complete [DecidableEq K]
    (σ : K →+* K) (D : Matrix (Fin n) (Fin n) K)
    (v : Fin n → K) (a : Fin (r+1) → K)
    (hlead : a ⟨r, by omega⟩ ≠ 0)
    (hz : (∑ i : Fin (r+1), a i • orbit σ D v i.val) = 0) :
    ∃ w : Witness K n r, check σ D v a w = true := by
  let w : Witness K n r := ⟨fun i => orbit σ D v i.val⟩
  refine ⟨w, ?_⟩
  apply decide_eq_true
  exact ⟨rfl, fun _ => rfl, hlead, hz⟩

end JonesRec.SkeinUV.AnnihilationCertificate
#print axioms JonesRec.SkeinUV.AnnihilationCertificate.check_sound
#print axioms JonesRec.SkeinUV.AnnihilationCertificate.check_complete

#print axioms JonesRec.SkeinUV.AnnihilationCertificate.advance_Q
#print axioms JonesRec.SkeinUV.AnnihilationCertificate.check_sound_pairing

#print axioms JonesRec.SkeinUV.AnnihilationCertificate.advanceMap
