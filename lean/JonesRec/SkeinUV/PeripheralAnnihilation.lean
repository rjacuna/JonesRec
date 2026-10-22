import JonesRec.SkeinUV.AnnihilationCertificate
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Exact empty-skein certificates from the two peripheral matrices.

Conventions match `certify_knot.sage:forward/check`: the outward boundary has
sigma(M)=t^(-2)M and q=t^(-4). U and V have first been extended by
x=-(M+M^(-1)), with any chosen reflection already applied. E is the forward
shift. No geometric identification is inferred from the arithmetic check.

An imported knot instance supplies U,V, the stored operator and finite orbit
witness. The action matrix is derived from U,V here, not supplied separately.
-/
namespace JonesRec.SkeinUV.PeripheralAnnihilation
open Matrix AnnihilationCertificate
noncomputable section
variable {K : Type*} [Field K] {n r : ℕ}

/-- The empty skein is the first basis vector, not an arbitrary orbit seed. -/
def empty (n : ℕ) (positive : 0<n) : Fin n → K :=
  Pi.single ⟨0,positive⟩ 1

/-- The oriented longitude from slopes (1,0) and (1,1), in the outward
boundary and negative meridian-trace convention. -/
def longitude (t m : Kˣ) (U V : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (-(m:K)+(m:K)⁻¹)⁻¹ • ((t:K) • V + (m:K)⁻¹ • U)

/-- The scalar normalization used for E by the stored-operator checker. -/
def normalization (t m : Kˣ) : K :=
  -((t:K)^(-2:ℤ)*(m:K)-(t:K)^2*(m:K)⁻¹) / ((m:K)-(m:K)⁻¹)

/-- Simplified forward-shift matrix. Coefficients must still be shifted by
sigma at every iteration; ordinary powers of this matrix are insufficient. -/
def forwardMatrix (t m : Kˣ) (U V : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  ((t:K)^(-2:ℤ)*(m:K)-(t:K)^2*(m:K)⁻¹)⁻¹ •
    ((t:K) • V + (m:K)⁻¹ • U)

/-- Exact cancellation of the two scalar denominators in the implementation.
The generic-field nonvanishing conditions are stated explicitly. -/
theorem forward_eq_normalized (t m : Kˣ) (U V : Matrix (Fin n) (Fin n) K)
    (hd : (m:K)-(m:K)⁻¹≠0)
    (_he : (t:K)^(-2:ℤ)*(m:K)-(t:K)^2*(m:K)⁻¹≠0) :
    forwardMatrix t m U V=(normalization t m)⁻¹ • longitude t m U V := by
  ext i j
  simp only [forwardMatrix,normalization,longitude,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  have hn : -(m:K)+(m:K)⁻¹=-((m:K)-(m:K)⁻¹) := by ring
  rw [hn]
  have hs (a d : K) (h : d≠0) : (-a/d)⁻¹ * (-d)⁻¹=a⁻¹ := by
    rw [inv_div,div_eq_mul_inv,inv_neg,inv_neg]
    calc
      (d * -a⁻¹) * -d⁻¹ = (d*d⁻¹)*a⁻¹ := by ring
      _ = a⁻¹ := by rw [mul_inv_cancel₀ h,one_mul]
  rw [←mul_assoc,hs _ _ hd]

/-- Reflection, when selected, is applied to the longitude before the common
forward normalization, exactly as in the stored-operator production route.
U,V here are already reflected coefficient matrices. -/
def preparedForward (t m : Kˣ) (mirror : Bool)
    (U V : Matrix (Fin n) (Fin n) K) : Matrix (Fin n) (Fin n) K :=
  (normalization t m)⁻¹ •
    longitude (if mirror then t⁻¹ else t) (if mirror then m⁻¹ else m) U V

theorem prepared_mirror_formula (t m : Kˣ) (U V : Matrix (Fin n) (Fin n) K)
    (hd : (m:K)-(m:K)⁻¹≠0) (hg : (t:K)^4-(m:K)^2≠0) :
    preparedForward t m true U V =
      ((t:K)^4-(m:K)^2)⁻¹ •
        (((t:K)*(m:K)) • V + ((t:K)^2*(m:K)^2) • U) := by
  have he : (t:K)^(-2:ℤ)*(m:K)-(t:K)^2*(m:K)⁻¹ =
      -((t:K)^4-(m:K)^2)/((t:K)^2*(m:K)) := by
    field_simp
    <;> ring
  ext i j
  simp only [preparedForward,normalization,longitude,ite_true,
    Units.val_inv_eq_inv_val,inv_inv,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul]
  rw [he]
  have hx : -(m:K)⁻¹+(m:K)=(m:K)-(m:K)⁻¹ := by ring
  rw [hx]
  have hquad : -1+(m:K)^2≠0 := by
    intro hz
    apply hd
    have h : (m:K)-(m:K)⁻¹=(-1+(m:K)^2)/(m:K) := by
      field_simp
      <;> ring
    rw [h,hz]
    simp
  field_simp [hd,hg]
  <;> ring_nf
  <;> field_simp [hquad]
  <;> ring

/-- Literal stored row (E exponent, Q exponent, q exponent, integer scalar).
The conversion below is exactly the one used by `certify_knot.sage:check`.
It records the stored convention rather than silently changing coefficient
ordering or the color index. -/
structure Term where
  shift : ℕ
  indexPower : ℤ
  qPower : ℤ
  coefficient : ℤ
  deriving DecidableEq

def Term.value (t m : Kˣ) (term : Term) : K :=
  (term.coefficient:K) * (t:K)^(-4*(term.qPower-term.indexPower)) *
    (m:K)^(2*term.indexPower)

def coefficients (t m : Kˣ) (terms : List Term) (order : ℕ) : Fin (order+1) → K :=
  fun k => ((terms.filter fun term => term.shift=k.val).map (Term.value t m)).sum

/-- The exact action of a stored operator on the empty skein, with E applied
semilinearly at every power. Duplicate stored terms add in `coefficients`. -/
def action (σ : K →+* K) (t m : Kˣ) (U V : Matrix (Fin n) (Fin n) K)
    (positive : 0<n) (terms : List Term) (order : ℕ) : Fin n → K :=
  ∑ k : Fin (order+1), coefficients t m terms order k •
    orbit σ (forwardMatrix t m U V) (empty n positive) k.val

/-- Kernel-checkable acceptance binds the initial state, every shift, the
stored operator's declared order and the final zero residual to U and V. -/
def check [DecidableEq K] (σ : K →+* K) (t m : Kˣ)
    (U V : Matrix (Fin n) (Fin n) K) (positive : 0<n)
    (terms : List Term) (order : ℕ) (witness : Witness K n order) : Bool :=
  decide (∀ term∈terms, term.shift≤order) &&
    AnnihilationCertificate.check σ (forwardMatrix t m U V) (empty n positive)
      (coefficients t m terms order) witness

theorem check_sound [DecidableEq K] (σ : K →+* K) (t m : Kˣ)
    (U V : Matrix (Fin n) (Fin n) K) (positive : 0<n)
    (terms : List Term) (order : ℕ) (witness : Witness K n order)
    (accepted : check σ t m U V positive terms order witness=true) :
    (∀ term∈terms, term.shift≤order) ∧
      coefficients t m terms order ⟨order,by omega⟩≠0 ∧
      action σ t m U V positive terms order=0 := by
  have h := Bool.and_eq_true_iff.mp accepted
  have bound : ∀ term∈terms, term.shift≤order := of_decide_eq_true h.1
  exact ⟨bound,AnnihilationCertificate.check_sound σ (forwardMatrix t m U V)
    (empty n positive) (coefficients t m terms order) witness h.2⟩

/-- The algebraic relation E Q=q Q E for the outward boundary convention,
where Q=t^4 M^2 is the index variable in the stored coefficient conversion. -/
theorem forward_Q (σ : K →+* K) (t m : Kˣ) (U V : Matrix (Fin n) (Fin n) K)
    (ht : σ (t:K)=(t:K)) (hm : σ (m:K)=(t:K)^(-2:ℤ)*(m:K)) (v : Fin n → K) :
    advance σ (forwardMatrix t m U V) (((t:K)^4*(m:K)^2) • v) =
      ((t:K)^(-4:ℤ)) • (((t:K)^4*(m:K)^2) • advance σ (forwardMatrix t m U V) v) := by
  apply advance_Q
  simp only [map_mul,map_pow,ht,hm,mul_pow]
  field_simp

/-- Any linear realization of the checked coordinates carries the zero
residual to the empty-skein relation. Geometric identification belongs at
that realization boundary, not in the arithmetic certificate. -/
theorem check_realized [DecidableEq K] {S : Type*} [AddCommGroup S] [Module K S]
    (σ : K →+* K) (t m : Kˣ) (U V : Matrix (Fin n) (Fin n) K) (positive : 0<n)
    (terms : List Term) (order : ℕ) (witness : Witness K n order)
    (accepted : check σ t m U V positive terms order witness=true)
    (realize : (Fin n → K) →ₗ[K] S) :
    (∑ k : Fin (order+1), coefficients t m terms order k •
      realize (orbit σ (forwardMatrix t m U V) (empty n positive) k.val))=0 := by
  have h := congrArg realize (check_sound σ t m U V positive terms order witness accepted).2.2
  simpa only [action,map_sum,map_smul,map_zero] using h

end
end JonesRec.SkeinUV.PeripheralAnnihilation
#print axioms JonesRec.SkeinUV.PeripheralAnnihilation.forward_eq_normalized
#print axioms JonesRec.SkeinUV.PeripheralAnnihilation.check_sound
#print axioms JonesRec.SkeinUV.PeripheralAnnihilation.forward_Q
#print axioms JonesRec.SkeinUV.PeripheralAnnihilation.check_realized
