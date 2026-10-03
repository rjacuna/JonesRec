import JonesRec.Skein.BoundaryChannel
import JonesRec.Engine.SixJOrth

/-! Exact sparse form of the genuinely geometric last-pair loop matrix.
The recurrence is the existing proved q-Racah source recurrence; no loop
polynomial or half-twist identity is assumed. -/
namespace JonesRec.Skein
set_option maxHeartbeats 800000
open Matrix JonesRec.QSeries
variable {K : Type*} [Field K] [DecidableEq K]

 theorem dim_self (n : ℕ) : Engine.dim n n = n + 1 := by
  rw [Engine.dim_eq n n (by omega)]
  unfold Engine.dimc Engine.amin Engine.pOf
  have h : (n + n) / 2 = n := by omega
  simp only [h, Nat.sub_self, max_self, min_self, Nat.sub_zero]

 theorem channels_self (n : ℕ) (i : Fin (Engine.dim n n)) :
    (Engine.channels n n).get i = 2 * i.val := by
  rw [Engine.channels_get n n (by omega)]
  have h : Engine.amin n n = 0 := by
    unfold Engine.amin Engine.pOf
    have hp : (n + n) / 2 = n := by omega
    simp [hp]
  rw [h, Nat.zero_add]

noncomputable def loopSigma (A : K) (n : ℕ) :
    Matrix (Fin (Engine.dim n n)) (Fin (Engine.dim n n)) K :=
  SigmaPower.sigma (Engine.sixjRec A n n) (Engine.normD A n n)
    (Engine.normG A n n) (fun i => -Engine.casimir A ((Engine.channels n n).get i))

/-- Actual 6j loop matrix equals a diagonal similarity of the proved sparse
Racah recurrence. The channel and scalar normalizations are explicit. -/
theorem loopSigma_eq_racah (A : K) (hA : A ≠ 0) {L : ℕ}
    (hg : Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L) :
    loopSigma A n = -(
      diagonal (fun i : Fin (Engine.dim n n) => Table.fA A n n i.val) *
      Table.Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ n) 0 *
      diagonal (fun i : Fin (Engine.dim n n) => (Table.fA A n n i.val)⁻¹)) := by
  let U := Engine.sixjDirect A n n
  let F := diagonal (fun i : Fin (Engine.dim n n) => Table.fA A n n i.val)
  let Fi := diagonal (fun i : Fin (Engine.dim n n) => (Table.fA A n n i.val)⁻¹)
  let G := diagonal (fun i : Fin (Engine.dim n n) => Table.gB A n n n i.val)
  let M := Table.Mmat (A ^ 2) n n 0 (d := Engine.dim n n)
  let X := diagonal (Table.xvec (A ^ 2) 0 (d := Engine.dim n n))
  let R := Table.Tmat (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ n) 0 (d := Engine.dim n n)
  let W := diagonal (Engine.normG A n n) * U.transpose * diagonal (Engine.normD A n n)
  have hf (i : Fin (Engine.dim n n)) : Table.fA A n n i.val ≠ 0 := by
    have hi : i.val < n + 1 := by have h := i.isLt; have hd := dim_self n; omega
    exact Table.fA_ne hg (by omega) (by omega)
  have hFi : Fi * F = 1 := by
    rw [show Fi = diagonal (fun i : Fin (Engine.dim n n) => (Table.fA A n n i.val)⁻¹) from rfl,
      show F = diagonal (fun i : Fin (Engine.dim n n) => Table.fA A n n i.val) from rfl,
      diagonal_mul_diagonal]
    simp only [inv_mul_cancel₀ (hf _), diagonal_one]
  have hU : U = F * M * G := by
    ext i k
    have hi : i.val < n + 1 := by have h := i.isLt; have hd := dim_self n; omega
    have hk : k.val < n + 1 := by have h := k.isLt; have hd := dim_self n; omega
    simp only [U, Engine.sixjDirect, Matrix.of_apply, channels_self,
      F, G, M, mul_diagonal, diagonal_mul, Table.Mmat, Matrix.of_apply, Nat.zero_add]
    rw [Table.entry_eq A (by omega : n + n = 2 * n)
      (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega)]
    ring
  have hrec : R * M = M * X :=
    Table.T_M_eq_M_X n n 0 hA hg (Or.inl (by omega)) (by omega) (by omega)
      (by omega) (by rw [dim_self]; omega)
  have hGX : G * X = X * G := by
    simp only [G, X, diagonal_mul_diagonal]
    congr 1; funext i; ring
  have hsource : (F * R * Fi) * U = U * X := by
    rw [hU]
    calc
      (F * R * Fi) * (F * M * G) = F * R * (Fi * F) * M * G := by
        simp only [Matrix.mul_assoc]
      _ = F * (R * M) * G := by rw [hFi]; simp only [mul_one, Matrix.mul_assoc]
      _ = F * (M * X) * G := by rw [hrec]
      _ = (F * M * G) * X := by
        simp only [Matrix.mul_assoc]
        rw [← hGX]
  have hinv := Table.sixj_inverse_generic A hA hg n n (by omega)
  rw [Table.sixjRec_eq_generic A hA hg n n (by omega)] at hinv
  have hWU : W * U = 1 := by
    have h := mul_eq_one_comm.1 hinv
    simpa only [W, U, Matrix.mul_assoc] using h
  have hUW : U * W = 1 := mul_eq_one_comm.1 hWU
  have heval : U * X * W = F * R * Fi := by
    rw [← hsource, Matrix.mul_assoc, hUW, mul_one]
  have hspec : diagonal (fun i : Fin (Engine.dim n n) =>
      -Engine.casimir A ((Engine.channels n n).get i) * Engine.normG A n n i) =
        -(X * diagonal (Engine.normG A n n)) := by
    change diagonal (fun i : Fin (Engine.dim n n) =>
      -Engine.casimir A ((Engine.channels n n).get i) * Engine.normG A n n i) =
        -(diagonal (Table.xvec (A ^ 2) 0) * diagonal (Engine.normG A n n))
    rw [diagonal_mul_diagonal, diagonal_neg]
    congr 1
    funext i
    rw [channels_self, Table.casimir_eq_racX]
    simp only [Table.xvec, Nat.zero_add]
    ring
  unfold loopSigma SigmaPower.sigma
  rw [Table.sixjRec_eq_generic A hA hg n n (by omega), hspec]
  change U * -(X * diagonal (Engine.normG A n n)) * U.transpose *
    diagonal (Engine.normD A n n) = -(F * R * Fi)
  rw [mul_neg, neg_mul, neg_mul]
  exact congrArg Neg.neg (by simpa only [W, Matrix.mul_assoc] using heval)

/-- Distant channel entries are exactly zero, from the actual source recurrence. -/
theorem loopSigma_far (A : K) (hA : A ≠ 0) {L : ℕ}
    (hg : Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (i k : Fin (Engine.dim n n)) (hfar : i.val + 2 ≤ k.val ∨ k.val + 2 ≤ i.val) :
    loopSigma A n i k = 0 := by
  rw [loopSigma_eq_racah A hA hg n hL]
  simp only [Matrix.neg_apply, mul_diagonal, diagonal_mul, Table.Tmat, Matrix.of_apply]
  rw [if_neg (by omega), if_neg (by intro h; subst h; omega), if_neg (by omega)]
  ring

/-- The diagonal entry has the explicit proved Racah balance coefficient. -/
theorem loopSigma_diag (A : K) (hA : A ≠ 0) {L : ℕ}
    (hg : Generic (A ^ 2) L) (n : ℕ) (hL : 18 * n + 8 ≤ L)
    (i : Fin (Engine.dim n n)) :
    loopSigma A n i i = -Table.beC (A ^ 2) ((A ^ 2) ^ n) ((A ^ 2) ^ n) i.val := by
  rw [loopSigma_eq_racah A hA hg n hL]
  simp only [Matrix.neg_apply, mul_diagonal, diagonal_mul, Table.Tmat, Matrix.of_apply,
    if_neg (show ¬ i.val = i.val + 1 by omega), if_pos rfl, Nat.zero_add, ite_true]
  have hi : i.val < n + 1 := by have h := i.isLt; have hd := dim_self n; omega
  have hf : Table.fA A n n i.val ≠ 0 := Table.fA_ne hg (by omega) (by omega)
  field_simp <;> ring

#print axioms loopSigma_eq_racah
#print axioms loopSigma_far
#print axioms loopSigma_diag
end JonesRec.Skein
