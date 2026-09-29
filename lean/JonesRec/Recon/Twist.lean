import JonesRec.TL.KLJones
import JonesRec.TL.MatchDagger

/-!
# The sign twist of a Temperley–Lieb category

A Temperley–Lieb category `T` (`TLCat`) with loop value `δ` has a companion with loop value `-δ` on the same homs:
keep composition, identities and `wr`, and put

  `cup' n i = (-1)^i • cup n i`,  `cap' n i = -(-1)^i • cap n i`,  `δ' = -δ`,  `tr' n = (-1)^n • tr n`.

This file builds that category (`TLCat.twist`) together with a dagger for it (`TLCat.twistDagger`), and computes the
Kauffman–Lins invariant of the twist at `I·A` (`I² = -1`) in terms of the invariant of `T` at `A`.  It is the
algebraic input of the q-variable fact in `QVariable.lean`: there the twist of the matchings model is fed to
`jones_eq_klJones_of_qint`, which holds for every Temperley–Lieb category with a dagger.

**Headlines** (namespace `JonesRec.TLC`).
* `TLCat.twist T hT`, for `hT : TLCat.OddZero T` (every hom between objects of different parity is `0`).  Every
  defining relation of `TLCat` is homogeneous in the signs: the loop picks up `-1`, which matches `δ' = -δ`; the
  zigzags pick up `+1`; the relations among caps and cups carry the same sign on both sides; `tr_wr` and `tr_wr_e`
  balance.  Only `tr_comp` needs `OddZero`: for `x : n → m`, `y : m → n` the signs `(-1)^n` and `(-1)^m` agree
  unless `n` and `m` have different parity, and then `x = 0`.
* `TLCat.twistDagger T hT D`: `dag' x = (-1)^(n/2 + m/2) • dag x` on `Hom n m`.  Its `dag_wr` again uses `OddZero`.
* `TLCat.twist_klJones`: for `I * I = -1`,
  `(T.twist hT).klJones (I * A) n w = I ^ (-(2 n · writhe w)) * T.klJones A n w`.
* `Match.matchCat_oddZero`: the matchings model `matchCat δ` satisfies `OddZero`, since a noncrossing diagram
  `n → m` has `n ≡ m (mod 2)` (`Match.ncdiag_parity`, by induction on the normal form `IsNC.lf`).

**The mathematics of `twist_klJones`.**  The twisted `e_i = cup'∘cap'` is `-e_i` (`twist_e`).  The loop values
satisfy `Δ(-δ, k) = (-1)^k Δ(δ, k)` (`Δ_neg`), and the Wenzl recursion is invariant under `(δ, e) ↦ (-δ, -e)`
(`JW_f_neg`), so the Jones–Wenzl projectors, their shifts and `Pout` are unchanged (`twist_f`, `twist_fsh`,
`twist_Pout`).  An elementary crossing `X(B) = B•1 + B⁻¹•e` becomes `X'(cB) = c • X(B)` when `c² = -1` (`twist_X`);
a negative letter uses `(IA)⁻¹ = (-I)A⁻¹`.  Hence a cabled letter picks up `I^{±n²}` (`twist_cross`) and the cabled
word `I^{n²·writhe w}` (`twist_cable`).  The framing factor `((-1)^n (IA)^{n²+2n})^{-writhe}` contributes
`I^{-(n²+2n)·writhe}`, and the trace over the loop value, `(-1)^{3n} / (-1)^n`, contributes `1`.  The exponents add to
`-2n·writhe`.

**Sources.**  `TLCat`, `TLCat.Dagger`, `JW.f`, `JW.Δ`, `klJones`, `Pout`, `cable`, `cross`, `Xab`, `sOver` are from
`JonesRec.TL`; `IsNC.lf` from `TL/Match/NC.lean`; Mathlib supplies the sign arithmetic
(`neg_one_pow_eq_pow_mod_two`, `zpow_add₀`, `zpow_mul`).  `Engine.writhe_cons`, the writhe of `l :: w`, is stated
here.
-/

namespace JonesRec

/-- The writhe of `l :: w`: the sign of `l` plus the writhe of `w`. -/
theorem Engine.writhe_cons (l : ℤ) (w : List ℤ) :
    Engine.writhe (l :: w) = (if 0 < l then (1 : ℤ) else -1) + Engine.writhe w := by
  simp [Engine.writhe]

namespace TLC
universe u
namespace TLCat

variable {K : Type*} [Field K]

/-- Homs between objects of different parity vanish. -/
def OddZero (T : TLCat.{u} K) : Prop := ∀ {n m : ℕ} (x : T.Hom n m), n % 2 ≠ m % 2 → x = 0

theorem neg_one_pow_mul_self (i : ℕ) : (-1 : K) ^ i * (-1) ^ i = 1 := by
  rw [← mul_pow]; simp

/-- **The sign twist.** -/
noncomputable def twist (T : TLCat.{u} K) (hT : OddZero T) : TLCat.{u} K where
  Hom := T.Hom
  acg := T.acg
  mod := T.mod
  comp := T.comp
  id := T.id
  wr := T.wr
  cup := fun n i => ((-1 : K) ^ i) • T.cup n i
  cap := fun n i => (-(-1 : K) ^ i) • T.cap n i
  δ := -T.δ
  tr := fun n => ((-1 : K) ^ n) • T.tr n
  comp_assoc := T.comp_assoc
  id_comp := T.id_comp
  comp_id := T.comp_id
  comp_add_left := T.comp_add_left
  comp_add_right := T.comp_add_right
  comp_smul_left := T.comp_smul_left
  comp_smul_right := T.comp_smul_right
  wr_comp := T.wr_comp
  wr_id := T.wr_id
  wr_add := T.wr_add
  wr_smul := T.wr_smul
  wr_cup := by intro n i h; simp only [T.wr_smul, T.wr_cup n i h]
  wr_cap := by intro n i h; simp only [T.wr_smul, T.wr_cap n i h]
  loop := by
    intro n i h
    simp only [T.comp_smul_left, T.comp_smul_right, smul_smul, T.loop n i h]
    congr 1
    linear_combination (-T.δ) * neg_one_pow_mul_self (K := K) i
  zig := by
    intro n i h
    simp only [T.comp_smul_left, T.comp_smul_right, smul_smul, T.zig n i h]
    rw [show -(-1 : K) ^ i * (-1) ^ (i + 1) = 1 by rw [pow_succ]; linear_combination neg_one_pow_mul_self (K := K) i,
      one_smul]
  zag := by
    intro n i h
    simp only [T.comp_smul_left, T.comp_smul_right, smul_smul, T.zag n i h]
    rw [show -(-1 : K) ^ (i + 1) * (-1) ^ i = 1 by rw [pow_succ]; linear_combination neg_one_pow_mul_self (K := K) i,
      one_smul]
  cap_cap := by
    intro n i k h
    simp only [T.comp_smul_left, T.comp_smul_right, smul_smul, T.cap_cap n i k h]
    congr 1; rw [pow_add, pow_add, pow_add]; ring
  cup_cup := by
    intro n i k h
    simp only [T.comp_smul_left, T.comp_smul_right, smul_smul, T.cup_cup n i k h]
    congr 1; rw [pow_add, pow_add, pow_add]; ring
  cap_cup := by
    intro n i k h
    simp only [T.comp_smul_left, T.comp_smul_right, smul_smul, T.cap_cup n i k h]
    congr 1; rw [pow_add, pow_add, pow_add]; ring
  cup_cap := by
    intro n i k h
    simp only [T.comp_smul_left, T.comp_smul_right, smul_smul, T.cup_cap n i k h]
    congr 1; rw [pow_add, pow_add, pow_add]; ring
  tr_comp := by
    intro n m x y
    simp only [LinearMap.smul_apply, T.tr_comp x y]
    by_cases hp : n % 2 = m % 2
    · rw [neg_one_pow_eq_pow_mod_two (R := K) n, neg_one_pow_eq_pow_mod_two (R := K) m, hp]
    · rw [hT x (Ne.symm hp)]
      have h1 : T.comp y (0 : T.Hom m n) = 0 := by simpa using T.comp_smul_right (0 : K) y (0 : T.Hom m n)
      rw [h1, map_zero, smul_zero, smul_zero]
  tr_zero := by simp [T.tr_zero]
  tr_wr := by
    intro n x
    simp only [LinearMap.smul_apply, T.tr_wr n x, smul_eq_mul, pow_succ]; ring
  tr_wr_e := by
    intro n x
    simp only [LinearMap.smul_apply, T.comp_smul_left, T.comp_smul_right, smul_smul, map_smul, T.tr_wr_e n x,
      smul_eq_mul]
    linear_combination (-((-1 : K) ^ n * T.tr (n + 1) x)) * neg_one_pow_mul_self (K := K) n

variable (T : TLCat.{u} K) (hT : OddZero T)

@[simp] theorem twist_δ : (T.twist hT).δ = -T.δ := rfl

/-- The twisted `e` is `-e`. -/
theorem twist_e (n i : ℕ) : (T.twist hT).e n i = -T.e n i := by
  match n with
  | 0 => show (0 : T.End 0) = -0; simp
  | 1 => show (0 : T.End 1) = -0; simp
  | n + 2 =>
    simp only [e]
    split_ifs with h
    · show T.comp (((-1 : K) ^ (i - 1)) • T.cup n (i - 1)) ((-(-1 : K) ^ (i - 1)) • T.cap n (i - 1)) = _
      rw [T.comp_smul_left, T.comp_smul_right, smul_smul,
        show (-1 : K) ^ (i - 1) * -(-1) ^ (i - 1) = -1 by linear_combination -(neg_one_pow_mul_self (K := K) (i - 1)),
        neg_one_smul]
    · exact (neg_zero).symm

/-- Loop values at `-δ`. -/
theorem Δ_neg (δ : K) : ∀ k, JW.Δ (-δ) k = (-1) ^ k * JW.Δ δ k
  | 0 => by simp
  | 1 => by simp
  | k + 2 => by
    rw [JW.Δ_add_two, JW.Δ_add_two, Δ_neg δ (k + 1), Δ_neg δ k, pow_succ, pow_succ]; ring

/-- Jones–Wenzl at `(-δ, -e)` is Jones–Wenzl at `(δ, e)`. -/
theorem JW_f_neg {R : Type*} [Ring R] [Algebra K R] (S S' : JW.TL K R) (hδ : S'.δ = -S.δ)
    (he : ∀ j, S'.e j = -S.e j) : ∀ m, JW.f S' m = JW.f S m
  | 0 => rfl
  | 1 => rfl
  | m + 2 => by
    rw [JW.f_add_two, JW.f_add_two, JW_f_neg S S' hδ he (m + 1), he, hδ, Δ_neg, Δ_neg]
    congr 1
    have key : ∀ a b : K, (-1 : K) ^ m * a / ((-1) ^ (m + 1) * b) = -(a / b) := by
      intro a b
      rw [pow_succ, mul_assoc, mul_div_mul_left _ _ (pow_ne_zero m (by norm_num : (-1 : K) ≠ 0)), neg_one_mul,
        div_neg]
    rw [key, mul_neg, neg_mul, smul_neg, neg_smul, neg_neg]

theorem twist_f (n m : ℕ) : ((T.twist hT).f n m : T.End n) = T.f n m :=
  JW_f_neg (T.tl n) ((T.twist hT).tl n) rfl (fun j => T.twist_e hT n j) m

theorem twist_fsh (n k m : ℕ) : ((T.twist hT).fsh n k m : T.End n) = T.fsh n k m :=
  JW_f_neg (T.tlShift n k) ((T.twist hT).tlShift n k) rfl (fun j => T.twist_e hT n (k + j)) m


/-- **The twisted dagger**: `dag' x = (-1)^(n/2 + m/2) dag x` on `Hom n m`. -/
noncomputable def twistDagger (D : Dagger T) : Dagger (T.twist hT) where
  dag := fun {n m} => ((-1 : K) ^ (n / 2 + m / 2)) • D.dag
  dag_comp := by
    intro n m k x y
    show ((-1 : K) ^ (n / 2 + k / 2)) • D.dag (T.comp x y) =
      T.comp (((-1 : K) ^ (n / 2 + m / 2)) • D.dag y) (((-1 : K) ^ (m / 2 + k / 2)) • D.dag x)
    rw [D.dag_comp, T.comp_smul_left, T.comp_smul_right, smul_smul]
    congr 1
    rw [pow_add, pow_add, pow_add]
    linear_combination (-((-1 : K) ^ (n / 2) * (-1) ^ (k / 2))) * neg_one_pow_mul_self (K := K) (m / 2)
  dag_id := by
    intro n
    show ((-1 : K) ^ (n / 2 + n / 2)) • D.dag (T.id n) = T.id n
    rw [D.dag_id, pow_add, neg_one_pow_mul_self, one_smul]
  dag_wr := by
    intro n m x
    show ((-1 : K) ^ ((n + 1) / 2 + (m + 1) / 2)) • D.dag (T.wr x) = T.wr (((-1 : K) ^ (n / 2 + m / 2)) • D.dag x)
    rw [D.dag_wr, T.wr_smul]
    by_cases hp : n % 2 = m % 2
    · congr 1
      rcases Nat.mod_two_eq_zero_or_one n with h | h
      · rw [show (n + 1) / 2 = n / 2 by omega, show (m + 1) / 2 = m / 2 by omega]
      · rw [show (n + 1) / 2 + (m + 1) / 2 = n / 2 + m / 2 + 2 by omega, pow_add, neg_one_sq, mul_one]
    · rw [hT x hp, map_zero, T.wr_zero, smul_zero, smul_zero]
  dag_cup := by
    intro n i h
    show ((-1 : K) ^ (n / 2 + (n + 2) / 2)) • D.dag (((-1 : K) ^ i) • T.cup n i) = (-(-1 : K) ^ i) • T.cap n i
    rw [map_smul, D.dag_cup n i h, smul_smul]
    congr 1
    rw [show (n + 2) / 2 = n / 2 + 1 by omega, pow_add, pow_add, pow_one]
    linear_combination (-(-1 : K) ^ i) * neg_one_pow_mul_self (K := K) (n / 2)
  dag_dag := by
    intro n m x
    show ((-1 : K) ^ (m / 2 + n / 2)) • D.dag (((-1 : K) ^ (n / 2 + m / 2)) • D.dag x) = x
    rw [map_smul, D.dag_dag, smul_smul, Nat.add_comm (m / 2) (n / 2), neg_one_pow_mul_self, one_smul]
  tr_dag := by
    intro n x
    show ((-1 : K) ^ n) • T.tr n (((-1 : K) ^ (n / 2 + n / 2)) • D.dag x) = ((-1 : K) ^ n) • T.tr n x
    rw [map_smul, D.tr_dag, pow_add, neg_one_pow_mul_self, one_smul]

/-! ### The crossings, the cable, the projectors -/

theorem twist_X {c : K} (hc : c * c = -1) (B : K) (n i : ℕ) :
    ((T.twist hT).X (c * B) n i : T.End n) = c • T.X B n i := by
  have hc0 : c ≠ 0 := by rintro rfl; norm_num at hc
  have hci : c⁻¹ = -c := inv_eq_of_mul_eq_one_right (by linear_combination -hc)
  rw [X, twist_e]
  show (c * B) • (1 : T.End n) + (c * B)⁻¹ • -T.e n i = c • (B • (1 : T.End n) + B⁻¹ • T.e n i)
  rw [mul_inv, hci, smul_neg, smul_add, smul_smul, smul_smul, ← neg_smul]
  congr 2; ring

theorem twist_sOver {c : K} (hc : c * c = -1) (B : K) (n k : ℕ) : ∀ b,
    ((T.twist hT).sOver (c * B) n k b : T.End n) = c ^ b • T.sOver B n k b
  | 0 => by simp only [pow_zero, one_smul]; rfl
  | b + 1 => by
    show (T.twist hT).X (c * B) n (k + b + 1) * (T.twist hT).sOver (c * B) n k b = _
    rw [twist_sOver hc B n k b]
    show T.comp ((T.twist hT).X (c * B) n (k + b + 1)) (c ^ b • T.sOver B n k b) = _
    rw [twist_X T hT hc, T.comp_smul_left, T.comp_smul_right, smul_smul, pow_succ, mul_comm (c ^ b) c]
    rfl

theorem twist_Xab {c : K} (hc : c * c = -1) (B : K) (n k b : ℕ) : ∀ a,
    ((T.twist hT).Xab (c * B) n k a b : T.End n) = c ^ (a * b) • T.Xab B n k a b
  | 0 => by simp only [zero_mul, pow_zero, one_smul]; rfl
  | a + 1 => by
    show (T.twist hT).Xab (c * B) n k a b * (T.twist hT).sOver (c * B) n (k + a) b = _
    rw [twist_Xab hc B n k b a]
    show T.comp (c ^ (a * b) • T.Xab B n k a b) ((T.twist hT).sOver (c * B) n (k + a) b) = _
    rw [twist_sOver T hT hc, T.comp_smul_left, T.comp_smul_right, smul_smul, ← pow_add, Nat.succ_mul]
    rfl

/-- The sign of a letter as a power of `I`. -/
theorem twist_cross {I : K} (hI : I * I = -1) (A : K) (n : ℕ) (l : ℤ) :
    ((T.twist hT).cross (I * A) n l : T.End (n + n + n)) =
      (I ^ (if 0 < l then (1 : ℤ) else -1)) ^ (n * n) • T.cross A n l := by
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  have hIi : I⁻¹ = -I := inv_eq_of_mul_eq_one_right (by linear_combination -hI)
  unfold cross
  by_cases hl : 0 < l
  · simp only [hl, if_true, zpow_one]
    exact twist_Xab T hT hI A _ _ _ _
  · simp only [hl, if_false, zpow_neg, zpow_one]
    rw [show (I * A)⁻¹ = (-I) * A⁻¹ by rw [mul_inv, hIi], hIi]
    exact twist_Xab T hT (c := -I) (by linear_combination hI) A⁻¹ _ _ _ _

/-- The cabled word picks up `I^{n²·writhe w}`. -/
theorem twist_cable {I : K} (hI : I * I = -1) (A : K) (n : ℕ) : ∀ w,
    ((T.twist hT).cable (I * A) n w : T.End (n + n + n)) =
      (I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w)) • T.cable A n w
  | [] => by simp only [Engine.writhe, List.map_nil, List.sum_nil, mul_zero, zpow_zero, one_smul]; rfl
  | l :: w => by
    have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
    show (T.twist hT).cable (I * A) n w * (T.twist hT).cross (I * A) n l = _
    rw [twist_cable hI A n w]
    show T.comp ((I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w)) • T.cable A n w) ((T.twist hT).cross (I * A) n l) = _
    rw [twist_cross T hT hI, T.comp_smul_left, T.comp_smul_right, smul_smul, Engine.writhe_cons, ← zpow_natCast,
      ← zpow_mul, ← zpow_add₀ hI0]
    congr 2
    push_cast; ring

theorem twist_wrn {a b : ℕ} (x : T.Hom a b) : ∀ j, (T.twist hT).wrn j x = T.wrn j x
  | 0 => rfl
  | j + 1 => by show T.wr _ = T.wr _; rw [twist_wrn x j]

theorem twist_Pout (x n : ℕ) : ((T.twist hT).Pout x n : T.End (x + n + n)) = T.Pout x n := by
  unfold Pout ff
  rw [twist_f, twist_fsh, twist_fsh]
  show T.comp ((T.twist hT).wrn n (T.f (x + n) x * T.fsh (x + n) x n)) (T.fsh (x + n + n) (x + n) n) = _
  rw [twist_wrn]; rfl

/-- **The Kauffman–Lins invariant of the twist at `I·A`.** -/
theorem twist_klJones {I : K} (hI : I * I = -1) (A : K) (n : ℕ) (w : List ℤ) :
    (T.twist hT).klJones (I * A) n w = I ^ (-(2 * (n : ℤ) * Engine.writhe w)) * T.klJones A n w := by
  have hI0 : I ≠ 0 := by rintro rfl; norm_num at hI
  have hI2 : I ^ (2 : ℤ) = -1 := by rw [zpow_two, hI]
  unfold klJones
  rw [twist_δ, Δ_neg, twist_Pout]
  show ((-1) ^ n * (I * A) ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) *
      (((-1 : K) ^ (n + n + n)) • T.tr (n + n + n)) (T.comp (T.Pout n n) ((T.twist hT).cable (I * A) n w)) /
      ((-1) ^ n * JW.Δ T.δ n) = _
  rw [twist_cable T hT hI, T.comp_smul_right, LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, mul_pow]
  have hs : ((-1 : K) ^ n) * (-1) ^ n = 1 := neg_one_pow_mul_self n
  have hs0 : ((-1 : K) ^ n) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hF : ((-1 : K) ^ n * (I ^ (n ^ 2 + 2 * n) * A ^ (n ^ 2 + 2 * n))) ^ (-Engine.writhe w) =
      I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -Engine.writhe w) * ((-1) ^ n * A ^ (n ^ 2 + 2 * n)) ^ (-Engine.writhe w) := by
    rw [mul_left_comm, mul_zpow, ← zpow_natCast I, ← zpow_mul]
  have hexp : I ^ ((((n ^ 2 + 2 * n : ℕ) : ℤ)) * -Engine.writhe w) * I ^ (((n * n : ℕ) : ℤ) * Engine.writhe w) =
      I ^ (-(2 * (n : ℤ) * Engine.writhe w)) := by
    rw [← zpow_add₀ hI0]; congr 1; push_cast; ring
  have key : ∀ X Y D : K, X * ((-1) ^ (n + n + n) * Y) / ((-1) ^ n * D) = X * Y / D := by
    intro X Y D
    rw [pow_add, pow_add, show X * ((-1) ^ n * (-1) ^ n * (-1) ^ n * Y) = (X * Y) * (-1) ^ n * ((-1) ^ n * (-1) ^ n) by
      ring, hs, mul_one, mul_comm ((-1 : K) ^ n) D, mul_div_mul_right _ _ hs0]
  rw [hF, key, T.mul_def, ← hexp]
  ring

end TLCat

/-! ### The matchings model has no odd homs -/
namespace Match

theorem ncdiag_parity {n m : ℕ} (d : NCDiag n m) : n % 2 = m % 2 := by
  obtain ⟨p, hp⟩ := d
  have h := IsNC.lf (n + m) n m rfl p hp
  clear hp
  induction h with
  | id n => rfl
  | cup i hi _ ih => omega
  | capB i hi _ ih => omega

theorem matchCat_oddZero {K : Type*} [Field K] (δ : K) : TLCat.OddZero (matchCat δ) := by
  intro n m x h
  apply Finsupp.ext
  intro d
  exact absurd (ncdiag_parity d) h

end Match
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.twist
#print axioms JonesRec.TLC.TLCat.twistDagger
#print axioms JonesRec.TLC.TLCat.twist_klJones
#print axioms JonesRec.TLC.Match.matchCat_oddZero
