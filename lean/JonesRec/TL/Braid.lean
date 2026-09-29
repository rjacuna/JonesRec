import JonesRec.TL.Crossing
import JonesRec.TL.Trees
set_option linter.unusedSimpArgs false

/-! # Strand and block crossings

Built from the elementary Kauffman crossings `X B n i` of `Crossing.lean`:
* `sOver n k b`: strand `k+1` moves right over the `b` strands `k+2 … k+b+1` (`X_{k+1}` first);
* `sLeft n k a`: strand `k+a+1` moves left across the `a` strands `k+1 … k+a` (`X_{k+a}` first);
* `Xab n k a b`: the block of `a` strands after strand `k` crosses over the next `b` strands (the LAST strand of
  the `a`-block crosses first).

All positions are plain `ℕ` arguments of `End n`: no casts. The main facts are the peels and splits, far
commutation, naturality (a block crossing carries the letters, hence the Jones–Wenzl boxes and any block crossing,
of one block to the other: `Xab_e_left`, `Xab_e_right`, `Xab_nat_Xab`), the block Yang–Baxter relation `Xab_YB`,
absorption into boxes (`Xab_mul_fsh`, `ff_mul_R`), inverses (`Xab_inv`: the block crossing at `B⁻¹` is the
inverse), and transport along `wrn`, `shiftL` and `eqH`. -/

namespace JonesRec
namespace TLC
universe u
namespace TLCat

variable {K : Type*} [Field K] (T : TLCat.{u} K)

section Braid
variable (B : K)

/-- Strand `k+1` moves right over the `b` strands `k+2 … k+b+1`: `X_{k+b} ⋯ X_{k+1}` (`X_{k+1}` first). -/
noncomputable def sOver (n k : ℕ) : ℕ → T.End n
  | 0 => 1
  | b + 1 => T.X B n (k + b + 1) * sOver n k b

/-- Strand `k+b+1` moves left across the `b` strands `k+1 … k+b`: `X_{k+1} ⋯ X_{k+b}` (`X_{k+b}` first). -/
noncomputable def sLeft (n k : ℕ) : ℕ → T.End n
  | 0 => 1
  | b + 1 => sLeft n k b * T.X B n (k + b + 1)

/-- The cabled crossing: the `a`-block after strand `k` over the following `b`-block; the LAST strand of the
`a`-block crosses first. -/
noncomputable def Xab (n k : ℕ) : ℕ → ℕ → T.End n
  | 0, _ => 1
  | a + 1, b => Xab n k a b * T.sOver B n (k + a) b

variable {B}

theorem Xab_zero (n k b : ℕ) : T.Xab B n k 0 b = 1 := rfl
theorem Xab_succ (n k a b : ℕ) : T.Xab B n k (a + 1) b = T.Xab B n k a b * T.sOver B n (k + a) b := rfl

/-! ### Peels -/

theorem sOver_succ' (n k b : ℕ) : T.sOver B n k (b + 1) = T.sOver B n (k + 1) b * T.X B n (k + 1) := by
  induction b with
  | zero => simp [sOver]
  | succ b ih =>
    rw [sOver, ih, sOver, mul_assoc, show k + (b + 1) + 1 = k + 1 + b + 1 by omega]

theorem Xab_succ_left (n k a b : ℕ) : T.Xab B n k (a + 1) b = T.sOver B n k b * T.Xab B n (k + 1) a b := by
  induction a with
  | zero => simp [Xab]
  | succ a ih => rw [Xab_succ, ih, Xab_succ, mul_assoc, show k + (a + 1) = k + 1 + a by omega]

theorem sOver_eq_Xab (n k b : ℕ) : T.sOver B n k b = T.Xab B n k 1 b := by
  simp [Xab]

theorem Xab_zero_right (n k a : ℕ) : T.Xab B n k a 0 = 1 := by
  induction a with
  | zero => rfl
  | succ a ih => rw [Xab_succ, ih, one_mul]; rfl

/-! ### Far commutation -/

theorem e_sOver_comm (n q p : ℕ) : ∀ b, (p + 1 ≤ q ∨ q + b + 2 ≤ p) →
    T.e n p * T.sOver B n q b = T.sOver B n q b * T.e n p := by
  intro b
  induction b with
  | zero => intro _; show _ * 1 = 1 * _; rw [mul_one, one_mul]
  | succ b ih =>
    intro h
    show T.e n p * (T.X B n (q + b + 1) * T.sOver B n q b) = T.X B n (q + b + 1) * T.sOver B n q b * T.e n p
    rw [← mul_assoc, T.e_X_comm n p _ (by omega), mul_assoc, ih (by omega), mul_assoc]

theorem X_sOver_comm (n q p : ℕ) : ∀ b, (p + 1 ≤ q ∨ q + b + 2 ≤ p) →
    T.X B n p * T.sOver B n q b = T.sOver B n q b * T.X B n p := by
  intro b
  induction b with
  | zero => intro _; show _ * 1 = 1 * _; rw [mul_one, one_mul]
  | succ b ih =>
    intro h
    show T.X B n p * (T.X B n (q + b + 1) * T.sOver B n q b) = T.X B n (q + b + 1) * T.sOver B n q b * T.X B n p
    rw [← mul_assoc, T.X_comm n p _ (by omega), mul_assoc, ih (by omega), mul_assoc]

theorem sLeft_sOver_comm (n k q b : ℕ) : ∀ a, k + a + 1 ≤ q →
    T.sLeft B n k a * T.sOver B n q b = T.sOver B n q b * T.sLeft B n k a := by
  intro a
  induction a with
  | zero => intro _; show 1 * _ = _ * 1; rw [mul_one, one_mul]
  | succ a ih =>
    intro h
    show T.sLeft B n k a * T.X B n (k + a + 1) * T.sOver B n q b =
      T.sOver B n q b * (T.sLeft B n k a * T.X B n (k + a + 1))
    rw [mul_assoc, T.X_sOver_comm n q _ b (Or.inl (by omega)), ← mul_assoc, ih (by omega), mul_assoc]

/-- Far commutation of a letter with a block crossing (indices of `Xab n k a b` lie in `[k+1, k+a+b-1]`). -/
theorem e_Xab_comm (n k a b p : ℕ) (h : p + 1 ≤ k ∨ k + a + b + 1 ≤ p) :
    T.e n p * T.Xab B n k a b = T.Xab B n k a b * T.e n p := by
  induction a with
  | zero => show _ * 1 = 1 * _; rw [mul_one, one_mul]
  | succ a ih =>
    rw [Xab_succ, ← mul_assoc, ih (by omega), mul_assoc, T.e_sOver_comm n _ p b (by omega), mul_assoc]

theorem X_Xab_comm (n k a b p : ℕ) (h : p + 1 ≤ k ∨ k + a + b + 1 ≤ p) :
    T.X B n p * T.Xab B n k a b = T.Xab B n k a b * T.X B n p := by
  induction a with
  | zero => show _ * 1 = 1 * _; rw [mul_one, one_mul]
  | succ a ih =>
    rw [Xab_succ, ← mul_assoc, ih (by omega), mul_assoc, T.X_sOver_comm n _ p b (by omega), mul_assoc]

theorem Xab_sOver_comm_far (n k a b q : ℕ) (hq : k + a + b ≤ q) : ∀ b',
    T.Xab B n k a b * T.sOver B n q b' = T.sOver B n q b' * T.Xab B n k a b := by
  intro b'
  induction b' with
  | zero => show _ * 1 = 1 * _; rw [mul_one, one_mul]
  | succ b' ih =>
    show T.Xab B n k a b * (T.X B n (q + b' + 1) * T.sOver B n q b') =
      T.X B n (q + b' + 1) * T.sOver B n q b' * T.Xab B n k a b
    rw [← mul_assoc, ← T.X_Xab_comm n k a b _ (Or.inr (by omega)), mul_assoc, ih, mul_assoc]

theorem Xab_comm_far (n k a b k' a' b' : ℕ) (h : k + a + b ≤ k') :
    T.Xab B n k a b * T.Xab B n k' a' b' = T.Xab B n k' a' b' * T.Xab B n k a b := by
  induction a' with
  | zero => show _ * 1 = 1 * _; rw [mul_one, one_mul]
  | succ a' ih =>
    rw [Xab_succ, ← mul_assoc, ih, mul_assoc, T.Xab_sOver_comm_far n k a b _ (by omega), mul_assoc]

/-! ### The right peel and the splits -/

theorem Xab_succ_right (n k a b : ℕ) :
    T.Xab B n k a (b + 1) = T.Xab B n (k + 1) a b * T.sLeft B n k a := by
  induction a with
  | zero => show (1 : T.End n) = 1 * 1; rw [mul_one]
  | succ a ih =>
    rw [Xab_succ, ih, T.sOver_succ', Xab_succ, show k + 1 + a = k + a + 1 by omega]
    show T.Xab B n (k + 1) a b * T.sLeft B n k a * (T.sOver B n (k + a + 1) b * T.X B n (k + a + 1)) =
      T.Xab B n (k + 1) a b * T.sOver B n (k + a + 1) b * (T.sLeft B n k a * T.X B n (k + a + 1))
    rw [mul_assoc, ← mul_assoc (T.sLeft B n k a), T.sLeft_sOver_comm n k _ b a (by omega)]
    simp only [mul_assoc]

theorem sLeft_eq_Xab (n k a : ℕ) : T.sLeft B n k a = T.Xab B n k a 1 := by
  induction a with
  | zero => rfl
  | succ a ih =>
    show T.sLeft B n k a * T.X B n (k + a + 1) = T.Xab B n k a 1 * (T.X B n (k + a + 0 + 1) * 1)
    rw [ih, mul_one]

theorem Xab_split_left (n k a a' b : ℕ) :
    T.Xab B n k (a + a') b = T.Xab B n k a b * T.Xab B n (k + a) a' b := by
  induction a' with
  | zero => show _ = _ * 1; rw [mul_one]; rfl
  | succ a' ih =>
    show T.Xab B n k (a + a' + 1) b = _
    rw [Xab_succ, ih, Xab_succ, mul_assoc, Nat.add_assoc]

theorem Xab_split_right (n k a b b' : ℕ) :
    T.Xab B n k a (b + b') = T.Xab B n (k + b) a b' * T.Xab B n k a b := by
  induction b generalizing k with
  | zero => rw [Xab_zero_right, mul_one, Nat.add_zero, Nat.zero_add]
  | succ b ih =>
    rw [show b + 1 + b' = (b + b') + 1 by omega, Xab_succ_right, ih, Xab_succ_right, mul_assoc,
      show k + 1 + b = k + (b + 1) by omega]

/-! ### Naturality -/

theorem sOver_e (hB : B ≠ 0) (hδ : HδB T B) (n k b j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < b) (hn : k + b < n) :
    T.sOver B n k b * T.e n (k + 1 + j) = T.e n (k + j) * T.sOver B n k b := by
  induction b with
  | zero => omega
  | succ b ih =>
    show T.X B n (k + b + 1) * T.sOver B n k b * T.e n (k + 1 + j) =
      T.e n (k + j) * (T.X B n (k + b + 1) * T.sOver B n k b)
    rcases Nat.lt_or_ge j b with hjb | hjb
    · rw [mul_assoc, ih hjb (by omega), ← mul_assoc, ← T.e_X_comm n _ _ (Or.inl (by omega)), mul_assoc]
    · obtain ⟨b', rfl⟩ : ∃ b', b = b' + 1 := ⟨b - 1, by omega⟩
      obtain rfl : j = b' + 1 := by omega
      have hXXe := T.X_X_e' hB hδ n (k + b' + 1) (by omega) (by omega)
      have hes := T.e_sOver_comm (B := B) n k (k + b' + 1 + 1) b' (Or.inr (by omega))
      show T.X B n (k + (b' + 1) + 1) * (T.X B n (k + b' + 1) * T.sOver B n k b') * T.e n (k + 1 + (b' + 1)) =
        T.e n (k + (b' + 1)) * (T.X B n (k + (b' + 1) + 1) * (T.X B n (k + b' + 1) * T.sOver B n k b'))
      rw [show k + (b' + 1) + 1 = k + b' + 1 + 1 by omega, show k + 1 + (b' + 1) = k + b' + 1 + 1 by omega,
        show k + (b' + 1) = k + b' + 1 by omega]
      rw [mul_assoc, mul_assoc, ← hes]
      simp only [← mul_assoc]
      rw [hXXe]
      simp only [mul_assoc]

theorem Xab2_e (hB : B ≠ 0) (hδ : HδB T B) (n i b : ℕ) (hn : i + 2 + b ≤ n) :
    T.Xab B n i 2 b * T.e n (i + 1) = T.e n (i + 1 + b) * T.Xab B n i 2 b := by
  induction b generalizing i with
  | zero => simp [Xab, sOver]
  | succ b ih =>
    have hXXe := T.X_X_e hB hδ n (i + 1) (by omega) (by omega)
    have hih := ih (i + 1) (by omega)
    rw [show i + 1 + 1 = i + 2 by omega] at hXXe hih
    have hs : T.sLeft B n i 2 = T.X B n (i + 1) * T.X B n (i + 2) := by simp [sLeft]
    rw [T.Xab_succ_right, hs, show i + 1 + (b + 1) = i + 2 + b by omega]
    calc T.Xab B n (i + 1) 2 b * (T.X B n (i + 1) * T.X B n (i + 2)) * T.e n (i + 1)
        = T.Xab B n (i + 1) 2 b * (T.X B n (i + 1) * T.X B n (i + 2) * T.e n (i + 1)) := by
          simp only [mul_assoc]
      _ = T.Xab B n (i + 1) 2 b * T.e n (i + 2) * (T.X B n (i + 1) * T.X B n (i + 2)) := by
          rw [hXXe, mul_assoc]
      _ = T.e n (i + 2 + b) * (T.Xab B n (i + 1) 2 b * (T.X B n (i + 1) * T.X B n (i + 2))) := by
          rw [hih, mul_assoc]

theorem Xab_e_left (hB : B ≠ 0) (hδ : HδB T B) (n k a b j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < a)
    (hn : k + a + b ≤ n) : T.Xab B n k a b * T.e n (k + j) = T.e n (k + b + j) * T.Xab B n k a b := by
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  obtain ⟨a', rfl⟩ : ∃ a', a = j' + 2 + a' := ⟨a - j' - 2, by omega⟩
  rw [T.Xab_split_left n k (j' + 2) a' b, T.Xab_split_left n k j' 2 b]
  have h1 : T.Xab B n (k + (j' + 2)) a' b * T.e n (k + (j' + 1)) =
      T.e n (k + (j' + 1)) * T.Xab B n (k + (j' + 2)) a' b :=
    (T.e_Xab_comm n _ a' b _ (Or.inl (by omega))).symm
  have h2 : T.Xab B n (k + j') 2 b * T.e n (k + (j' + 1)) =
      T.e n (k + b + (j' + 1)) * T.Xab B n (k + j') 2 b := by
    have := T.Xab2_e hB hδ n (k + j') b (by omega)
    rwa [show k + j' + 1 = k + (j' + 1) by omega, show k + (j' + 1) + b = k + b + (j' + 1) by omega] at this
  have h3 : T.Xab B n k j' b * T.e n (k + b + (j' + 1)) =
      T.e n (k + b + (j' + 1)) * T.Xab B n k j' b :=
    (T.e_Xab_comm n k j' b _ (Or.inr (by omega))).symm
  calc T.Xab B n k j' b * T.Xab B n (k + j') 2 b * T.Xab B n (k + (j' + 2)) a' b * T.e n (k + (j' + 1))
      = T.Xab B n k j' b * ((T.Xab B n (k + j') 2 b * T.e n (k + (j' + 1))) *
          T.Xab B n (k + (j' + 2)) a' b) := by
        rw [mul_assoc _ (T.Xab B n (k + (j' + 2)) a' b), h1]; simp only [mul_assoc]
    _ = (T.Xab B n k j' b * T.e n (k + b + (j' + 1))) *
          (T.Xab B n (k + j') 2 b * T.Xab B n (k + (j' + 2)) a' b) := by
        rw [h2]; simp only [mul_assoc]
    _ = T.e n (k + b + (j' + 1)) *
          (T.Xab B n k j' b * T.Xab B n (k + j') 2 b * T.Xab B n (k + (j' + 2)) a' b) := by
        rw [h3]; simp only [mul_assoc]

theorem Xab_e_right (hB : B ≠ 0) (hδ : HδB T B) (n k a b j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < b)
    (hn : k + a + b ≤ n) : T.Xab B n k a b * T.e n (k + a + j) = T.e n (k + j) * T.Xab B n k a b := by
  induction a with
  | zero => show 1 * _ = _ * 1; rw [mul_one, one_mul, Nat.add_zero]
  | succ a ih =>
    have hs := T.sOver_e hB hδ n (k + a) b j hj1 hj2 (by omega)
    rw [show k + a + 1 + j = k + (a + 1) + j by omega] at hs
    rw [Xab_succ, mul_assoc, hs, ← mul_assoc, ih (by omega), mul_assoc]

theorem Xab_fsh_left (hB : B ≠ 0) (hδ : HδB T B) (n k a b : ℕ) (hn : k + a + b ≤ n) :
    T.Xab B n k a b * T.fsh n k a = T.fsh n (k + b) a * T.Xab B n k a b :=
  JW.f_rel (T.tlShift n k) (T.tlShift n (k + b)) rfl
    (fun x y => T.Xab B n k a b * x = y * T.Xab B n k a b) (by simp)
    (fun x x' y y' hx hy => by
      show _ * (x * y) = (x' * y') * _
      rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc])
    (fun c x x' y y' hx hy => by
      show _ * (x - c • y) = (x' - c • y') * _
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy])
    a (fun j h1 h2 => by
      show T.Xab B n k a b * T.e n (k + j) = T.e n (k + b + j) * T.Xab B n k a b
      exact T.Xab_e_left hB hδ n k a b j h1 h2 hn)

theorem Xab_fsh_right (hB : B ≠ 0) (hδ : HδB T B) (n k a b : ℕ) (hn : k + a + b ≤ n) :
    T.Xab B n k a b * T.fsh n (k + a) b = T.fsh n k b * T.Xab B n k a b :=
  JW.f_rel (T.tlShift n (k + a)) (T.tlShift n k) rfl
    (fun x y => T.Xab B n k a b * x = y * T.Xab B n k a b) (by simp)
    (fun x x' y y' hx hy => by
      show _ * (x * y) = (x' * y') * _
      rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc])
    (fun c x x' y y' hx hy => by
      show _ * (x - c • y) = (x' - c • y') * _
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy])
    b (fun j h1 h2 => by
      show T.Xab B n k a b * T.e n (k + a + j) = T.e n (k + j) * T.Xab B n k a b
      exact T.Xab_e_right hB hδ n k a b j h1 h2 hn)

theorem Xab_X_left (hB : B ≠ 0) (hδ : HδB T B) (n k a b j : ℕ) (hj1 : 1 ≤ j) (hj2 : j < a)
    (hn : k + a + b ≤ n) : T.Xab B n k a b * T.X B n (k + j) = T.X B n (k + b + j) * T.Xab B n k a b := by
  unfold X
  rw [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    T.Xab_e_left hB hδ n k a b j hj1 hj2 hn]

/-- A strand crossing inside the `A`-block is carried to the other side of the block crossing. -/
theorem Xab_nat_sOver (hB : B ≠ 0) (hδ : HδB T B) (n k A c t : ℕ) (hn : k + A + c ≤ n) :
    ∀ b, t + b + 1 ≤ A →
      T.Xab B n k A c * T.sOver B n (k + t) b = T.sOver B n (k + t + c) b * T.Xab B n k A c := by
  intro b
  induction b with
  | zero => intro _; show _ * 1 = 1 * _; rw [mul_one, one_mul]
  | succ b ih =>
    intro hb
    have hX := T.Xab_X_left hB hδ n k A c (t + b + 1) (by omega) (by omega) hn
    rw [show k + (t + b + 1) = k + t + b + 1 by omega,
      show k + c + (t + b + 1) = k + t + c + b + 1 by omega] at hX
    show T.Xab B n k A c * (T.X B n (k + t + b + 1) * T.sOver B n (k + t) b) =
      T.X B n (k + t + c + b + 1) * T.sOver B n (k + t + c) b * T.Xab B n k A c
    rw [← mul_assoc, hX, mul_assoc, ih (by omega), mul_assoc]

/-- **Block naturality**: a block crossing inside the `A`-block is carried across `Xab k A c`. -/
theorem Xab_nat_Xab (hB : B ≠ 0) (hδ : HδB T B) (n k A c t a b : ℕ) (ht : t + a + b ≤ A)
    (hn : k + A + c ≤ n) :
    T.Xab B n k A c * T.Xab B n (k + t) a b = T.Xab B n (k + c + t) a b * T.Xab B n k A c := by
  induction a with
  | zero => show _ * 1 = 1 * _; rw [mul_one, one_mul]
  | succ a ih =>
    have hs := T.Xab_nat_sOver hB hδ n k A c (t + a) hn b (by omega)
    rw [show k + (t + a) = k + t + a by omega, show k + t + a + c = k + c + t + a by omega] at hs
    rw [Xab_succ, Xab_succ, ← mul_assoc, ih (by omega), mul_assoc, hs, mul_assoc]

/-- **Block Yang–Baxter.** -/
theorem Xab_YB (hB : B ≠ 0) (hδ : HδB T B) (n k a b c : ℕ) (h : k + a + b + c ≤ n) :
    T.Xab B n (k + c) a b * T.Xab B n k a c * T.Xab B n (k + a) b c
      = T.Xab B n k b c * T.Xab B n (k + b) a c * T.Xab B n k a b := by
  have hN := T.Xab_nat_Xab hB hδ n k (a + b) c 0 a b (by omega) (by omega)
  simp only [Nat.add_zero] at hN
  rw [mul_assoc, ← T.Xab_split_left, ← T.Xab_split_left, Nat.add_comm b a, hN]

/-! ### Boxes: far commutation and absorption -/

/-- A letter away from a box commutes with it. -/
theorem e_fsh_comm (n k c p : ℕ) (h : p + 1 ≤ k ∨ k + c + 1 ≤ p) :
    T.e n p * T.fsh n k c = T.fsh n k c * T.e n p :=
  JW.f_rel (T.tlShift n k) (T.tlShift n k) rfl (fun x y => T.e n p * x = y * T.e n p) (by simp)
    (fun x x' y y' hx hy => by
      show _ * (x * y) = (x' * y') * _
      rw [← mul_assoc, hx, mul_assoc, hy, mul_assoc])
    (fun c x x' y y' hx hy => by
      show _ * (x - c • y) = (x' - c • y') * _
      rw [mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, hx, hy])
    c (fun j h1 h2 => by
      show T.e n p * T.e n (k + j) = T.e n (k + j) * T.e n p
      exact T.e_comm n p (k + j) (by omega))

theorem X_fsh_comm (n k c p : ℕ) (h : p + 1 ≤ k ∨ k + c + 1 ≤ p) :
    T.X B n p * T.fsh n k c = T.fsh n k c * T.X B n p := by
  unfold X
  rw [add_mul, mul_add, smul_mul_assoc, smul_mul_assoc, mul_smul_comm, mul_smul_comm, one_mul, mul_one,
    T.e_fsh_comm n k c p h]

theorem sOver_fsh_comm (n k c q : ℕ) : ∀ b, q + b + 1 ≤ k →
    T.sOver B n q b * T.fsh n k c = T.fsh n k c * T.sOver B n q b := by
  intro b
  induction b with
  | zero => intro _; show 1 * _ = _ * 1; rw [mul_one, one_mul]
  | succ b ih =>
    intro hb
    show T.X B n (q + b + 1) * T.sOver B n q b * T.fsh n k c = T.fsh n k c * (T.X B n (q + b + 1) * T.sOver B n q b)
    rw [mul_assoc, ih (by omega), ← mul_assoc, T.X_fsh_comm n k c _ (Or.inl (by omega)), mul_assoc]

/-- A strand crossing inside a box is absorbed (box on the right). -/
theorem sOver_mul_fsh (n k c q : ℕ) (hkq : k ≤ q) (hc : k + c ≤ n) (hΔ : JW.Good (T.tlShift n k) c) :
    ∀ b, q + b + 1 ≤ k + c → T.sOver B n q b * T.fsh n k c = B ^ b • T.fsh n k c := by
  intro b
  induction b with
  | zero => intro _; show 1 * _ = _; rw [one_mul, pow_zero, one_smul]
  | succ b ih =>
    intro hb
    show T.X B n (q + b + 1) * T.sOver B n q b * T.fsh n k c = _
    rw [mul_assoc, ih (by omega), mul_smul_comm, show q + b + 1 = k + (q - k + b + 1) by omega,
      T.X_mul_fsh n k c (q - k + b + 1) (by omega) (by omega) hc hΔ, smul_smul, pow_succ]

/-- A strand crossing inside a box is absorbed (box on the left). -/
theorem fsh_mul_sOver (n k c q : ℕ) (hkq : k ≤ q) (hc : k + c ≤ n) (hΔ : JW.Good (T.tlShift n k) c) :
    ∀ b, q + b + 1 ≤ k + c → T.fsh n k c * T.sOver B n q b = B ^ b • T.fsh n k c := by
  intro b
  induction b with
  | zero => intro _; show _ * 1 = _; rw [mul_one, pow_zero, one_smul]
  | succ b ih =>
    intro hb
    show T.fsh n k c * (T.X B n (q + b + 1) * T.sOver B n q b) = _
    rw [← mul_assoc, show q + b + 1 = k + (q - k + b + 1) by omega,
      T.fsh_mul_X n k c (q - k + b + 1) (by omega) (by omega) hc hΔ, smul_mul_assoc, ih (by omega), smul_smul,
      pow_succ']

theorem fsh_mul_sLeft (n k c : ℕ) (hc : k + c ≤ n) (hΔ : JW.Good (T.tlShift n k) c) :
    ∀ a, a + 1 ≤ c → T.fsh n k c * T.sLeft B n k a = B ^ a • T.fsh n k c := by
  intro a
  induction a with
  | zero => intro _; show _ * 1 = _; rw [mul_one, pow_zero, one_smul]
  | succ a ih =>
    intro ha
    show T.fsh n k c * (T.sLeft B n k a * T.X B n (k + a + 1)) = _
    rw [← mul_assoc, ih (by omega), smul_mul_assoc, show k + a + 1 = k + (a + 1) by omega,
      T.fsh_mul_X n k c (a + 1) (by omega) (by omega) hc hΔ, smul_smul, pow_succ]

set_option linter.unusedVariables false in
/-- A block crossing inside a JW box is `B^(ab)` (`hB` is kept for the interface; it is not needed). -/
theorem Xab_mul_fsh (hB : B ≠ 0) (n k a b c : ℕ) (hab : a + b ≤ c) (hc : k + c ≤ n)
    (hΔ : JW.Good (T.tlShift n k) c) : T.Xab B n k a b * T.fsh n k c = B ^ (a * b) • T.fsh n k c := by
  induction a with
  | zero => rw [Xab_zero, one_mul, Nat.zero_mul, pow_zero, one_smul]
  | succ a ih =>
    rw [Xab_succ, mul_assoc, T.sOver_mul_fsh n k c (k + a) (by omega) hc hΔ b (by omega), mul_smul_comm,
      ih (by omega), smul_smul, ← pow_add, show b + a * b = (a + 1) * b by ring]

/-- `f_x ⊗ f_y` is carried to `f_y ⊗ f_x`. -/
theorem Xab_ff (hB : B ≠ 0) (hδ : HδB T B) (M x y : ℕ) (hxy : x + y = M) :
    T.Xab B M 0 x y * T.ff M x y = T.ff M y x * T.Xab B M 0 x y := by
  have h1 := T.Xab_fsh_left hB hδ M 0 x y (by omega)
  have h2 := T.Xab_fsh_right hB hδ M 0 x y (by omega)
  rw [Nat.zero_add] at h1 h2
  have hc := T.fsh_comm_fsh M 0 y y x (by omega) (by omega)
  show T.Xab B M 0 x y * (T.f M x * T.fsh M x y) = T.f M y * T.fsh M y x * T.Xab B M 0 x y
  rw [T.f_eq_fsh_zero M x, T.f_eq_fsh_zero M y, ← mul_assoc, h1, mul_assoc, h2, ← mul_assoc, ← hc]

/-- The within-block crossings `R` are absorbed by `f_{y+1} ⊗ f_{x+1}`. -/
theorem ff_mul_R (M x y : ℕ) (hxy : x + y = M) (hΔ : ∀ k ≤ M + 2, JW.Δ T.δ k ≠ 0) :
    T.ff (M + 2) (y + 1) (x + 1) * (T.sOver B (M + 2) 0 y * T.sLeft B (M + 2) (y + 1) x)
      = B ^ (x + y) • T.ff (M + 2) (y + 1) (x + 1) := by
  have hc := T.sOver_fsh_comm (B := B) (M + 2) (y + 1) (x + 1) 0 y (by omega)
  have h1 := T.fsh_mul_sOver (B := B) (M + 2) 0 (y + 1) 0 le_rfl (by omega)
    (fun k hk => hΔ k (by omega)) y (by omega)
  have h2 := T.fsh_mul_sLeft (B := B) (M + 2) (y + 1) (x + 1) (by omega)
    (fun k hk => hΔ k (by omega)) x (by omega)
  show T.f (M + 2) (y + 1) * T.fsh (M + 2) (y + 1) (x + 1) *
      (T.sOver B (M + 2) 0 y * T.sLeft B (M + 2) (y + 1) x)
    = B ^ (x + y) • (T.f (M + 2) (y + 1) * T.fsh (M + 2) (y + 1) (x + 1))
  rw [T.f_eq_fsh_zero]
  calc T.fsh (M + 2) 0 (y + 1) * T.fsh (M + 2) (y + 1) (x + 1) *
        (T.sOver B (M + 2) 0 y * T.sLeft B (M + 2) (y + 1) x)
      = T.fsh (M + 2) 0 (y + 1) * (T.fsh (M + 2) (y + 1) (x + 1) * T.sOver B (M + 2) 0 y) *
          T.sLeft B (M + 2) (y + 1) x := by simp only [mul_assoc]
    _ = (T.fsh (M + 2) 0 (y + 1) * T.sOver B (M + 2) 0 y) *
          (T.fsh (M + 2) (y + 1) (x + 1) * T.sLeft B (M + 2) (y + 1) x) := by
        rw [← hc]; simp only [mul_assoc]
    _ = B ^ (x + y) • (T.fsh (M + 2) 0 (y + 1) * T.fsh (M + 2) (y + 1) (x + 1)) := by
        rw [h1, h2, smul_mul_assoc, mul_smul_comm, smul_smul, ← pow_add, Nat.add_comm y x]

/-! ### Generation -/

theorem sOver_mem_gen (n k b : ℕ) : (T.sOver B n k b : T.Hom n n) ∈ T.Gen n n := by
  induction b with
  | zero => exact T.id_mem_gen n
  | succ b ih => exact T.gen_comp (T.X_mem_gen n _) ih

theorem Xab_mem_gen (n k a b : ℕ) : (T.Xab B n k a b : T.Hom n n) ∈ T.Gen n n := by
  induction a with
  | zero => exact T.id_mem_gen n
  | succ a ih => exact T.gen_comp ih (T.sOver_mem_gen n _ b)

/-! ### Transport along `wrn`, `shiftL` and `eqH` -/

theorem wr_X (n i : ℕ) (h : i < n) : T.wr (T.X B n i) = T.X B (n + 1) i := by
  unfold X
  rw [T.wr_add, T.wr_smul, T.wr_smul, T.wr_one, T.wr_e n i h]

theorem wr_sOver (n k b : ℕ) (h : k + b < n) : T.wr (T.sOver B n k b) = T.sOver B (n + 1) k b := by
  induction b with
  | zero => exact T.wr_one n
  | succ b ih =>
    show T.wr (T.X B n (k + b + 1) * T.sOver B n k b) = T.X B (n + 1) (k + b + 1) * T.sOver B (n + 1) k b
    rw [T.wr_mul, T.wr_X n _ (by omega), ih (by omega)]

theorem wr_Xab (n k a b : ℕ) (h : k + a + b ≤ n) : T.wr (T.Xab B n k a b) = T.Xab B (n + 1) k a b := by
  induction a with
  | zero => exact T.wr_one n
  | succ a ih =>
    rw [Xab_succ, Xab_succ, T.wr_mul, ih (by omega), T.wr_sOver n _ b (by omega)]

theorem wrn_Xab (n k a b j : ℕ) (h : k + a + b ≤ n) : T.wrn j (T.Xab B n k a b) = T.Xab B (n + j) k a b := by
  induction j with
  | zero => rfl
  | succ j ih =>
    show T.wr (T.wrn j (T.Xab B n k a b)) = _
    rw [ih, T.wr_Xab (n + j) k a b (by omega)]
    rfl

theorem shiftL_X (hδ0 : T.δ ≠ 0) (m n i : ℕ) (h1 : 1 ≤ i) (h2 : i < n) :
    ((T.shiftL m hδ0).X B n i : T.Hom (m + n) (m + n)) = T.X B (m + n) (m + i) := by
  have he := T.shiftL_e m hδ0 n i h1 h2
  unfold X
  rw [he]
  rfl

theorem shiftL_sOver (hδ0 : T.δ ≠ 0) (m n k b : ℕ) (h : k + b < n) :
    ((T.shiftL m hδ0).sOver B n k b : T.Hom (m + n) (m + n)) = T.sOver B (m + n) (m + k) b := by
  induction b with
  | zero => rfl
  | succ b ih =>
    show T.comp ((T.shiftL m hδ0).X B n (k + b + 1)) ((T.shiftL m hδ0).sOver B n k b) =
      T.comp (T.X B (m + n) (m + k + b + 1)) (T.sOver B (m + n) (m + k) b)
    rw [T.shiftL_X hδ0 m n _ (by omega) (by omega), ih (by omega), show m + (k + b + 1) = m + k + b + 1 by omega]

theorem shiftL_Xab (hδ0 : T.δ ≠ 0) (m n k a b : ℕ) (h : k + a + b ≤ n) :
    ((T.shiftL m hδ0).Xab B n k a b : T.Hom (m + n) (m + n)) = T.Xab B (m + n) (m + k) a b := by
  induction a with
  | zero => rfl
  | succ a ih =>
    show T.comp ((T.shiftL m hδ0).Xab B n k a b) ((T.shiftL m hδ0).sOver B n (k + a) b) =
      T.comp (T.Xab B (m + n) (m + k) a b) (T.sOver B (m + n) (m + k + a) b)
    rw [ih (by omega), T.shiftL_sOver hδ0 m n (k + a) b (by omega), Nat.add_assoc]

theorem Xab_eqH {N N' : ℕ} (h : N = N') (k a b : ℕ) :
    T.comp (T.Xab B N' k a b) (T.eqH h) = T.comp (T.eqH h) (T.Xab B N k a b) := by
  subst h; rw [T.eqH_self, T.comp_id, T.id_comp]

/-! ### Inverses: the block crossing at `B⁻¹` (the same word, every crossing switched) is the inverse -/

theorem sLeft_inv_sOver (hB : B ≠ 0) (hδ : HδB T B) (n k b : ℕ) (h : k + b < n) :
    T.sLeft B⁻¹ n k b * T.sOver B n k b = 1 := by
  induction b with
  | zero => exact mul_one _
  | succ b ih =>
    have hX := T.X_mul_X_inv (inv_ne_zero hB) (HδB.inv T hδ) n (k + b + 1) (by omega) (by omega)
    rw [inv_inv] at hX
    show T.sLeft B⁻¹ n k b * T.X B⁻¹ n (k + b + 1) * (T.X B n (k + b + 1) * T.sOver B n k b) = 1
    rw [mul_assoc, ← mul_assoc (T.X B⁻¹ n _), hX, one_mul, ih (by omega)]

/-- **The inverse block crossing.** No braid relation is used. -/
theorem Xab_inv (hB : B ≠ 0) (hδ : HδB T B) (n k a b : ℕ) (h : k + a + b ≤ n) :
    T.Xab B⁻¹ n k b a * T.Xab B n k a b = 1 := by
  induction a generalizing k with
  | zero => rw [Xab_zero_right, Xab_zero, one_mul]
  | succ a ih =>
    rw [Xab_succ_right, Xab_succ_left, mul_assoc, ← mul_assoc (T.sLeft B⁻¹ n k b),
      T.sLeft_inv_sOver hB hδ n k b (by omega), one_mul, ih (k + 1) (by omega)]

end Braid
end TLCat
end TLC
end JonesRec

#print axioms JonesRec.TLC.TLCat.Xab_YB
#print axioms JonesRec.TLC.TLCat.Xab_ff
#print axioms JonesRec.TLC.TLCat.Xab_inv
#print axioms JonesRec.TLC.TLCat.Xab_nat_Xab
#print axioms JonesRec.TLC.TLCat.Xab_mul_fsh
#print axioms JonesRec.TLC.TLCat.ff_mul_R
#print axioms JonesRec.TLC.TLCat.Xab_mem_gen
#print axioms JonesRec.TLC.TLCat.wrn_Xab
#print axioms JonesRec.TLC.TLCat.shiftL_Xab
#print axioms JonesRec.TLC.TLCat.Xab_eqH
#print axioms JonesRec.TLC.TLCat.sOver_e
#print axioms JonesRec.TLC.TLCat.Xab_split_right
