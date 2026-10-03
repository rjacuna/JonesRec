import JonesRec.Skein.EvenChannelTwist
import JonesRec.Ore.Germ

/-! The genuine colored crossing has distinct even-channel eigenvalues
at a non-root-of-unity quantum parameter. Squaring removes the parity sign;
the remaining strictly increasing exponent is proved from the actual adjacent
twist formula, rather than assumed as an interpolation guard. -/
namespace JonesRec.Skein
variable {K : Type*} [Field K]

theorem twist_even_square (A : K) (hA : A ≠ 0) (n a : ℕ) (ha : a ≤ n) :
    Engine.twist A n n (2 * a) true ^ 2 =
      (A ^ 2) ^ (2 * a * (a + 1)) * Engine.twist A n n 0 true ^ 2 := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [twist_even_succ A hA n a ha, mul_pow, neg_sq, ih (by omega)]
    have hp : (A ^ (4 * (a : ℤ) + 4)) ^ 2 = (A ^ 2) ^ (4 * a + 4) := by
      rw [show 4 * (a : ℤ) + 4 = ((4 * a + 4 : ℕ) : ℤ) by omega,
        zpow_natCast, ← pow_mul, ← pow_mul]
      congr 1
      omega
    rw [hp, ← mul_assoc, ← pow_add]
    congr 2
    ring

theorem twist_even_injective (A : K) (hA : A ≠ 0) [Ore.QGeneric (A ^ 2)]
    (n : ℕ) : Function.Injective
      (fun a : Fin (n + 1) => Engine.twist A n n (2 * a.val) true) := by
  intro a b hab
  have hs := congrArg (fun x : K => x ^ 2) hab
  rw [twist_even_square A hA n a.val (by omega),
    twist_even_square A hA n b.val (by omega)] at hs
  have h0 : Engine.twist A n n 0 true ^ 2 ≠ 0 :=
    pow_ne_zero _ (by simpa using twist_even_ne A hA n 0 (by omega))
  have he := Ore.qpow_injective (A ^ 2) (mul_right_cancel₀ h0 hs)
  apply Fin.ext
  rcases lt_trichotomy a.val b.val with hlt | heq | hgt
  · nlinarith [Nat.mul_self_lt_mul_self hlt]
  · exact heq
  · nlinarith [Nat.mul_self_lt_mul_self hgt]

#print axioms twist_even_injective
end JonesRec.Skein
