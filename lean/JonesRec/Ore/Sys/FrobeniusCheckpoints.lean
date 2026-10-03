import JonesRec.Ore.Native.Rabin

/-! Bounded Frobenius certificates. Each arithmetic identity uses exponent p,
not p^e; the symbolic powers are connected by the quotient-ring theorem. -/
namespace JonesRec.Ore.Native
open Polynomial JonesRec.Ore.Sys

 theorem phiM_frobenius_step {p : ℕ} [Fact p.Prime] {f a b : List (ZMod p)}
    {e j fuel : ℕ} (hM : MonicL f e) (hfuel : p < 2 ^ fuel)
    (hprev : phiM f a = phiM f [0,1] ^ (p ^ j))
    (hstep : PEq (powModL f e fuel a p [1]) b) :
    phiM f b = phiM f [0,1] ^ (p ^ (j+1)) := by
  have heq : phiM f (powModL f e fuel a p [1]) = phiM f b := by
    unfold phiM
    rw [polyL_eq_of_PEq hstep]
  rw [phiM_powModL hM _ _ _ _ hfuel, phiM, polyL_one, map_one, one_mul] at heq
  rw [← heq, hprev, ← pow_mul, ← pow_succ]

 theorem dvd_of_phiM_power {p : ℕ} [Fact p.Prime] {f a : List (ZMod p)} {j : ℕ}
    (h : phiM f a = phiM f [0,1] ^ (p ^ j)) :
    polyL f ∣ X ^ (p ^ j) - polyL a := by
  rw [phiM, phiM, polyL_X, ← map_pow, eq_comm,
      Ideal.Quotient.eq, Ideal.mem_span_singleton] at h
  exact h

 theorem isCoprime_of_checkpoint_bezout {p : ℕ} [Fact p.Prime]
    {f a u v : List (ZMod p)} {j : ℕ}
    (hpow : phiM f a = phiM f [0,1] ^ (p ^ j))
    (hbez : PEq (paddL (pmulL u f) (pmulL v (paddL a [0,-1]))) [1]) :
    IsCoprime (polyL f) (X ^ (p ^ j) - X) := by
  have hb := polyL_eq_of_PEq hbez
  rw [polyL_paddL, polyL_pmulL, polyL_pmulL, polyL_one, polyL_X_sub] at hb
  have hc : IsCoprime (polyL f) (polyL a - X) := ⟨_, _, hb⟩
  obtain ⟨z,hz⟩ := dvd_of_phiM_power hpow
  have heq : X ^ (p ^ j) - X = (polyL a - X) + polyL f * z := by
    rw [← hz]; ring
  rw [heq]
  exact hc.add_mul_left_right z
end JonesRec.Ore.Native
#print axioms JonesRec.Ore.Native.phiM_frobenius_step
#print axioms JonesRec.Ore.Native.isCoprime_of_checkpoint_bezout
