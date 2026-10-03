import JonesRec.TL.KLArith
import JonesRec.TL.HalfTwist
import Mathlib.Tactic

/-! Ribbon framing under fusion. This is scalar arithmetic, not a proof
that a satellite diagram is the actual peripheral longitude. -/
namespace JonesRec.Skein
open JonesRec.TLC
variable {K : Type*} [Field K]

def ribbonScalar (A : K) (n : ℕ) : K := (-1)^n * A^(n*(n+2))

theorem ribbonScalar_fusion (A : K) (hA : A ≠ 0) (a b c : ℕ)
    (hadm : TLCat.Adm a b c) :
    ribbonScalar A a * ribbonScalar A b * Engine.twist A a b c true ^ 2 =
      ribbonScalar A c := by
  obtain ⟨hp, _, _, hc⟩ := hadm
  let k := (a+b-c)/2
  have hsum : c + 2*k = a+b := by dsimp [k]; omega
  have hs : (-1 : K)^a * (-1 : K)^b = (-1 : K)^c := by
    rw [← pow_add, ← hsum, pow_add, pow_mul]
    norm_num
  let t : ℤ := (a : ℤ)*b - 2*(k : ℤ)*(a+b) + 2*(k : ℤ)^2 - 2*k
  have hi : (c : ℤ) + 2*k = (a : ℤ)+b := by exact_mod_cast hsum
  have he : ((c*(c+2) : ℕ) : ℤ) - ((a*(a+2) : ℕ) : ℤ) -
      ((b*(b+2) : ℕ) : ℤ) = 2*t := by
    have hci : (c : ℤ) = (a : ℤ) + b - 2*k := by omega
    dsimp [t]; push_cast; rw [hci]; ring
  have hexp : ((a*(a+2) : ℕ) : ℤ) + ((b*(b+2) : ℕ) : ℤ) + t*2 =
      ((c*(c+2) : ℕ) : ℤ) := by omega
  have hsign : ((-1 : K)^k)^2 = 1 := by rw [← pow_mul, Nat.mul_comm k 2, pow_mul]; norm_num
  unfold ribbonScalar Engine.twist
  simp only [if_true, he, Int.mul_ediv_cancel_left _ (by norm_num : (2 : ℤ) ≠ 0)]
  change (-1 : K)^a * A^(a*(a+2)) * ((-1)^b * A^(b*(b+2))) *
    ((-1)^k * A^t)^2 = (-1)^c * A^(c*(c+2))
  rw [mul_pow, hsign, one_mul, ← zpow_natCast (A^t) 2, ← zpow_mul]
  simp only [← zpow_natCast A]
  calc
    _ = ((-1 : K)^a * (-1)^b) *
        (A^((a*(a+2) : ℕ) : ℤ) * A^((b*(b+2) : ℕ) : ℤ) * A^(t*2)) := by ring
    _ = _ := by rw [hs, ← zpow_add₀ hA, ← zpow_add₀ hA, hexp]

theorem twist_swap (A : K) (a b c : ℕ) :
    Engine.twist A a b c true = Engine.twist A b a c true := by
  have he : ((c*(c+2) : ℕ) : ℤ) - ((a*(a+2) : ℕ) : ℤ) -
      ((b*(b+2) : ℕ) : ℤ) =
      ((c*(c+2) : ℕ) : ℤ) - ((b*(b+2) : ℕ) : ℤ) -
      ((a*(a+2) : ℕ) : ℤ) := by omega
  unfold Engine.twist
  rw [he, Nat.add_comm a b]

/-- The genuine two block-crossings, with individual ribbon curls,
act on an actual fusion vertex by the fused ribbon scalar. -/
theorem actual_full_bundle_framing (T : TLCat K) (A : K) (hA : A ≠ 0)
    (hδ : TLCat.HδB T A) (a b c : ℕ) (ha : TLCat.Adm a b c)
    (hΔ : ∀ k ≤ a+b, JW.Δ T.δ k ≠ 0) :
    T.comp ((ribbonScalar A a * ribbonScalar A b) •
      T.comp (T.Xab A (a+b) 0 b a) (T.Xab A (a+b) 0 a b))
      (T.VgM (a+b) a b c) = ribbonScalar A c • T.VgM (a+b) a b c := by
  rw [T.comp_smul_left, T.comp_assoc,
    T.twist_VgM' hA hδ (a+b) a b c rfl hΔ,
    T.comp_smul_right,
    T.twist_VgM' hA hδ (a+b) b a c (by omega) hΔ,
    smul_smul, smul_smul, ← twist_swap A a b c]
  have hs := ribbonScalar_fusion A hA a b c ha
  rw [pow_two] at hs
  congr 1
  simpa only [mul_assoc] using hs

#print axioms actual_full_bundle_framing
#print axioms ribbonScalar_fusion
end JonesRec.Skein
