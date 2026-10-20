import JonesRec.SkeinUV.Halving
import Mathlib.Data.Finset.Image

/-! Integer-color semantics of generic.py's bounded channel enumeration.
The generic chamber must separately ensure that `big ≥ small` after evaluation.
This file proves enumeration soundness and completeness under that hypothesis;
it does not assume that arbitrary specialization preserves lexicographic order.
-/
namespace JonesRec.SkeinUV

def IntegerAdmissible (a b c : ℤ) : Prop :=
  0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ |a-b| ≤ c ∧ c ≤ a+b ∧ Even (a+b+c)

def channel (small big i : ℤ) : ℤ := big-small+2*i

theorem channel_admissible (small big i : ℤ)
    (hs : 0 ≤ small) (hb : small ≤ big) (hi : 0 ≤ i) (his : i ≤ small) :
    IntegerAdmissible small big (channel small big i) := by
  unfold IntegerAdmissible channel
  refine ⟨hs, by omega, by omega, ?_, by omega, ?_⟩
  · rw [abs_of_nonpos (by omega : small-big ≤ 0)]
    omega
  · exact ⟨big+i, by ring⟩

theorem admissible_channel (small big c : ℤ) (hb : small ≤ big)
    (h : IntegerAdmissible small big c) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ small ∧ c = channel small big i := by
  rcases h with ⟨hs, hbig, hc, hlo, hhi, k, hk⟩
  rw [abs_of_nonpos (by omega : small-big ≤ 0)] at hlo
  refine ⟨k-big, by omega, by omega, ?_⟩
  unfold channel
  omega

theorem channel_injective (small big : ℤ) : Function.Injective (channel small big) := by
  intro i j h
  unfold channel at h
  omega

/-- The runtime's range(-small,small+1,2), translated by big. -/
def channelSet (small : ℕ) (big : ℤ) : Finset ℤ :=
  (Finset.range (small+1)).image (fun i : ℕ => channel small big (i : ℤ))

theorem mem_channelSet_iff (small : ℕ) (big c : ℤ) (hb : (small : ℤ) ≤ big) :
    c ∈ channelSet small big ↔ IntegerAdmissible small big c := by
  constructor
  · intro h
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp h
    have hi' := Finset.mem_range.mp hi
    exact channel_admissible small big i (by omega) hb (by omega) (by omega)
  · intro h
    obtain ⟨i, hi, his, hc⟩ := admissible_channel small big c hb h
    apply Finset.mem_image.mpr
    refine ⟨i.toNat, Finset.mem_range.mpr (by omega), ?_⟩
    simpa only [Int.toNat_of_nonneg hi] using hc.symm

end JonesRec.SkeinUV
#print axioms JonesRec.SkeinUV.channel_admissible
#print axioms JonesRec.SkeinUV.admissible_channel
#print axioms JonesRec.SkeinUV.mem_channelSet_iff
