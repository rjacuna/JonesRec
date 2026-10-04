import JonesRec.Ore.Sys.LeadingResidueDivision

/-! A saturated bound records divisibility only. In particular a zero residue
at the cap never asserts divisibility by one additional power. -/
namespace JonesRec.Ore.DCurv.LeadingResidue
variable {R : Type*} [CommRing R]

def Capped (p : R) (cap v : ℕ) (f l : R) : Prop :=
  if v < cap then Holds p v f l else p ^ cap ∣ f

theorem capped_of_holds {p f l : R} {cap v : ℕ}
    (h : Holds p v f l) (hv : v ≤ cap) : Capped p cap v f l := by
  unfold Capped
  split
  · exact h
  · have he : v = cap := by omega
    simpa [← he] using lower_bound h

theorem capped_lower_bound {p f l : R} {cap v : ℕ}
    (h : Capped p cap v f l) (hv : v ≤ cap) : p ^ v ∣ f := by
  unfold Capped at h
  split at h
  · exact lower_bound h
  · have he : v = cap := by omega
    simpa [he] using h

theorem capped_weaken {p f l : R} {cap b v : ℕ}
    (h : Capped p cap v f l) (hv : v ≤ cap) (hb : b ≤ v) :
    Capped p cap b f (if b = v then l else 0) := by
  unfold Capped
  split
  next hbc =>
    by_cases he : b = v
    · subst b
      simpa only [Capped, if_pos hbc, if_true] using h
    · rw [if_neg he]
      apply of_high_dvd
      exact (pow_dvd_pow p (show b + 1 ≤ v by omega)).trans (capped_lower_bound h hv)
  next hbc =>
    have he : b = cap := by omega
    simpa [← he] using (pow_dvd_pow p hb).trans (capped_lower_bound h hv)

theorem capped_mul_lowered {p f g l m : R} {cap b v w : ℕ}
    (hf : Capped p cap v f l) (hg : Capped p cap w g m)
    (hv : v ≤ cap) (hw : w ≤ cap) (hb : b ≤ cap) (hc : b ≤ v + w) :
    Capped p cap b (f * g) (if b = v + w then l * m else 0) := by
  have hd : p ^ (v + w) ∣ f * g := by
    rw [pow_add]
    exact mul_dvd_mul (capped_lower_bound hf hv) (capped_lower_bound hg hw)
  unfold Capped
  split
  next hbc =>
    by_cases he : b = v + w
    · rw [if_pos he, he]
      have hvc : v < cap := by omega
      have hwc : w < cap := by omega
      exact mul (by simpa only [Capped, if_pos hvc] using hf)
        (by simpa only [Capped, if_pos hwc] using hg)
    · rw [if_neg he]
      exact of_high_dvd ((pow_dvd_pow p (show b + 1 ≤ v + w by omega)).trans hd)
  next hbc =>
    have he : b = cap := by omega
    exact (pow_dvd_pow p (show cap ≤ v + w by omega)).trans hd

theorem capped_sum {ι : Type*} (s : Finset ι) {p : R} {cap b : ℕ}
    {f l : ι → R} (h : ∀ i ∈ s, Capped p cap b (f i) (l i)) :
    Capped p cap b (∑ i ∈ s, f i) (∑ i ∈ s, l i) := by
  unfold Capped at *
  split
  next hb => exact sum s (fun i hi => by simpa only [if_pos hb] using h i hi)
  next hb => exact Finset.dvd_sum (fun i hi => by simpa only [if_neg hb] using h i hi)

theorem capped_final {p f l : R} {cap v : ℕ}
    (h : Capped p cap v f l) (hnext : cap ≤ v + 1)
    (hl : p ∣ l) : p ^ cap ∣ f := by
  unfold Capped at h
  split at h
  next hvc =>
    exact (pow_dvd_pow p hnext).trans (promote h hl)
  next => exact h

end JonesRec.Ore.DCurv.LeadingResidue
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_mul_lowered
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_sum
#print axioms JonesRec.Ore.DCurv.LeadingResidue.capped_final
