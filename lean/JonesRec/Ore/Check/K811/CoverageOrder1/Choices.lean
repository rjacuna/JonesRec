import JonesRec.Ore.Check.K811.CoverageOrder1.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1
theorem nonnegative_choices_covered : ∀ t ∈ choices c.roots0 c.k,
  0 ≤ c.dcl (List.replicate c.orbits.length 0) t → t = w0.t0 ∨ t = w1.t0 ∨ t = w2.t0 ∨ t = w3.t0 ∨ t = w4.t0 ∨ t = w5.t0 ∨ t = w6.t0 ∨ t = w7.t0 ∨ t = w8.t0 := by decide +kernel
#print axioms nonnegative_choices_covered
noncomputable def Excluded (t : List ℕ) : Prop := (¬ HasPolySol (specAt 2 JonesRec.Ore.Check.K811.Ahat) c.n c.k (c.ratio (List.replicate c.orbits.length 0) t) (DOf c.g c.orbits (List.replicate c.orbits.length 0)) (c.dcl (List.replicate c.orbits.length 0) t))
theorem all_classes_excluded
  (h0 : Excluded w0.t0)
  (h1 : Excluded w1.t0)
  (h2 : Excluded w2.t0)
  (h3 : Excluded w3.t0)
  (h4 : Excluded w4.t0)
  (h5 : Excluded w5.t0)
  (h6 : Excluded w6.t0)
  (h7 : Excluded w7.t0)
  (h8 : Excluded w8.t0)
  : ∀ t ∈ choices c.roots0 c.k, 0 ≤ c.dcl (List.replicate c.orbits.length 0) t → Excluded t := by
  intro t ht hd
  rcases nonnegative_choices_covered t ht hd with ht0 | ht1 | ht2 | ht3 | ht4 | ht5 | ht6 | ht7 | ht8
  · simpa only [ht0] using h0
  · simpa only [ht1] using h1
  · simpa only [ht2] using h2
  · simpa only [ht3] using h3
  · simpa only [ht4] using h4
  · simpa only [ht5] using h5
  · simpa only [ht6] using h6
  · simpa only [ht7] using h7
  · simpa only [ht8] using h8
#print axioms all_classes_excluded
end JonesRec.Ore.Sys.K811Q2Order1
