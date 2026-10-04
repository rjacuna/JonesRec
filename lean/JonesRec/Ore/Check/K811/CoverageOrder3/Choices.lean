import JonesRec.Ore.Check.K811.CoverageOrder3.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3
theorem nonnegative_choices_covered : ∀ t ∈ choices c.roots0 c.k,
  0 ≤ c.dcl (List.replicate c.orbits.length 0) t → t = w0.t0 ∨ t = w1.t0 ∨ t = w2.t0 ∨ t = w3.t0 ∨ t = w4.t0 ∨ t = w5.t0 ∨ t = w6.t0 ∨ t = w7.t0 ∨ t = w8.t0 ∨ t = w9.t0 ∨ t = w10.t0 ∨ t = w11.t0 ∨ t = w12.t0 ∨ t = w13.t0 ∨ t = w14.t0 ∨ t = w15.t0 ∨ t = w16.t0 ∨ t = w17.t0 ∨ t = w18.t0 ∨ t = w19.t0 ∨ t = w20.t0 ∨ t = w21.t0 ∨ t = w22.t0 ∨ t = w23.t0 ∨ t = w24.t0 ∨ t = w25.t0 ∨ t = w26.t0 ∨ t = w27.t0 ∨ t = w28.t0 ∨ t = w29.t0 ∨ t = w30.t0 := by decide +kernel
#print axioms nonnegative_choices_covered
noncomputable def Excluded (t : List ℕ) : Prop := (¬ HasPolySol (JonesRec.Ore.Check.K811.Rop) c.n c.k (c.ratio (List.replicate c.orbits.length 0) t) (DOf c.g c.orbits (List.replicate c.orbits.length 0)) (c.dcl (List.replicate c.orbits.length 0) t))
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
  (h9 : Excluded w9.t0)
  (h10 : Excluded w10.t0)
  (h11 : Excluded w11.t0)
  (h12 : Excluded w12.t0)
  (h13 : Excluded w13.t0)
  (h14 : Excluded w14.t0)
  (h15 : Excluded w15.t0)
  (h16 : Excluded w16.t0)
  (h17 : Excluded w17.t0)
  (h18 : Excluded w18.t0)
  (h19 : Excluded w19.t0)
  (h20 : Excluded w20.t0)
  (h21 : Excluded w21.t0)
  (h22 : Excluded w22.t0)
  (h23 : Excluded w23.t0)
  (h24 : Excluded w24.t0)
  (h25 : Excluded w25.t0)
  (h26 : Excluded w26.t0)
  (h27 : Excluded w27.t0)
  (h28 : Excluded w28.t0)
  (h29 : Excluded w29.t0)
  (h30 : Excluded w30.t0)
  : ∀ t ∈ choices c.roots0 c.k, 0 ≤ c.dcl (List.replicate c.orbits.length 0) t → Excluded t := by
  intro t ht hd
  rcases nonnegative_choices_covered t ht hd with ht0 | ht1 | ht2 | ht3 | ht4 | ht5 | ht6 | ht7 | ht8 | ht9 | ht10 | ht11 | ht12 | ht13 | ht14 | ht15 | ht16 | ht17 | ht18 | ht19 | ht20 | ht21 | ht22 | ht23 | ht24 | ht25 | ht26 | ht27 | ht28 | ht29 | ht30
  · simpa only [ht0] using h0
  · simpa only [ht1] using h1
  · simpa only [ht2] using h2
  · simpa only [ht3] using h3
  · simpa only [ht4] using h4
  · simpa only [ht5] using h5
  · simpa only [ht6] using h6
  · simpa only [ht7] using h7
  · simpa only [ht8] using h8
  · simpa only [ht9] using h9
  · simpa only [ht10] using h10
  · simpa only [ht11] using h11
  · simpa only [ht12] using h12
  · simpa only [ht13] using h13
  · simpa only [ht14] using h14
  · simpa only [ht15] using h15
  · simpa only [ht16] using h16
  · simpa only [ht17] using h17
  · simpa only [ht18] using h18
  · simpa only [ht19] using h19
  · simpa only [ht20] using h20
  · simpa only [ht21] using h21
  · simpa only [ht22] using h22
  · simpa only [ht23] using h23
  · simpa only [ht24] using h24
  · simpa only [ht25] using h25
  · simpa only [ht26] using h26
  · simpa only [ht27] using h27
  · simpa only [ht28] using h28
  · simpa only [ht29] using h29
  · simpa only [ht30] using h30
#print axioms all_classes_excluded
end JonesRec.Ore.Sys.K811Q2Order3
