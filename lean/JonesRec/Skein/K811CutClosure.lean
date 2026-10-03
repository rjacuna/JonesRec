import JonesRec.Skein.K811CutProjectorSaturation
import JonesRec.Skein.K811FourCupCut

/-! Literal return-ribbon closure of the stored cut. Casts, four-plat
cup plan and unchanged braid word are explicit. No Ann premise is used. -/
namespace JonesRec.Skein
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.Engine.Plat
universe u
variable {K : Type*} [Field K]

/-- Close the return ribbon using the actual categorical trace, before
identifying the resulting cup plan or its projectors. -/
theorem actual811_cut_nested_closure (T : TLCat.{u} K) (A : K) (n : ℕ) :
    T.tr n (T.comp (raw811Cut T A n) (T.f n n)) =
      T.tr 0 (T.comp (T.capsG 0 0 n)
        (T.comp (T.eqH (by omega : n+n=0+2*n))
          (T.comp (T.wrn n (T.comp (raw811Cut T A n) (T.f n n)))
            (T.comp (T.eqH (by omega : 0+2*n=n+n)) (T.cupsG 0 0 n))))) := by
  simpa only [TLCat.nestCaps, TLCat.nestCups, T.comp_assoc] using
    T.tr_eq_nest n (T.comp (raw811Cut T A n) (T.f n n))

/-- The crossing on three cables, with a return ribbon added on the right,
is the actual four-cable crossing of the stored source. -/
theorem actual811_return_cross (T : TLCat.{u} K) (A : K) (n : ℕ)
    (l : ℤ) (hl : l=2 ∨ l= -1) :
    T.comp (T.eqH (by simp only [tgtN]; omega : n+n+n+n=tgtN n 4))
      (T.wrn n (T.cross A n l)) =
    T.comp (T.crossK A n 4 l)
      (T.eqH (by simp only [tgtN]; omega : n+n+n+n=tgtN n 4)) := by
  rcases hl with rfl | rfl
  · change T.comp (T.eqH _) (T.wrn n (T.Xab A (n+n+n) n n n)) =
      T.comp (T.Xab A (tgtN n 4) (0+n) n n) (T.eqH _)
    rw [T.wrn_Xab (n+n+n) n n n n (by omega)]
    simpa only [Nat.zero_add] using (T.Xab_eqH
      (by simp only [tgtN]; omega : n+n+n+n=tgtN n 4) n n n).symm
  · change T.comp (T.eqH _) (T.wrn n (T.Xab A⁻¹ (n+n+n) 0 n n)) =
      T.comp (T.Xab A⁻¹ (tgtN n 4) 0 n n) (T.eqH _)
    rw [T.wrn_Xab (n+n+n) 0 n n n (by omega)]
    exact (T.Xab_eqH _ 0 n n).symm

/-- Every letter of the unchanged word retains the same ordering after
padding. The four-plat cable is not a reverse or inverse word. -/
theorem actual811_return_word (T : TLCat.{u} K) (A : K) (n : ℕ)
    (w : List ℤ) (hl : ∀ l ∈ w, l=2 ∨ l= -1) :
    T.comp (T.eqH (by simp only [tgtN]; omega : n+n+n+n=tgtN n 4))
      (T.wrn n (T.cable A n w)) =
    T.comp (T.cableK A n 4 w)
      (T.eqH (by simp only [tgtN]; omega : n+n+n+n=tgtN n 4)) := by
  induction w with
  | nil => simp only [TLCat.cable, TLCat.cableK, T.one_def, T.wrn_id,
      T.id_comp, T.comp_id]
  | cons l w ih =>
    simp only [TLCat.cable, TLCat.cableK, T.mul_def, T.wrn_comp]
    rw [← T.comp_assoc,
      ih (fun t ht => hl t (List.mem_cons_of_mem _ ht)), T.comp_assoc,
      actual811_return_cross T A n l (hl l List.mem_cons_self), ← T.comp_assoc]

/-- A single projector on one side of the return cup already gives the
actual zero-channel vertex; the second projector is its mirrored copy. -/
theorem actual_zero_vertex_one_projector (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.comp (T.wrn n (T.f n n)) (T.nestCups n) = T.Vg n n 0 := by
  have hv : T.Vg n n 0 = T.comp (T.ff (n+n) n n) (T.nestCups n) := by
    rw [← projected_zero_cup_vertex T n]
    simp only [TLCat.cupRP, TLCat.Pnew, TLCat.cupE, TLCat.nestCups,
      Nat.zero_add]
    rw [← T.f_eq_fsh_zero, ← TLCat.ff, ← T.comp_assoc (T.eqH _),
      T.eqH_ff, T.comp_assoc]
    simp only [← T.comp_assoc, T.eqH_comp_eqH]
  have hm := T.nestCups_fsh n 0 n (by omega) hΔ
  simp only [Nat.add_zero, Nat.sub_zero, Nat.sub_self] at hm
  rw [hv, T.wrn_f n n n le_rfl]
  change T.comp (T.f (n+n) n) (T.nestCups n) =
    T.comp (T.ff (n+n) n n) (T.nestCups n)
  rw [TLCat.ff, T.mul_def, T.comp_assoc, hm, ← T.f_eq_fsh_zero,
    ← T.comp_assoc, ← T.mul_def,
    JW.idem (T.tl (n+n)) n (by change n ≤ n+n; omega) hΔ]

/-- Trace on the actual JW summand is closed by the genuine zero vertex.
The middle morphism is arbitrary; the projectors are constructed explicitly. -/
theorem actual_projected_trace_as_zero_vertex (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (n : ℕ) (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) (Z : T.End n) :
    T.tr n (T.f n n * Z * T.f n n) =
      T.tr 0 (T.comp (D.dag (T.Vg n n 0))
        (T.comp (T.wrn n Z) (T.Vg n n 0))) := by
  have hn : D.dag (T.nestCups n) = T.nestCaps n := by
    unfold TLCat.nestCups TLCat.nestCaps
    rw [D.dag_comp, D.dag_eqH, T.dag_cupsG D 0 0 (by omega)]
  have hc := congrArg (fun x => D.dag x) (actual_zero_vertex_one_projector T n hΔ)
  rw [D.dag_comp, D.dag_wrn, D.dag_f, hn] at hc
  rw [T.tr_eq_nest, T.mul_def, T.mul_def, T.wrn_comp, T.wrn_comp]
  simp only [T.comp_assoc]
  rw [actual_zero_vertex_one_projector T n hΔ,
    ← T.comp_assoc (T.nestCaps n) (T.wrn n (T.f n n)), hc]

#print axioms actual_projected_trace_as_zero_vertex
/-- The actual projected four-cup state closes the existing projected
left-cup morphism with the zero-channel return vertex. -/
theorem actual811_four_projected_cups_as_cut (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ j ≤ n+n+n, JW.Δ T.δ j ≠ 0) :
    T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4) =
      T.comp (T.eqH (by simp only [tgtN]; omega : n+n+n+n=tgtN n 4))
        (T.comp (T.wrn n (T.projectedCup n 0)) (T.Vg n n 0)) := by
  rw [projected_four_cups_bent_tree T n (fun j hj => hΔ j (by omega)),
    T.projectedCup_left_tree n hΔ]

/-- The actual stored plat is the zero-vertex closure of the true
three-cable projected cut morphism, with the actual cable word retained. -/
theorem actual811_plat_as_cut_tree_trace (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (n : ℕ) (hΔ : ∀ j ≤ n+n+n, JW.Δ T.δ j ≠ 0) :
    T.platBracket A n Ore.Check.PlatSources.p811 =
      T.tr 0 (T.comp (D.dag (T.Vg n n 0))
        (T.comp (T.wrn n (T.comp (D.dag (T.projectedCup n 0))
          (T.comp (T.cable A n K811BoundaryWord.word) (T.projectedCup n 0))))
          (T.Vg n n 0))) := by
  have hl : ∀ l ∈ K811BoundaryWord.word, l=2 ∨ l= -1 := by
    intro l hl; simp [K811BoundaryWord.word] at hl; omega
  rw [actual_p811_projected_pairing T D A n,
    actual811_four_projected_cups_as_cut T n hΔ, p811_word_binding]
  simp only [D.dag_comp, D.dag_eqH, D.dag_wrn, T.comp_assoc]
  rw [← T.comp_assoc (T.cableK A n 4 K811BoundaryWord.word) (T.eqH _),
    ← actual811_return_word T A n K811BoundaryWord.word hl]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.eqH _) (T.eqH _), T.eqH_comp_eqH, T.eqH_self, T.id_comp]
  simp only [T.wrn_comp, T.comp_assoc]

/-- Close the actual three-cable cut on its JW summand. This is a genuine
fixed-color Jones readout identity, not a peripheral shift identification. -/
theorem actual811_plat_as_projected_cut_trace (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (n : ℕ) (hΔ : ∀ j ≤ n+n+n, JW.Δ T.δ j ≠ 0) :
    T.platBracket A n Ore.Check.PlatSources.p811 =
      T.tr n (T.comp (D.dag (T.projectedCup n 0))
        (T.comp (T.cable A n K811BoundaryWord.word) (T.projectedCup n 0))) := by
  have hs : ∀ j < n, JW.Δ T.δ j ≠ 0 := fun j hj => hΔ j (by omega)
  have hp : T.comp (T.projectedCup n 0) (T.f n n) = T.projectedCup n 0 := by
    unfold TLCat.projectedCup
    rw [T.comp_assoc, T.comp_assoc, ← T.mul_def,
      JW.idem (T.tl n) n le_rfl hs]
  have hd := congrArg (fun x => D.dag x) hp
  rw [D.dag_comp, D.dag_f] at hd
  have htr := actual_projected_trace_as_zero_vertex T D n hs
    (T.comp (D.dag (T.projectedCup n 0))
      (T.comp (T.cable A n K811BoundaryWord.word) (T.projectedCup n 0)))
  simp only [T.mul_def, T.comp_assoc] at htr
  rw [hp, ← T.comp_assoc (T.f n n) (D.dag (T.projectedCup n 0)), hd] at htr
  rw [actual811_plat_as_cut_tree_trace T D A n hΔ]
  exact htr.symm

theorem actual811_projected_cup_bare (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ j < n, JW.Δ T.δ j ≠ 0) :
    T.projectedCup n 0 = T.comp (T.Pout n n) (T.cableCup n 0) := by
  unfold TLCat.projectedCup
  rw [← actual811_return_box T n, ← T.comp_assoc, ← T.mul_def,
    actual811_pout_return_absorption T n hΔ]

/-- The literal unprojected cut with one JW projector has precisely the
stored projected four-plat bracket. The unchanged braid and its actual
cap/cup routing supply the saturation, not a sequence assumption. -/
theorem actual811_raw_cut_jones_bracket (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (hA : A ≠ 0) (hδ : TLCat.HδB T A) (n : ℕ)
    (hΔ : ∀ j ≤ n+n+n, JW.Δ T.δ j ≠ 0) :
    T.tr n (T.comp (raw811Cut T A n) (T.f n n)) =
      T.platBracket A n Ore.Check.PlatSources.p811 := by
  have hs : ∀ j < n, JW.Δ T.δ j ≠ 0 := fun j hj => hΔ j (by omega)
  rw [actual811_cut_projected_readout T A hA hδ n hs,
    actual811_three_box_product T n,
    actual811_plat_as_projected_cut_trace T D A n hΔ,
    actual811_projected_cup_bare T n hs,
    D.dag_comp, actual811_dagger_pout T D n, actual811_dagger_cable_cup T D n]
  simp only [T.comp_assoc]
  rw [← T.comp_assoc (T.Pout n n) (T.cable A n K811BoundaryWord.word),
    ← T.mul_def, ← actual811_stored_word_pout T A hA hδ n,
    T.mul_def, T.comp_assoc,
    ← T.comp_assoc (T.Pout n n) (T.Pout n n), ← T.mul_def,
    actual811_pout_idem T n hs]

#print axioms actual811_raw_cut_jones_bracket
/-- Exact normalized symbolic source readout through the actual cut.
This concerns color n = J(n+1), with oriented writhe four. -/
theorem formal_jones_actual_projected_cut (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) +
      (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))) (n : ℕ) :
    Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      ((-1)^n * (RatFunc.X : RatFunc ℚ)^(n^2+2*n))^(-4 : ℤ) *
        T.tr n (T.comp (D.dag (T.projectedCup n 0))
          (T.comp (T.cable RatFunc.X n K811BoundaryWord.word) (T.projectedCup n 0))) /
        JW.Δ T.δ n := by
  have hΔ := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero hδ (n+n+n)
    (fun k hk _ => Recon.Specialise.qint_X_ne k hk)
  rw [formal_jones_actual_p811_normalized T D hδ n,
    actual811_plat_as_projected_cut_trace T D RatFunc.X n hΔ]

theorem formal_jones_actual_raw_cut (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) +
      (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))) (n : ℕ) :
    Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      ((-1)^n * (RatFunc.X : RatFunc ℚ)^(n^2+2*n))^(-4 : ℤ) *
        T.tr n (T.comp (raw811Cut T RatFunc.X n) (T.f n n)) /
        JW.Δ T.δ n := by
  have hΔ := Δ_ne_of_qint (RatFunc.X : RatFunc ℚ) RatFunc.X_ne_zero hδ (n+n+n)
    (fun k hk _ => Recon.Specialise.qint_X_ne k hk)
  rw [formal_jones_actual_p811_normalized T D hδ n,
    ← actual811_raw_cut_jones_bracket T D RatFunc.X RatFunc.X_ne_zero hδ n hΔ]

#print axioms formal_jones_actual_raw_cut
#print axioms formal_jones_actual_projected_cut
#print axioms actual811_plat_as_projected_cut_trace
#print axioms actual811_plat_as_cut_tree_trace
#print axioms actual_zero_vertex_one_projector
#print axioms actual811_four_projected_cups_as_cut
#print axioms actual811_cut_nested_closure
#print axioms actual811_return_word
end JonesRec.Skein
