import JonesRec.TL.ProjectedCupSlide
import JonesRec.TL.Plat.CupState
import JonesRec.Skein.K811PlatNormalization

/-! Actual standard four-plat cup state. The insertion plan is `[0,0]`.
No recurrence, candidate operator, sampled equality or readout assumption
is used in these diagram identities. -/
namespace JonesRec.Skein
open JonesRec.TLC JonesRec.TLC.TLCat JonesRec.Engine.Plat
universe u
variable {K : Type*} [Field K]

theorem projected_four_cups_insert (T : TLCat.{u} K) (n : ℕ) :
    T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4) =
      T.comp (T.insPK n 0 2)
        (T.comp (T.PoutC n 2) (T.cupsOfK n [0] 2)) := by
  change T.comp (T.PoutC n 4)
    (T.comp (T.insCK n 0 2) (T.cupsOfK n [0] 2)) = _
  rw [← T.comp_assoc, T.PoutC_insCK n 0 2 (by omega), T.comp_assoc]

theorem projected_four_cups_two_insertions (T : TLCat.{u} K) (n : ℕ) :
    T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4) =
      T.comp (T.insPK n 0 2) (T.insPK n 0 0) := by
  rw [projected_four_cups_insert]
  change T.comp (T.insPK n 0 2)
    (T.comp (T.PoutC n 2) (T.comp (T.insCK n 0 0) (T.id 0))) = _
  rw [← T.comp_assoc (T.PoutC n 2), T.PoutC_insCK n 0 0 (by omega)]
  simp only [TLCat.PoutC, T.one_def, tgtN, T.comp_id]

theorem projected_zero_cup_vertex (T : TLCat.{u} K) (n : ℕ) :
    T.comp (T.eqH (by omega : 0+n+n=n+n)) (T.cupRP n 0) =
      T.Vg n n 0 := by
  have hv : T.Vg n n 0 =
      T.comp (T.eqH (by omega : 0+2*n=n+n)) (T.PV 0 0 n n n 0) := by
    show T.VgM (n+n) n n 0 = _
    rw [T.VgM_of_adm n 0 0 (by omega : 0+0=0)
      (by omega : 0+0+2*n=n+n) (by omega) (by omega),
      T.castV_PV (x := n) (y := n) _ _ (by omega) (by omega)]
  rw [hv]
  unfold TLCat.cupRP TLCat.Pnew TLCat.cupE TLCat.PV
  have hz : T.f 0 0 = T.id 0 := JW.f_zero _
  rw [hz, T.comp_id]
  simp only [Nat.zero_add, Nat.add_zero, T.comp_assoc, T.eqH_self, T.id_comp]
  rw [← T.f_eq_fsh_zero, ← TLCat.ff]
  rw [← T.comp_assoc (T.eqH _), T.eqH_ff]
  simp only [← T.comp_assoc, T.eqH_comp_eqH, T.eqH_ff]
  simp only [T.comp_assoc, T.eqH_comp_eqH]

theorem bent_zero_projector_absorption (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ k ≤ n+n, JW.Δ T.δ k ≠ 0) :
    T.comp (T.wrn n (T.eqH (Nat.zero_add n)))
      (T.comp (T.wrn n (T.Vg 0 n n)) (T.Vg n n 0)) = T.Vg n n 0 := by
  rw [← T.comp_assoc, ← T.wrn_comp,
    T.Vg_zero_self n (fun k hk => hΔ k (by omega)),
    T.wrn_f n n n le_rfl, T.f_Vg n n 0 hΔ]

/-- The inverse cast version is useful when padding the actual cup state:
the cup itself, rather than a presumed vacuum readout, is the zero vertex. -/
theorem zero_cup_as_vertex (T : TLCat.{u} K) (n : ℕ) :
    T.cupRP n 0 =
      T.comp (T.eqH (by omega : n+n=0+n+n)) (T.Vg n n 0) := by
  have hv := projected_zero_cup_vertex T n
  have hi := congrArg
    (fun x => T.comp (T.eqH (by omega : n+n=0+n+n)) x) hv
  simpa only [← T.comp_assoc, T.eqH_comp_eqH, T.eqH_self,
    T.id_comp] using hi

/-- A direct expression of the standard cup state by two zero vertices,
including the casts before any tree-bending simplification. -/
theorem projected_four_cups_zero_vertices (T : TLCat.{u} K) (n : ℕ) :
    T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4) =
      T.comp
        (T.wrn n (T.wrn n
          (T.comp (T.eqH (by omega : n+n=0+n+n)) (T.Vg n n 0))))
        (T.comp (T.eqH (by omega : n+n=0+n+n)) (T.Vg n n 0)) := by
  rw [projected_four_cups_two_insertions]
  change T.comp (T.wrn n (T.wrn n (T.cupRP n 0)))
    (T.cupRP n 0) = _
  rw [zero_cup_as_vertex]

/-- Removing the bent zero-channel projector with its explicit inverse
cast, without any assumption about the knot sequence. -/
theorem bent_zero_as_vertex (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ k ≤ n+n, JW.Δ T.δ k ≠ 0) :
    T.comp (T.wrn n (T.Vg 0 n n)) (T.Vg n n 0) =
      T.comp (T.eqH (by omega : n+n=0+n+n)) (T.Vg n n 0) := by
  have ha := bent_zero_projector_absorption T n hΔ
  rw [T.wrn_eqH] at ha
  have hi := congrArg
    (fun x => T.comp (T.eqH (by omega : n+n=0+n+n)) x) ha
  simpa only [← T.comp_assoc, T.eqH_comp_eqH, T.eqH_self,
    T.id_comp] using hi

/-- The genuine four-cup state is the bent zero-channel tree. This is the
geometric cut connecting the fixed-color skein vacuum to the plat closure. -/
theorem projected_four_cups_bent_tree (T : TLCat.{u} K) (n : ℕ)
    (hΔ : ∀ k ≤ n+n, JW.Δ T.δ k ≠ 0) :
    T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4) =
      T.comp (T.eqH (by
        simp only [tgtN]
        omega : n+n+n+n=tgtN n 4))
        (T.comp (T.wrn n (T.vY n n n 0)) (T.Vg n n 0)) := by
  rw [projected_four_cups_zero_vertices]
  simp only [T.wrn_comp, T.wrn_eqH, TLCat.vY, T.comp_assoc]
  rw [bent_zero_as_vertex T n hΔ]
  rfl


theorem projected_four_caps (T : TLCat.{u} K) (D : TLCat.Dagger T) (n : ℕ) :
    T.comp (T.capsOfK n [0,0] 4) (T.PoutC n 4) =
      D.dag (T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4)) := by
  have hd : D.dag (T.cupsOfK n [0,0] 4) = T.capsOfK n [0,0] 4 := by
    simpa using T.dag_cupsOfK D n [0,0] (by decide)
  rw [D.dag_comp, T.dag_PoutC D n 4, hd]

/-- Exact closed-plat readout of the actual projected cup state.
The further identification with the bent zero-channel tree is separate. -/
theorem standard_four_plat_pairing (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (n : ℕ) (word : List ℤ) :
    T.platBracketPlan A n 4 [0,0] [0,0] word =
      T.tr 0 (T.comp
        (D.dag (T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4)))
        (T.comp (T.cableK A n 4 word)
          (T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4)))) := by
  unfold TLCat.platBracketPlan
  rw [← projected_four_caps T D n]
  simp only [T.mul_def, T.comp_assoc]

theorem actual_p811_projected_pairing (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (n : ℕ) :
    T.platBracket A n Ore.Check.PlatSources.p811 =
      T.tr 0 (T.comp
        (D.dag (T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4)))
        (T.comp (T.cableK A n 4 Ore.Check.PlatSources.p811.word)
          (T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4)))) := by
  change T.platBracketPlan A n 4 [0,0] [0,0]
    Ore.Check.PlatSources.p811.word = _
  exact standard_four_plat_pairing T D A n _

/-- The stored plat closes the bent skein vacuum, with the actual cable
word. No identification of a peripheral longitude with a shift is used. -/
theorem actual_p811_bent_pairing (T : TLCat.{u} K) (D : TLCat.Dagger T)
    (A : K) (n : ℕ) (hΔ : ∀ k ≤ n+n, JW.Δ T.δ k ≠ 0) :
    let b : T.Hom 0 (tgtN n 4) :=
      T.comp (T.eqH (by
        simp only [tgtN]
        omega : n+n+n+n=tgtN n 4))
        (T.comp (T.wrn n (T.vY n n n 0)) (T.Vg n n 0))
    T.platBracket A n Ore.Check.PlatSources.p811 =
      T.tr 0 (T.comp (D.dag b)
        (T.comp (T.cableK A n 4 Ore.Check.PlatSources.p811.word) b)) := by
  dsimp only
  rw [actual_p811_projected_pairing T D A n,
    projected_four_cups_bent_tree T n hΔ]

/-- The stored Jones sequence is read from this actual closed cup pairing.
This uses the proved framing and quantum-dimension normalization. -/
theorem formal_jones_projected_pairing (T : TLCat.{u} (RatFunc ℚ))
    (D : TLCat.Dagger T)
    (hδ : T.δ = -((RatFunc.X : RatFunc ℚ) ^ (2 : ℤ) +
      (RatFunc.X : RatFunc ℚ) ^ (-2 : ℤ))) (n : ℕ) :
    Holonomic.PlatSymbolic.jones Ore.Check.PlatSources.p811 n =
      ((-1) ^ n * (RatFunc.X : RatFunc ℚ) ^ (n ^ 2 + 2 * n)) ^ (-4 : ℤ) *
        T.tr 0 (T.comp
          (D.dag (T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4)))
          (T.comp (T.cableK RatFunc.X n 4 Ore.Check.PlatSources.p811.word)
            (T.comp (T.PoutC n 4) (T.cupsOfK n [0,0] 4)))) / JW.Δ T.δ n := by
  rw [formal_jones_actual_p811_normalized T D hδ n,
    actual_p811_projected_pairing T D RatFunc.X n]

#print axioms projected_four_cups_two_insertions
#print axioms projected_zero_cup_vertex
#print axioms bent_zero_projector_absorption
#print axioms zero_cup_as_vertex
#print axioms projected_four_cups_zero_vertices
#print axioms bent_zero_as_vertex
#print axioms projected_four_cups_bent_tree
#print axioms standard_four_plat_pairing
#print axioms actual_p811_projected_pairing
#print axioms actual_p811_bent_pairing
#print axioms formal_jones_projected_pairing
end JonesRec.Skein
