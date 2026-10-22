import JonesRec.SkeinUV.AffineSerialSupport
import JonesRec.SkeinUV.ProducerSpecialization

namespace JonesRec.SkeinUV.Producer.Affine
open AffineNorm RationalReplay RationalReplay.Wire
noncomputable section

/-- A supported, successful lookup supplies its own interval and all Racah
program guards. The caller does not provide scalar equality or interval data. -/
theorem checked_supported_recouple (color root : Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate)
    (a b i c d j : Label) (report : Wire.Certificate)
    (supported : admissible a b i=true ∧ admissible c d i=true ∧
      admissible a d j=true ∧ admissible b c j=true)
    (accepted : checkedTable color root bounds table (.recouple a b i c d j)=some report) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      report.report.decode.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        Engine.recouple (Formal.A:FormalField)
          (AffineRacah.natAt a av bv) (AffineRacah.natAt b av bv) (AffineRacah.natAt i av bv)
          (AffineRacah.natAt c av bv) (AffineRacah.natAt d av bv) (AffineRacah.natAt j av bv) := by
  let input : AffineRacah.Input := ⟨a,b,i,c,d,j⟩
  have hadm : (admissible a b i && admissible c d i && admissible a d j && admissible b c j)=true := by
    simp [supported.1,supported.2.1,supported.2.2.1,supported.2.2.2]
  cases hb : bounds a b i c d j with
  | none => simp [checkedTable,spec,hadm,hb] at accepted
  | some interval =>
    apply checked_recouple_eventually input interval color root bounds table report hb hadm accepted
    intro l hl
    simp only [input,AffineRacah.Input.colors,List.mem_cons,List.not_mem_nil,or_false] at hl
    obtain ⟨ha,hb,hi⟩ := admissible_nonnegative _ _ _ supported.1
    obtain ⟨hc,hd,_⟩ := admissible_nonnegative _ _ _ supported.2.1
    have hj := (admissible_nonnegative _ _ _ supported.2.2.1).2.2
    rcases hl with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption

/-- Exact grouping/cancellation of every accepted factorial Counter commutes
with specialization, with its own finite order bound derived from the data. -/
theorem counter_spec_eventually (p : Program) (out : RationalReplay.Expr)
    (accepted : counter p=some out) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      out.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        p.eval Formal.A av bv := by
  unfold counter at accepted
  split at accepted
  · rename_i hp
    cases Option.some.inj accepted
    obtain ⟨B,hB⟩ := AffineRat.orders_in_chamber p.facts hp.2.2
    refine ⟨B,fun bv hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hb
    refine ⟨low,fun av hav => ?_⟩
    rw [AffineExpression.eval_counter]
    exact AffineRat.value_specialize p.facts p.parity Formal.A av bv
      (AffineRat.orderBound p.facts av bv) hp.1 hp.2.1 (hlow av hav)
      (fun n hn _ => formal_balanced_nonzero n hn) formal_quantum_denominator_nonzero
  · contradiction

/-- The complete accepted theta/Delta vertex, before assembling tree norms. -/
theorem vertex_eval_eventually (a b c : Label) (p : Program)
    (accepted : vertex a b c=some p) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      p.eval Formal.A av bv=
        Engine.theta (Formal.A:FormalField) (AffineRacah.natAt a av bv)
          (AffineRacah.natAt b av bv) (AffineRacah.natAt c av bv) /
        Engine.loop (Formal.A:FormalField) (AffineRacah.natAt c av bv) := by
  unfold vertex at accepted
  split at accepted
  · rename_i hadm
    cases Option.some.inj accepted
    obtain ⟨B,hB⟩ := chamber_and _ _
      (AffineRacah.triangle_eventually a b c (admissible_triangleAccepted a b c hadm))
      (Label.nonnegative_in_chamber c (admissible_nonnegative a b c hadm).2.2)
    refine ⟨B,fun bv hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hb
    refine ⟨low,fun av hav => ?_⟩
    have ht := (hlow av hav).1
    have hc := (hlow av hav).2
    rw [Program.eval_mul _ _ Formal.A av bv formal_factorial_nonzero,Program.eval_inv,
      AffineRacah.theta_eval a b c av bv Formal.A ht.1 ht.2.1 ht.2.2.1 ht.2.2.2
        formal_factorial_nonzero formal_quantum_denominator_nonzero,
      Program.delta_eval c Formal.A av bv _ (Int.toNat_of_nonneg hc).symm
        formal_factorial_nonzero formal_quantum_denominator_nonzero]
    rfl
  · contradiction

/-- Successful execution of the source chain checker derives every triangle
and its exact tuple lengths. -/
theorem chain_support (previous : Label) (colors totals : List Label) (finish : Label) (p : Program)
    (accepted : chain previous colors totals=some (finish,p)) : Chain previous colors totals finish := by
  induction colors generalizing previous totals p finish with
  | nil =>
    cases totals with
    | nil =>
      simp only [chain,Option.some.injEq,Prod.mk.injEq] at accepted
      rcases accepted with ⟨rfl,rfl⟩
      exact .nil _
    | cons _ _ => simp [chain] at accepted
  | cons c colors ih =>
    cases totals with
    | nil => simp [chain] at accepted
    | cons z totals =>
      cases hv : vertex previous c z with
      | none => simp [chain,hv] at accepted
      | some v =>
        cases hr : chain z colors totals with
        | none => simp [chain,hv,hr] at accepted
        | some rest =>
          simp only [chain,hv,hr,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at accepted
          rcases accepted with ⟨rfl,rfl⟩
          have hadm : admissible previous c z=true := by
            unfold vertex at hv
            split at hv
            · assumption
            · contradiction
          exact .cons hadm (ih z totals rest.1 rest.2 hr)

/-- Specialization passes through every vertex of the complete source norm
chain. Counter cancellation is applied only after this product identity. -/
theorem chain_eval_eventually (previous : Label) (colors totals : List Label)
    (finish : Label) (p : Program) (accepted : chain previous colors totals=some (finish,p)) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      p.eval Formal.A av bv=ProductionTree.chainProduct (Engine.theta (Formal.A:FormalField))
        (Engine.loop (Formal.A:FormalField)) (AffineRacah.natAt previous av bv)
        ((colors.map (fun l => AffineRacah.natAt l av bv)).zip
          (totals.map (fun l => AffineRacah.natAt l av bv))) := by
  induction colors generalizing previous totals finish p with
  | nil =>
    cases totals with
    | nil =>
      simp only [chain,Option.some.injEq,Prod.mk.injEq] at accepted
      rcases accepted with ⟨rfl,rfl⟩
      exact ⟨0,fun _ _ => ⟨0,fun _ _ => by simp [Program.eval_one,ProductionTree.chainProduct]⟩⟩
    | cons _ _ => simp [chain] at accepted
  | cons c colors ih =>
    cases totals with
    | nil => simp [chain] at accepted
    | cons z totals =>
      cases hv : vertex previous c z with
      | none => simp [chain,hv] at accepted
      | some v =>
        cases hr : chain z colors totals with
        | none => simp [chain,hv,hr] at accepted
        | some rest =>
          simp only [chain,hv,hr,Option.bind_some,Option.some.injEq,Prod.mk.injEq] at accepted
          rcases accepted with ⟨rfl,rfl⟩
          obtain ⟨B,hB⟩ := chamber_and _ _ (vertex_eval_eventually previous c z v hv)
            (ih z totals rest.1 rest.2 hr)
          refine ⟨B,fun bv hb => ?_⟩
          obtain ⟨low,hlow⟩ := hB bv hb
          refine ⟨low,fun av hav => ?_⟩
          rw [Program.eval_mul _ _ Formal.A av bv formal_factorial_nonzero,
            (hlow av hav).1,(hlow av hav).2]
          rfl

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.checked_supported_recouple
#print axioms JonesRec.SkeinUV.Producer.Affine.counter_spec_eventually
#print axioms JonesRec.SkeinUV.Producer.Affine.vertex_eval_eventually

#print axioms JonesRec.SkeinUV.Producer.Affine.chain_eval_eventually
