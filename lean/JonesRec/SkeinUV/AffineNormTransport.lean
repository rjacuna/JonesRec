import JonesRec.SkeinUV.AffineScalarTransport
import JonesRec.SkeinUV.FusionLayout

namespace JonesRec.SkeinUV.Producer.Affine
open AffineNorm RationalReplay RationalReplay.Wire
noncomputable section

/-- Acceptance derives both the whole chain product and its actual terminal
colour. No intermediate tree or terminal equality is supplied by the caller. -/
theorem chain_tree_eventually (x : Label) (cs ns : List Label) (z : Label) (p : Program)
    (accepted : chain x cs ns=some (z,p)) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      let f := fun l => AffineRacah.natAt l av bv
      p.eval Formal.A av bv=ProductionTree.chainProduct (Engine.theta (Formal.A:FormalField))
        (Engine.loop (Formal.A:FormalField)) (f x) ((cs.map f).zip (ns.map f)) ∧
      (ProductionTree.chain (.leaf (f x)) ((cs.map f).zip (ns.map f))).colour=f z := by
  obtain ⟨B,hB⟩ := chamber_and _ _ (chain_eval_eventually x cs ns z p accepted)
    (chain_support x cs ns z p accepted).native_eventually
  refine ⟨B,fun bv hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB bv hb
  exact ⟨low,fun av ha => ⟨(hlow av ha).1,((hlow av ha).2.tree_admissible (.leaf (AffineRacah.natAt x av bv)) rfl trivial).2⟩⟩

/-- Every accepted source norm uses precisely the prefix, block, and suffix
of the native decoded tree, including its external normalization. -/
theorem norm_layout_eventually (a root : Label) (s : FusionLayout Label) (p : Program)
    (accepted : norm a root s.colors s.state s.position s.size=some p) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      p.eval Formal.A av bv=
        (s.map (fun l => AffineRacah.natAt l av bv)).native.normProduct
          (Engine.theta (Formal.A:FormalField)) (Engine.loop (Formal.A:FormalField)) *
        (Engine.loop (Formal.A:FormalField) (AffineRacah.natAt root av bv) /
          Engine.theta (Formal.A:FormalField) (AffineRacah.natAt a av bv)
            (AffineRacah.natAt a av bv) (AffineRacah.natAt root av bv)) := by
  have hs := s.shape
  simp only [norm,hs,not_true_eq_false,ite_false,FusionLayout.head_color,
    FusionLayout.prefix_colors,FusionLayout.prefix_state,FusionLayout.block_first,
    FusionLayout.block_colors,FusionLayout.block_state,FusionLayout.terminal_state,
    FusionLayout.suffix_colors,FusionLayout.suffix_state] at accepted
  cases hl : chain s.first (s.pre.map Prod.fst) (s.pre.map Prod.snd) with
  | none => simp [hl] at accepted
  | some left =>
    cases hb : chain s.blockFirst (s.block.map Prod.fst) (s.block.map Prod.snd) with
    | none => simp [hl,hb] at accepted
    | some block =>
      cases hj : vertex left.1 block.1 s.terminal with
      | none => simp [hl,hb,hj] at accepted
      | some join =>
        cases ht : chain s.terminal (s.suffix.map Prod.fst) (s.suffix.map Prod.snd) with
        | none => simp [hl,hb,hj,ht] at accepted
        | some tail =>
          by_cases hadm : admissible a a root=true
          · simp [hl,hb,hj,ht,hadm] at accepted
            subst p
            have hn : vertex a a root=some ((Program.theta a a root).mul (Program.delta root).inv) := by
              simp [vertex,hadm]
            obtain ⟨B,hB⟩ := chamber_and _ _
              (chamber_and _ _ (chain_tree_eventually _ _ _ _ _ hl) (chain_tree_eventually _ _ _ _ _ hb))
              (chamber_and _ _ (vertex_eval_eventually _ _ _ _ hj)
                (chamber_and _ _ (chain_eval_eventually _ _ _ _ _ ht) (vertex_eval_eventually _ _ _ _ hn)))
            refine ⟨B,fun bv hbv => ?_⟩
            obtain ⟨low,hlow⟩ := hB bv hbv
            refine ⟨low,fun av hav => ?_⟩
            obtain ⟨⟨⟨el,cl⟩,⟨eb,cb⟩⟩,ej,et,en⟩ := hlow av hav
            have he : ((Program.theta a a root).inv.mul (Program.delta root)).eval Formal.A av bv=
                (Engine.theta (Formal.A:FormalField) (AffineRacah.natAt a av bv)
                  (AffineRacah.natAt a av bv) (AffineRacah.natAt root av bv) /
                 Engine.loop (Formal.A:FormalField) (AffineRacah.natAt root av bv))⁻¹ := by
              rw [← en]
              simp only [Program.eval_mul _ _ Formal.A av bv formal_factorial_nonzero,Program.eval_inv]
              simp [mul_comm]
            simp only [Program.eval_mul _ _ Formal.A av bv formal_factorial_nonzero] at he
            simp only [Program.eval_mul _ _ Formal.A av bv formal_factorial_nonzero,el,eb,ej,et]
            rw [he]
            simp only [ProductionTree.FusedState.normProduct,FusionLayout.native,FusionLayout.map,
              ProductionTree.FusedState.left,ProductionTree.FusedState.middle]
            have ezip (xs : List (Label × Label)) :
                ((xs.map Prod.fst).map (fun l => AffineRacah.natAt l av bv)).zip
                  ((xs.map Prod.snd).map (fun l => AffineRacah.natAt l av bv))=
                xs.map (fun q => (AffineRacah.natAt q.1 av bv,AffineRacah.natAt q.2 av bv)) := by
              induction xs with
              | nil => rfl
              | cons q xs ih => simpa only [List.map_cons,List.zip_cons_cons] using congrArg (List.cons (AffineRacah.natAt q.1 av bv,AffineRacah.natAt q.2 av bv)) ih
            rw [ezip s.pre] at cl
            rw [ezip s.block] at cb
            simp only [ezip,cl,cb]
            simp [div_eq_mul_inv,mul_comm]
          · simp [hl,hb,hj,ht,hadm] at accepted

/-- The layout required by the native decoder is obtained from the source
acceptance guard itself, rather than supplied as an extra certificate. -/
theorem norm_eventually (a root : Label) (cs ns : List Label) (position count : ℕ)
    (p : Program) (accepted : norm a root cs ns position count=some p) :
    ∃ s : FusionLayout Label, s.colors=cs ∧ s.state=ns ∧ s.position=position ∧ s.size=count ∧
      ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
        p.eval Formal.A av bv=
          (s.map (fun l => AffineRacah.natAt l av bv)).native.normProduct
            (Engine.theta (Formal.A:FormalField)) (Engine.loop (Formal.A:FormalField)) *
          (Engine.loop (Formal.A:FormalField) (AffineRacah.natAt root av bv) /
            Engine.theta (Formal.A:FormalField) (AffineRacah.natAt a av bv)
              (AffineRacah.natAt a av bv) (AffineRacah.natAt root av bv)) := by
  have hs : 1≤position ∧ 1≤count ∧ position+count≤cs.length ∧ ns.length+1=cs.length := by
    by_contra h
    simp [norm,h] at accepted
  obtain ⟨s,hc,hn,hp,hsz⟩ := FusionLayout.exists_of_lengths cs ns position count hs.1 hs.2.1 hs.2.2.1 hs.2.2.2
  refine ⟨s,hc,hn,hp,hsz,?_⟩
  apply norm_layout_eventually a root s p
  simpa [hc,hn,hp,hsz] using accepted

/-- A successful complete norm request specializes to the native decoded-tree
scalar. Both the layout and the normalization are derived from acceptance. -/
theorem norm_spec_eventually (a root : Label) (cs ns : List Label) (position count : ℕ)
    (bounds : BoundsTable) (out : RationalReplay.Expr)
    (accepted : spec a root bounds (.norm cs ns position count)=some out) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      out.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        (nativeScalars (Formal.A:FormalField) (AffineRacah.natAt a av bv)
          (AffineRacah.natAt root av bv)).norm
          (cs.map (fun l => AffineRacah.natAt l av bv))
          (ns.map (fun l => AffineRacah.natAt l av bv)) position count := by
  cases hp : norm a root cs ns position count with
  | none => simp [spec,hp] at accepted
  | some p =>
    have hc : counter p=some out := by simpa [spec,hp] using accepted
    obtain ⟨s,hcs,hns,hpos,hcount,hsem⟩ := norm_eventually a root cs ns position count p hp
    obtain ⟨B,hB⟩ := chamber_and _ _ (counter_spec_eventually p out hc) hsem
    refine ⟨B,fun bv hb => ?_⟩
    obtain ⟨low,hlow⟩ := hB bv hb
    refine ⟨low,fun av ha => ?_⟩
    rw [(hlow av ha).1,(hlow av ha).2]
    have hd := (s.map (fun l => AffineRacah.natAt l av bv)).native_decode
    simp only [FusionLayout.map_colors,FusionLayout.map_state,FusionLayout.map_position,
      FusionLayout.map_size,hcs,hns,hpos,hcount] at hd
    simp only [nativeScalars,hd]

/-- A checked certificate for a norm needs no externally asserted native
scalar agreement. The same accepted checker supplies every premise. -/
theorem checked_norm_eventually (a root : Label) (bounds : BoundsTable)
    (table : Syntax.Query Label → Option Wire.Certificate) (cs ns : List Label)
    (position count : ℕ) (report : Wire.Certificate)
    (accepted : checkedTable a root bounds table (.norm cs ns position count)=some report) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      report.report.decode.eval (evalPoly (algebraMap ℚ FormalField) Formal.A (Formal.A^av) (Formal.A^bv))=
        (nativeScalars (Formal.A:FormalField) (AffineRacah.natAt a av bv)
          (AffineRacah.natAt root av bv)).norm
          (cs.map (fun l => AffineRacah.natAt l av bv))
          (ns.map (fun l => AffineRacah.natAt l av bv)) position count := by
  cases he : spec a root bounds (.norm cs ns position count) with
  | none => simp [checkedTable,he] at accepted
  | some e =>
    cases ht : table (.norm cs ns position count) with
    | none => simp [checkedTable,he,ht] at accepted
    | some c =>
      by_cases hc : c.checkAgainst e=true
      · simp [checkedTable,he,ht,hc] at accepted
        subst report
        obtain ⟨B,hB⟩ := chamber_and _ _ (certificate_checked_eventually c e hc)
          (norm_spec_eventually a root cs ns position count bounds e he)
        refine ⟨B,fun bv hb => ?_⟩
        obtain ⟨low,hlow⟩ := hB bv hb
        exact ⟨low,fun av ha => (hlow av ha).1.trans (hlow av ha).2⟩
      · simp [checkedTable,he,ht,hc] at accepted

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.norm_eventually

#print axioms JonesRec.SkeinUV.Producer.Affine.checked_norm_eventually
