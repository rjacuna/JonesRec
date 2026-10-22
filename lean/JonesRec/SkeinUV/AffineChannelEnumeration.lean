import JonesRec.SkeinUV.AffineChannels

namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

 theorem other_face_even (x y z w e : Label)
    (h : (((x.add y).add z).add w).AllEven)
    (hf : ((x.add y).add e).AllEven) : ((z.add w).add e).AllEven := by
  rcases x with ⟨xa,xb,xc⟩
  rcases y with ⟨ya,yb,yc⟩
  rcases z with ⟨za,zb,zc⟩
  rcases w with ⟨wa,wb,wc⟩
  rcases e with ⟨ea,eb,ec⟩
  rcases h with ⟨⟨pa,hpa⟩,⟨pb,hpb⟩,⟨pc,hpc⟩⟩
  rcases hf with ⟨⟨qa,hqa⟩,⟨qb,hqb⟩,⟨qc,hqc⟩⟩
  refine ⟨⟨pa+ea-qa,?_⟩,⟨pb+eb-qb,?_⟩,⟨pc+ec-qc,?_⟩⟩ <;>
    simp only [Label.add] at * <;> omega

 def boundedCandidates (small : ℕ) (big c d : Label) : List Label :=
  (rawChannels small big).filter (fun e =>
    admissible (Label.constant small) big e && admissible c d e)

 theorem intersect_constant (small : ℕ) (big c d : Label) :
    intersect (Label.constant small) big c d=some (boundedCandidates small big c d) := by
  simp [intersect,channels,Label.constant,rawChannels,boundedCandidates,List.filter_filter,Bool.and_comm,← List.map_eq_flatMap,List.map_map,Function.comp_def]

 def enumerationGuards (small : ℕ) (big c d : Label) : List Label :=
  (rawChannels small big).flatMap fun e =>
    triangleGuards (Label.constant small) big e ++ triangleGuards c d e

 theorem enumerationGuards_nonnegative (small : ℕ) (big c d : Label) :
    ∀ l ∈ enumerationGuards small big c d, l.LexNonnegative := by
  intro l hl
  obtain ⟨e,he,hl⟩ := List.mem_flatMap.mp hl
  rcases List.mem_append.mp hl with hl | hl
  · exact triangleGuards_nonnegative _ _ _ l hl
  · exact triangleGuards_nonnegative _ _ _ l hl

 theorem boundedCandidates_mem (small : ℕ) (big c d : Label) (a b e : ℤ)
    (hb : 0≤big.evaluate a b) (hc : 0≤c.evaluate a b) (hd : 0≤d.evaluate a b)
    (hp : ((((Label.constant small).add big).add c).add d).AllEven)
    (hg : ∀ l ∈ enumerationGuards small big c d, 0≤l.evaluate a b) :
    e ∈ (boundedCandidates small big c d).map (fun l => l.evaluate a b) ↔
      IntegerAdmissible small (big.evaluate a b) e ∧
        IntegerAdmissible (c.evaluate a b) (d.evaluate a b) e := by
  have hguards (l : Label) (hl : l ∈ rawChannels small big) :
      (∀ k ∈ triangleGuards (Label.constant small) big l, 0≤k.evaluate a b) ∧
      (∀ k ∈ triangleGuards c d l, 0≤k.evaluate a b) := by
    constructor <;> intro k hk <;> apply hg k <;>
      apply List.mem_flatMap.mpr <;> refine ⟨l,hl,?_⟩
    · exact List.mem_append_left _ hk
    · exact List.mem_append_right _ hk
  have hadm (l : Label) (hl : l ∈ rawChannels small big) :
      (admissible (Label.constant small) big l=true ↔
        IntegerAdmissible small (big.evaluate a b) (l.evaluate a b)) ∧
      (admissible c d l=true ↔
        IntegerAdmissible (c.evaluate a b) (d.evaluate a b) (l.evaluate a b)) := by
    have hf := rawChannels_even small big l hl
    have hr := other_face_even (Label.constant small) big c d l hp hf
    exact ⟨by simpa only [Label.evaluate_constant] using
      admissible_at _ _ _ a b (by simp) hb hf (hguards l hl).1,
      admissible_at _ _ _ a b hc hd hr (hguards l hl).2⟩
  constructor
  · intro h
    obtain ⟨l,hl,rfl⟩ := List.mem_map.mp h
    obtain ⟨hraw,hpred⟩ := List.mem_filter.mp hl
    obtain ⟨hleft,hright⟩ := Bool.and_eq_true_iff.mp hpred
    exact ⟨(hadm l hraw).1.mp hleft,(hadm l hraw).2.mp hright⟩
  · rintro ⟨hleft,hright⟩
    obtain ⟨i,hi,hsi,he⟩ := admissible_raw_channel small (big.evaluate a b) e hleft
    let l := big.add (Label.constant (-(small:ℤ)+2*(i.toNat:ℤ)))
    have hl : l ∈ rawChannels small big := by
      apply List.mem_map.mpr
      refine ⟨i.toNat,List.mem_range.mpr ?_,rfl⟩
      omega
    have heval : l.evaluate a b=e := by
      simp only [l,Label.evaluate_add,Label.evaluate_constant,Int.toNat_of_nonneg hi]
      unfold channel at he
      omega
    apply List.mem_map.mpr
    refine ⟨l,List.mem_filter.mpr ⟨hl,?_⟩,heval⟩
    apply Bool.and_eq_true_iff.mpr
    exact ⟨(hadm l hl).1.mpr (heval ▸ hleft),(hadm l hl).2.mpr (heval ▸ hright)⟩

 theorem boundedCandidates_nodup (small : ℕ) (big c d : Label) (a b : ℤ) :
    ((boundedCandidates small big c d).map (fun l => l.evaluate a b)).Nodup := by
  have hraw : ((rawChannels small big).map (fun l => l.evaluate a b)).Nodup := by
    rw [rawChannels_eval]
    apply List.Nodup.map _ List.nodup_range
    intro i j hij
    simp only [channel] at hij
    omega
  exact hraw.sublist (List.Sublist.map _ List.filter_sublist)

 theorem boundedCandidates_native (small : ℕ) (big c d : Label) (a b : ℤ)
    (hb : 0≤big.evaluate a b) (hc : 0≤c.evaluate a b) (hd : 0≤d.evaluate a b)
    (hp : ((((Label.constant small).add big).add c).add d).AllEven)
    (hg : ∀ l ∈ enumerationGuards small big c d, 0≤l.evaluate a b) :
    ((boundedCandidates small big c d).map (fun l => AffineRacah.natAt l a b)).Perm
      (FuseLocal.integerCandidates small (AffineRacah.natAt big a b)
        (AffineRacah.natAt c a b) (AffineRacah.natAt d a b)) := by
  have hmem := boundedCandidates_mem small big c d a b
  have hh : ((boundedCandidates small big c d).map (fun l => l.evaluate a b)).Perm
      ((FuseLocal.integerCandidates small (AffineRacah.natAt big a b)
        (AffineRacah.natAt c a b) (AffineRacah.natAt d a b)).map (fun n : ℕ => (n:ℤ))) := by
    apply (List.perm_ext_iff_of_nodup (boundedCandidates_nodup small big c d a b)
      ((FuseLocal.integerCandidates_nodup _ _ _ _).map (fun _ _ h => by omega))).mpr
    intro e
    rw [hmem e hb hc hd hp hg]
    constructor
    · rintro ⟨hl,hr⟩
      have he : 0≤e := hl.2.2.1
      apply List.mem_map.mpr
      refine ⟨e.toNat,?_,by omega⟩
      rw [FuseLocal.mem_integerCandidates]
      constructor
      · apply (integerAdmissible_nat small _ _).mp
        simpa only [AffineRacah.natAt,Int.toNat_of_nonneg hb,Int.toNat_of_nonneg he] using hl
      · apply (integerAdmissible_nat _ _ _).mp
        simpa only [AffineRacah.natAt,Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd,
          Int.toNat_of_nonneg he] using hr
    · intro he
      obtain ⟨n,hn,rfl⟩ := List.mem_map.mp he
      obtain ⟨hl,hr⟩ := (FuseLocal.mem_integerCandidates _ _ _ _ _).mp hn
      constructor
      · have ht := (integerAdmissible_nat small _ _).mpr hl
        simpa only [AffineRacah.natAt,Int.toNat_of_nonneg hb] using ht
      · have ht := (integerAdmissible_nat _ _ _).mpr hr
        simpa only [AffineRacah.natAt,Int.toNat_of_nonneg hc,Int.toNat_of_nonneg hd] using ht
  have hout := hh.map Int.toNat
  simpa [List.map_map,Function.comp_def,Int.toNat_natCast, List.map_id_fun,
    AffineRacah.natAt] using hout

/-- The finite order guards are generated from the actual loop, so callers
need only supply static nonnegativity and parity of the four boundary labels. -/
theorem boundedCandidates_eventually (small : ℕ) (big c d : Label)
    (hb : big.LexNonnegative) (hc : c.LexNonnegative) (hd : d.LexNonnegative)
    (hp : ((((Label.constant small).add big).add c).add d).AllEven) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ A : ℤ, ∀ a ≥ A,
      ((geometry.candidates (Label.constant small) big c d).map
        (fun l => AffineRacah.natAt l a b)).Perm
      (FuseLocal.integerCandidates small (AffineRacah.natAt big a b)
        (AffineRacah.natAt c a b) (AffineRacah.natAt d a b)) := by
  let guards := big::c::d::enumerationGuards small big c d
  have hg : ∀ l ∈ guards, l.LexNonnegative := by
    intro l hl
    simp only [guards,List.mem_cons] at hl
    rcases hl with rfl | rfl | rfl | hl
    · exact hb
    · exact hc
    · exact hd
    · exact enumerationGuards_nonnegative small big c d l hl
  obtain ⟨B,hB⟩ := Label.finite_nonnegative_in_chamber guards.toFinset id
    (by simpa only [List.mem_toFinset,id_eq] using hg)
  refine ⟨B,fun b hb => ?_⟩
  obtain ⟨A,hA⟩ := hB b hb
  refine ⟨A,fun a ha => ?_⟩
  have hpoint : ∀ l ∈ guards, 0≤l.evaluate a b := by
    simpa only [List.mem_toFinset,id_eq] using hA a ha
  simp only [geometry,intersect_constant,Option.getD_some]
  exact boundedCandidates_native small big c d a b
    (hpoint big (by simp [guards])) (hpoint c (by simp [guards]))
    (hpoint d (by simp [guards])) hp
    (fun l hl => hpoint l (by simp [guards,hl]))

private theorem abs_neg (x : Label) : abs x.neg=abs x := by
  by_cases hp : le (Label.constant 0) x=true <;>
    by_cases hn : le (Label.constant 0) x.neg=true
  · have ep := (le_iff _ _).mp hp
    have en := (le_iff _ _).mp hn
    rcases x with ⟨a,b,c⟩
    simp only [sub,Label.add,Label.neg,Label.constant,Label.LexNonnegative] at ep en
    have ha : a=0 := by omega
    have hb : b=0 := by omega
    have hc : c=0 := by omega
    subst a; subst b; subst c
    rfl
  · simp only [abs,hn,hp,if_true]
    cases x
    simp [Label.neg]
  · simp [abs,hp,hn]
  · have ep : ¬(sub x (Label.constant 0)).LexNonnegative := by simpa only [← le_iff] using hp
    have en : ¬(sub x.neg (Label.constant 0)).LexNonnegative := by simpa only [← le_iff] using hn
    rcases x with ⟨a,b,c⟩
    simp only [sub,Label.add,Label.neg,Label.constant,Label.LexNonnegative] at ep en
    omega

theorem admissible_comm (x y z : Label) : admissible x y z=admissible y x z := by
  have hs : sub y x=(sub x y).neg := by cases x; cases y; dsimp [sub,Label.add,Label.neg]; congr 1 <;> omega
  simp only [admissible,hs,abs_neg,Label.AllEven,Label.add,add_comm]

private theorem nativeCandidates_swap (x y z w : ℕ) :
    (FuseLocal.integerCandidates x y z w).Perm (FuseLocal.integerCandidates y x z w) := by
  apply (List.perm_ext_iff_of_nodup (FuseLocal.integerCandidates_nodup _ _ _ _)
    (FuseLocal.integerCandidates_nodup _ _ _ _)).mpr
  intro e
  simp only [FuseLocal.mem_integerCandidates,TLC.TLCat.Adm]
  omega

private theorem nativeCandidates_pairSwap (x y z w : ℕ) :
    (FuseLocal.integerCandidates x y z w).Perm (FuseLocal.integerCandidates z w x y) := by
  apply (List.perm_ext_iff_of_nodup (FuseLocal.integerCandidates_nodup _ _ _ _)
    (FuseLocal.integerCandidates_nodup _ _ _ _)).mpr
  intro e
  simp only [FuseLocal.mem_integerCandidates,and_comm]

theorem intersect_right_constant (small : ℕ) (big c d : Label)
    (hn : ¬(big.a=0 ∧ big.b=0)) :
    intersect big (Label.constant small) c d=some (boundedCandidates small big c d) := by
  simp [intersect,channels,Label.constant,hn,boundedCandidates,rawChannels,
    List.filter_filter,admissible_comm,Bool.and_comm,
    ← List.map_eq_flatMap,List.map_map,Function.comp_def]

theorem intersect_fallback (x y z w : Label) (h : channels x y=none) :
    intersect x y z w=intersect z w x y := by
  unfold intersect
  rw [h]
  cases channels z w <;> rfl

/-- Each actual source call chooses a constant leg. Successful calls with
nonnegative colors and compatible parity enumerate exactly the native set
in one automatically derived chamber, whichever leg supplied the bound. -/
theorem intersect_eventually (x y z w : Label) (result : List Label)
    (accepted : intersect x y z w=some result)
    (hx : x.LexNonnegative) (hy : y.LexNonnegative)
    (hz : z.LexNonnegative) (hw : w.LexNonnegative)
    (hp : (((x.add y).add z).add w).AllEven) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ A : ℤ, ∀ a ≥ A,
      (result.map (fun l => AffineRacah.natAt l a b)).Perm
        (FuseLocal.integerCandidates (AffineRacah.natAt x a b) (AffineRacah.natAt y a b)
          (AffineRacah.natAt z a b) (AffineRacah.natAt w a b)) := by
  have left (x y z w : Label) (result : List Label)
      (accepted : intersect x y z w=some result)
      (hx : x.LexNonnegative) (hy : y.LexNonnegative)
      (hz : z.LexNonnegative) (hw : w.LexNonnegative)
      (hp : (((x.add y).add z).add w).AllEven)
      (hc : (x.a=0 ∧ x.b=0) ∨ (y.a=0 ∧ y.b=0)) :
      ∃ B : ℤ, ∀ b ≥ B, ∃ A : ℤ, ∀ a ≥ A,
        (result.map (fun l => AffineRacah.natAt l a b)).Perm
          (FuseLocal.integerCandidates (AffineRacah.natAt x a b) (AffineRacah.natAt y a b)
            (AffineRacah.natAt z a b) (AffineRacah.natAt w a b)) := by
    by_cases hxc : x.a=0 ∧ x.b=0
    · have hn : 0≤x.c := by simpa [Label.LexNonnegative,hxc.1,hxc.2] using hx
      have he : x=Label.constant x.c.toNat := by cases x; simp_all [Label.constant]
      obtain ⟨k,hk⟩ : ∃ k : ℕ, x=Label.constant k := ⟨x.c.toNat,he⟩
      subst x
      rw [intersect_constant,Option.some.injEq] at accepted
      subst result
      simpa only [geometry,intersect_constant,Option.getD_some,AffineRacah.natAt,Label.evaluate_constant,Int.toNat_natCast] using
        boundedCandidates_eventually _ y z w hy hz hw hp
    · have hyc := hc.resolve_left hxc
      have hn : 0≤y.c := by simpa [Label.LexNonnegative,hyc.1,hyc.2] using hy
      have he : y=Label.constant y.c.toNat := by cases y; simp_all [Label.constant]
      obtain ⟨k,hk⟩ : ∃ k : ℕ, y=Label.constant k := ⟨y.c.toNat,he⟩
      subst y
      rw [intersect_right_constant _ _ _ _ hxc,Option.some.injEq] at accepted
      subst result
      have hp' : ((((Label.constant k).add x).add z).add w).AllEven := by
        simpa only [Label.AllEven,Label.add,add_comm,add_left_comm,add_assoc] using hp
      obtain ⟨B,hB⟩ := boundedCandidates_eventually _ x z w hx hz hw hp'
      refine ⟨B,fun b hb => ?_⟩
      obtain ⟨A,hA⟩ := hB b hb
      refine ⟨A,fun a ha => ?_⟩
      simpa only [geometry,intersect_constant,Option.getD_some,AffineRacah.natAt,Label.evaluate_constant,Int.toNat_natCast] using
        (hA a ha).trans (nativeCandidates_swap _ _ _ _)
  by_cases hc : (x.a=0 ∧ x.b=0) ∨ (y.a=0 ∧ y.b=0)
  · exact left x y z w result accepted hx hy hz hw hp hc
  · have hn : channels x y=none := by simp [channels,not_or.mp hc]
    have hs := intersect_fallback x y z w hn
    rw [hs] at accepted
    have hd : (z.a=0 ∧ z.b=0) ∨ (w.a=0 ∧ w.b=0) := by
      by_contra h
      have hznone : channels z w=none := by simp [channels,not_or.mp h]
      simp only [intersect,hznone,hn,Option.map_none] at accepted
      cases accepted
    have hp' : (((z.add w).add x).add y).AllEven := by
      simpa only [Label.AllEven,Label.add,add_comm,add_left_comm,add_assoc] using hp
    obtain ⟨B,hB⟩ := left z w x y result accepted hz hw hx hy hp' hd
    refine ⟨B,fun b hb => ?_⟩
    obtain ⟨A,hA⟩ := hB b hb
    exact ⟨A,fun a ha => (hA a ha).trans (nativeCandidates_pairSwap _ _ _ _)⟩

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.boundedCandidates_native

#print axioms JonesRec.SkeinUV.Producer.Affine.intersect_eventually
