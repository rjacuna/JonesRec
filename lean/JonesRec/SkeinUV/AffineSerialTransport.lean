import JonesRec.SkeinUV.AffineBoundaryBudget
import JonesRec.SkeinUV.ColourTransport

namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section
variable {K : Type*} [Field K]

/-- Specialization reflects equality on the finite, nonnegative set that is
actually compared. No global injectivity of affine evaluation is asserted. -/
theorem nat_separate_eventually (xs : List Label) (hn : ∀ x∈xs, x.LexNonnegative) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low,
      ∀ x∈xs, ∀ y∈xs, AffineRacah.natAt x av bv=AffineRacah.natAt y av bv → x=y := by
  obtain ⟨B,hB⟩ := chamber_and _ _ (labels_separate_eventually xs)
    (Label.finite_nonnegative_in_chamber xs.toFinset id (by simpa using hn))
  refine ⟨B,fun bv hb => ?_⟩
  obtain ⟨low,hlow⟩ := hB bv hb
  refine ⟨low,fun av ha x hx y hy he => (hlow av ha).1 x hx y hy ?_⟩
  have hx' := (hlow av ha).2 x (by simpa using hx)
  have hy' := (hlow av ha).2 y (by simpa using hy)
  have hx0 : 0≤x.evaluate av bv := by simpa using hx'
  have hy0 : 0≤y.evaluate av bv := by simpa using hy'
  have he' := congrArg (fun n : ℕ => (n:ℤ)) he
  simpa only [AffineRacah.natAt,Int.toNat_of_nonneg hx0,Int.toNat_of_nonneg hy0] using he'

def lifted (av bv : ℤ) (t : Scalars ℕ K) : Scalars Label K :=
  Producer.liftScalars (fun l => AffineRacah.natAt l av bv) t

private theorem nat_zero (av bv : ℤ) : AffineRacah.natAt (Label.constant 0) av bv=0 := by
  simp [AffineRacah.natAt]
private theorem nat_one (av bv : ℤ) : AffineRacah.natAt (Label.constant 1) av bv=1 := by
  simp [AffineRacah.natAt]

/-- Complete cup-row transport; the finite channel bound and parity are
derived from the inserted fundamental cup. -/
theorem cup_rows_transport (p : ℕ) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (bound : p≤colors.length) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low, ∀ t : Scalars ℕ K,
      (integerPaths av bv (Producer.serialRows geometry (lifted av bv t) colors state (.cup p))).Perm
        (Producer.serialRows nativeGeometry t (colors.map (fun l => AffineRacah.natAt l av bv))
          (state.map (fun l => AffineRacah.natAt l av bv)) (.cup p)) := by
  induction p using Nat.strong_induction_on generalizing colors state with
  | h p ih =>
    cases p with
    | zero =>
      refine ⟨0,fun _ _ => ⟨0,fun _ _ _ => ?_⟩⟩
      cases colors <;> simp [Producer.serialRows,integerPaths,lifted,Producer.liftScalars,
        geometry,nativeGeometry,AffineRacah.natAt]
    | succ p =>
      cases p with
      | zero =>
        cases valid with
        | empty => simp at bound
        | @cons x z cs ns hx chain =>
          obtain ⟨result,he⟩ := intersect_exists x (Label.constant 1) x (Label.constant 1)
            (Or.inr (Or.inl (by simp [IsConstant,Label.constant])))
          have hp : (((x.add (Label.constant 1)).add x).add (Label.constant 1)).AllEven := by
            rcases x with ⟨a,b,c⟩
            refine ⟨⟨a,?_⟩,⟨b,?_⟩,⟨c+1,?_⟩⟩ <;> simp [Label.add,Label.constant] <;> omega
          obtain ⟨B,hB⟩ := intersect_eventually x (Label.constant 1) x (Label.constant 1) result he
            hx (by simp [Label.LexNonnegative,Label.constant]) hx
            (by simp [Label.LexNonnegative,Label.constant]) hp
          refine ⟨B,fun bv hb => ?_⟩
          obtain ⟨low,hlow⟩ := hB bv hb
          refine ⟨low,fun av ha t => ?_⟩
          have hperm := (hlow av ha).map (fun j =>
            (j::AffineRacah.natAt x av bv::state.map (fun l => AffineRacah.natAt l av bv),
              t.recouple 1 1 0 (AffineRacah.natAt x av bv) (AffineRacah.natAt x av bv) j))
          simpa [Producer.serialRows,integerPaths,lifted,Producer.liftScalars,geometry,nativeGeometry,
            he,AffineRacah.natAt,List.map_map,Function.comp_def] using hperm
      | succ p =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            have hv : Valid _ (i::cs) ns := .cons (admissible_nonnegative _ _ _ hac).2.2 rest
            obtain ⟨B,hB⟩ := ih (p+1) (by omega) hv (by
              simp only [List.length_cons] at bound ⊢; omega)
            refine ⟨B,fun bv hb => ?_⟩
            obtain ⟨low,hlow⟩ := hB bv hb
            refine ⟨low,fun av hbound t => ?_⟩
            have hp := (hlow av hbound t).map (fun row => (AffineRacah.natAt i av bv::row.1,row.2))
            simpa [Producer.rows_cup_deeper,integerPaths,List.map_map,Function.comp_def] using hp

theorem cap_rows_transport (p : ℕ) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (bound : p+1<colors.length) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low, ∀ t : Scalars ℕ K,
      (integerPaths av bv (Producer.serialRows geometry (lifted av bv t) colors state (.cap p))).Perm
        (Producer.serialRows nativeGeometry t (colors.map (fun l => AffineRacah.natAt l av bv))
          (state.map (fun l => AffineRacah.natAt l av bv)) (.cap p)) := by
  induction p using Nat.strong_induction_on generalizing colors state with
  | h p ih =>
    cases p with
    | zero =>
      cases valid with
      | empty => simp at bound
      | @cons a z cs ns ha chain =>
        cases chain with
        | nil => simp at bound
        | @cons _ c i _ cs ns hac rest =>
          have hn : ∀ l∈[i,Label.constant 0], l.LexNonnegative := by
            intro l hl
            simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
            rcases hl with rfl | rfl
            · exact (admissible_nonnegative _ _ _ hac).2.2
            · simp [Label.LexNonnegative,Label.constant]
          obtain ⟨B,hB⟩ := nat_separate_eventually [i,Label.constant 0] hn
          refine ⟨B,fun bv hb => ?_⟩
          obtain ⟨low,hlow⟩ := hB bv hb
          refine ⟨low,fun av hav t => ?_⟩
          have heq : AffineRacah.natAt i av bv=0 ↔ i=Label.constant 0 := by
            constructor
            · intro h
              exact hlow av hav i (by simp) (Label.constant 0) (by simp) (by simpa [nat_zero] using h)
            · rintro rfl
              exact nat_zero av bv
          simp [Producer.serialRows,integerPaths,lifted,Producer.liftScalars,geometry,
            nativeGeometry,AffineRacah.natAt,List.map_map,Function.comp_def,← heq] <;> split_ifs <;> simp
    | succ p =>
      cases p with
      | zero =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            cases rest with
            | nil => simp at bound
            | @cons _ d j _ cs ns hd tail =>
              have hn : ∀ l∈[j,a], l.LexNonnegative := by
                intro l hl
                simp only [List.mem_cons,List.not_mem_nil,or_false] at hl
                rcases hl with rfl | rfl
                · exact (admissible_nonnegative _ _ _ hd).2.2
                · exact ha
              obtain ⟨B,hB⟩ := nat_separate_eventually [j,a] hn
              refine ⟨B,fun bv hb => ?_⟩
              obtain ⟨low,hlow⟩ := hB bv hb
              refine ⟨low,fun av hav t => ?_⟩
              have heq : AffineRacah.natAt j av bv=AffineRacah.natAt a av bv ↔ j=a := by
                exact ⟨fun h => hlow av hav j (by simp) a (by simp) h,fun h => congrArg (fun l => AffineRacah.natAt l av bv) h⟩
              simp [Producer.serialRows,integerPaths,lifted,Producer.liftScalars,geometry,
                nativeGeometry,AffineRacah.natAt,List.map_map,Function.comp_def,← heq] <;> split_ifs <;> simp
      | succ p =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            have hv : Valid _ (i::cs) ns := .cons (admissible_nonnegative _ _ _ hac).2.2 rest
            obtain ⟨B,hB⟩ := ih (p+1) (by omega) hv (by
              simp only [List.length_cons] at bound ⊢; omega)
            refine ⟨B,fun bv hb => ?_⟩
            obtain ⟨low,hlow⟩ := hB bv hb
            refine ⟨low,fun av hav t => ?_⟩
            have hp := (hlow av hav t).map (fun row => (AffineRacah.natAt i av bv::row.1,row.2))
            simpa [Producer.rows_cap_deeper,integerPaths,List.map_map,Function.comp_def] using hp

theorem crossing_rows_transport (k : ℕ) (sign : Bool) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (bound : 1≤k ∧ k<colors.length)
    (budget : variableCount colors≤2) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low, ∀ t : Scalars ℕ K,
      (integerPaths av bv (Producer.serialRows geometry (lifted av bv t) colors state (.crossing k sign))).Perm
        (Producer.serialRows nativeGeometry t (colors.map (fun l => AffineRacah.natAt l av bv))
          (state.map (fun l => AffineRacah.natAt l av bv)) (.crossing k sign)) := by
  induction k using Nat.strong_induction_on generalizing colors state with
  | h k ih =>
    cases k with
    | zero => omega
    | succ k =>
      cases k with
      | zero =>
        cases valid with
        | empty => simp at bound
        | @cons a z cs ns ha chain =>
          cases chain with
          | nil => simp at bound
          | @cons _ c i _ cs ns hac rest =>
            exact ⟨0,fun _ _ => ⟨0,fun _ _ _ => by
              simp [Producer.serialRows,integerPaths,lifted,Producer.liftScalars]⟩⟩
      | succ k =>
        cases k with
        | zero =>
          cases valid with
          | empty => simp at bound
          | @cons a z cs ns ha chain =>
            cases chain with
            | nil => simp at bound
            | @cons _ c i _ cs ns hac rest =>
              cases rest with
              | nil => simp at bound
              | @cons _ d j _ cs ns hd tail =>
                obtain ⟨inside,hi,hin⟩ := recoupling_candidates_eventually a c i d j cs budget hac hd
                have hc := three_have_constant a c d cs budget
                obtain ⟨outside,ho⟩ := intersect_exists a d c j (by tauto)
                have hpar : (((a.add d).add c).add j).AllEven := by
                  simpa only [Label.AllEven,Label.add,add_comm,add_left_comm,add_assoc] using
                    recoupling_parity a c i d j hac hd
                have hnonneg1 := admissible_nonnegative a c i hac
                have hnonneg2 := admissible_nonnegative i d j hd
                have hout := intersect_eventually a d c j outside ho hnonneg1.1
                  hnonneg2.2.1 hnonneg1.2.1 hnonneg2.2.2 hpar
                obtain ⟨B,hB⟩ := chamber_and _ _ hin hout
                refine ⟨B,fun bv hb => ?_⟩
                obtain ⟨low,hlow⟩ := hB bv hb
                refine ⟨low,fun av hav t => ?_⟩
                have hinner := (hlow av hav).1
                have houter := (hlow av hav).2
                have hin' : (geometry.candidates c d a j).map (fun l => AffineRacah.natAt l av bv) |>.Perm
                    (nativeGeometry.candidates (AffineRacah.natAt c av bv) (AffineRacah.natAt d av bv)
                      (AffineRacah.natAt a av bv) (AffineRacah.natAt j av bv)) := by
                  simpa [geometry,hi,nativeGeometry] using hinner
                have hout' : (geometry.candidates a d c j).map (fun l => AffineRacah.natAt l av bv) |>.Perm
                    (nativeGeometry.candidates (AffineRacah.natAt a av bv) (AffineRacah.natAt d av bv)
                      (AffineRacah.natAt c av bv) (AffineRacah.natAt j av bv)) := by
                  simpa [geometry,ho,nativeGeometry] using houter
                exact Producer.crossing_two_transport geometry nativeGeometry
                  (fun l => AffineRacah.natAt l av bv) t a c d i j cs ns sign hin' hout'
        | succ k =>
          cases valid with
          | empty => simp at bound
          | @cons a z cs ns ha chain =>
            cases chain with
            | nil => simp at bound
            | @cons _ c i _ cs ns hac rest =>
              have hv : Valid _ (i::cs) ns := .cons (admissible_nonnegative _ _ _ hac).2.2 rest
              have hbudget := (compress_variableCount a c i cs hac).trans budget
              obtain ⟨B,hB⟩ := ih (k+2) (by omega) hv (by
                simp only [List.length_cons] at bound ⊢; omega) hbudget
              refine ⟨B,fun bv hb => ?_⟩
              obtain ⟨low,hlow⟩ := hB bv hb
              refine ⟨low,fun av hav t => ?_⟩
              have hp := (hlow av hav t).map (fun row => (AffineRacah.natAt i av bv::row.1,row.2))
              simpa [Producer.rows_crossing_deeper,integerPaths,List.map_map,Function.comp_def] using hp

/-- All branches of all admitted serial primitives, including both cap
positions and both crossing conventions, commute with specialization. -/
theorem serialRows_transport (e : Morse.Event) {colors state : List Label} {root : Label}
    (valid : Valid root colors state) (allowed : eventAllowed colors e=true)
    (budget : variableCount colors≤2) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low, ∀ t : Scalars ℕ K,
      (integerPaths av bv (Producer.serialRows geometry (lifted av bv t) colors state e)).Perm
        (Producer.serialRows nativeGeometry t (colors.map (fun l => AffineRacah.natAt l av bv))
          (state.map (fun l => AffineRacah.natAt l av bv)) e) := by
  cases e with
  | crossing k sign => exact crossing_rows_transport k sign valid (of_decide_eq_true allowed) budget
  | cup p => exact cup_rows_transport p valid (of_decide_eq_true allowed)
  | cap p => exact cap_rows_transport p valid (of_decide_eq_true allowed).1
  | block p n => simp [eventAllowed] at allowed

private theorem destinations_valid (e : Morse.Event) {colors state : List Label} {root : Label}
    (hv : Valid root colors state) (ha : eventAllowed colors e=true)
    (dest : List Label) (hd : dest∈destinations colors state e) :
    Valid root (Producer.nextColors geometry colors e) dest := by
  cases e with
  | crossing k sign => exact crossing_preserves k sign hv (of_decide_eq_true ha) hd
  | cup p => exact cup_preserves p hv (of_decide_eq_true ha) hd
  | cap p => exact cap_preserves p hv (of_decide_eq_true ha).1 hd
  | block p n => simp [eventAllowed] at ha

/-- The complete serial interpreter commutes with colour specialization.
The finite key set controls only which equalities and channel calls are
needed. It is expanded from the actual destinations at every event; it is
not a truncated support search. Bounds are uniform in the coefficients. -/
theorem serial_transport (events : List Morse.Event) {colors finish : List Label}
    {root : Label} (keys : List (List Label))
    (accepted : boundary colors events=some finish)
    (valid : ∀ state∈keys, Valid root colors state)
    (budget : variableCount colors≤2) :
    ∃ B : ℤ, ∀ bv≥B, ∃ low : ℤ, ∀ av≥low, ∀ t : Scalars ℕ K,
      ∀ paths : Paths Label K, (∀ row∈paths, row.1∈keys) →
        (Producer.serial nativeGeometry t (colors.map (fun l => AffineRacah.natAt l av bv)) events
          (integerPaths av bv paths)).1=finish.map (fun l => AffineRacah.natAt l av bv) ∧
        (integerPaths av bv (Producer.serial geometry (lifted av bv t) colors events paths).2).Perm
          (Producer.serial nativeGeometry t (colors.map (fun l => AffineRacah.natAt l av bv)) events
            (integerPaths av bv paths)).2 := by
  induction events generalizing colors keys with
  | nil =>
    simp only [boundary,Option.some.injEq] at accepted
    subst finish
    exact ⟨0,fun _ _ => ⟨0,fun _ _ _ _ _ => ⟨rfl,.refl _⟩⟩⟩
  | cons e es ih =>
    change (if eventAllowed colors e then boundary (Producer.nextColors geometry colors e) es
      else none)=some finish at accepted
    by_cases ha : eventAllowed colors e=true
    · rw [if_pos ha] at accepted
      let nextKeys := keys.flatMap (fun state => destinations colors state e)
      have hvalid : ∀ state∈nextKeys, Valid root (Producer.nextColors geometry colors e) state := by
        intro state hs
        obtain ⟨old,ho,hd⟩ := List.mem_flatMap.mp hs
        exact destinations_valid e (valid old ho) ha state hd
      have hbudget := (nextColors_budget colors e ha).trans budget
      obtain ⟨B,hB⟩ := chamber_and _ _
        (chamber_forall_list keys _ (fun state hs => serialRows_transport (K := K) e (valid state hs) ha budget))
        (ih nextKeys accepted hvalid hbudget)
      refine ⟨B,fun bv hb => ?_⟩
      obtain ⟨low,hlow⟩ := hB bv hb
      refine ⟨low,fun av hav t paths hpaths => ?_⟩
      let expanded := Producer.expand (fun state => Producer.serialRows geometry (lifted av bv t) colors state e) paths
      have hkeys : ∀ row∈expanded, row.1∈nextKeys := by
        intro row hr
        obtain ⟨old,ho,dest,hd,he⟩ := (by
          simpa only [expanded,Producer.expand,List.mem_flatMap,List.mem_map] using hr)
        cases he
        apply List.mem_flatMap.mpr
        refine ⟨old.1,hpaths old ho,?_⟩
        rw [← serialRows_destinations (lifted av bv t)]
        exact List.mem_map.mpr ⟨dest,hd,rfl⟩
      have hrow := (hlow av hav).1
      have he : (integerPaths av bv expanded).Perm
          (Producer.expand (fun state => Producer.serialRows nativeGeometry t
            (colors.map (fun l => AffineRacah.natAt l av bv)) state e) (integerPaths av bv paths)) := by
        apply Producer.expand_colour
        intro row hr
        exact hrow row.1 (hpaths row hr) t
      have hstep := Producer.nextColors_colour geometry nativeGeometry
        (fun l => AffineRacah.natAt l av bv) (nat_zero av bv) (nat_one av bv) colors e
      obtain ⟨hbnd,hresult⟩ := (hlow av hav).2 t expanded hkeys
      have hperm := Producer.serial_permutation nativeGeometry t
        ((Producer.nextColors geometry colors e).map (fun l => AffineRacah.natAt l av bv)) es he
      simp only [Producer.serial,← hstep]
      exact ⟨hperm.1.symm.trans hbnd,hresult.trans hperm.2⟩
    · simp [ha] at accepted

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.cup_rows_transport

#print axioms JonesRec.SkeinUV.Producer.Affine.serialRows_transport

#print axioms JonesRec.SkeinUV.Producer.Affine.serial_transport
