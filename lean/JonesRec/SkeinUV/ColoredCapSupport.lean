import JonesRec.SkeinUV.ProducerCable

namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC
noncomputable section
variable {K : Type*} [Field K]

/-- Deleting an arbitrary equal-color pair preserves the full fusion path,
including both cap positions and the empty tensor unit. -/
theorem colored_cap_rows_preserve (A : K) (root : ℕ) (left right : List ℕ) (a : ℕ)
    (ns dest : List ℕ) (coef : K) (hv : Valid root (left++a::a::right) ns)
    (hd : (dest,coef) ∈ rows A (left++a::a::right) ns (.cap left.length)) :
    Valid root (left++right) dest := by
  cases left with
  | nil =>
    cases hv with
    | cons path =>
      cases path with
      | @cons _ _ i _ _ after hi ht =>
        by_cases hz : i=0
        · subst i
          simp [rows] at hd
          rcases hd with ⟨rfl,hcoef⟩
          cases right with
          | nil => cases ht; exact .empty
          | cons c cs =>
            cases ht with
            | @cons _ _ j _ _ rest hj tail =>
              have hjc : j=c := by dsimp [TLCat.Adm] at hj; omega
              subst j
              exact .cons tail
        · simp [rows,hz] at hd
  | cons first pre =>
    obtain ⟨before,after,x,i,y,he,hpre,ha,hb,ht⟩ := pair_cut hv
    subst ns
    have hlen : before.length=pre.length := hpre.length.symm
    have hprev : (if 1<pre.length+1 then
        (before++i::y::after).getD (pre.length+1-2) 0 else first)=x := by
      have h := previous_at first (pre.zip before) (i::y::after)
      simpa only [List.length_zip,hpre.length,Nat.min_self,hpre.zip_snd,hpre.zip_finish] using h
    have hr : rows A (first::(pre++a::a::right)) (before++i::y::after) (.cap (pre.length+1))=
        if y=x then [(before++after,Engine.recouple A x a i a x 0*Engine.loop A a)] else [] := by
      simp only [rows,List.length_cons,show pre.length+1≠0 by omega,if_false,
        List.headD_cons,hprev]
      have hdrop : before.drop (pre.length+1+1)=[] := List.drop_eq_nil_of_le (by omega)
      simp [hlen,List.drop_append,hdrop,show pre.length+1+1-pre.length=2 by omega]
    simp only [List.length_cons,List.cons_append] at hd ⊢
    rw [hr] at hd
    by_cases hxy : y=x
    · subst y
      simp at hd
      rcases hd with ⟨rfl,hcoef⟩
      exact .cons (hpre.append ht)
    · simp [hxy] at hd

end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.colored_cap_rows_preserve

namespace JonesRec.SkeinUV.Morse.Cable
open JonesRec.SkeinUV.Serial
noncomputable section
variable {K : Type*} [Field K]

theorem action_preserves (A : K) (root : ℕ) (a : Action) (f : List ℕ →₀ K)
    (h : AdmissibleFrontier root a.input f) :
    AdmissibleFrontier root a.output (Serial.step A a.input a.event f) := by
  cases a with
  | ordinary a => exact Serial.action_preserves A root a f h
  | cap left color right =>
    change Serial.step A (left++color::color::right) (.cap left.length) f ∈
      Finsupp.supported K K {ns | Valid root (left++right) ns}
    rw [Serial.step,Frontier.step,Finsupp.linearCombination_apply]
    apply Submodule.sum_mem
    intro ns hns
    apply Submodule.smul_mem
    intro dest hd
    obtain ⟨coef,hc⟩ := FuseLocal.collect_support _ _ hd
    exact colored_cap_rows_preserve A root left right color ns dest coef (h ns hns) hc

/-- Support preservation is automatic for all accepted cable programs,
including arbitrary-color caps; no trace or support certificate is supplied. -/
theorem run_preserves (A : K) (root : ℕ) {before after : List ℕ} {events : List Event}
    (p : Program before events after) (f : List ℕ →₀ K)
    (h : AdmissibleFrontier root before f) :
    AdmissibleFrontier root after (run A p f) := by
  induction p generalizing f with
  | nil => exact h
  | cons st accepted tail ih =>
    apply ih
    have hp := action_preserves A root st.action f
    simpa only [Step.after,st.input_eq,st.event_eq] using hp (by simpa only [st.input_eq] using h)

end
end JonesRec.SkeinUV.Morse.Cable
#print axioms JonesRec.SkeinUV.Morse.Cable.run_preserves
