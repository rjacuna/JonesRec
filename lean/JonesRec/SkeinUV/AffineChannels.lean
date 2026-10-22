import JonesRec.SkeinUV.ProducerAffine
import JonesRec.SkeinUV.Channels

/-! Specialization of the actual affine channel enumerator. Order guards are
finite affine inequalities, not assumed channel-set equalities. -/
namespace JonesRec.SkeinUV.Producer.Affine
noncomputable section

 theorem le_iff (x y : Label) : le x y=true ↔ (sub y x).LexNonnegative := by
  rcases x with ⟨xa,xb,xc⟩
  rcases y with ⟨ya,yb,yc⟩
  by_cases ha : xa=ya <;> by_cases hb : xb=yb <;>
    simp [le,sub,Label.add,Label.neg,Label.LexNonnegative,ha,hb] <;> omega

/-- One oriented affine inequality suffices to preserve one comparison. -/
def orderGuard (x y : Label) : Label :=
  if le x y then sub y x else (sub x y).add (Label.constant (-1))

theorem orderGuard_nonnegative (x y : Label) : (orderGuard x y).LexNonnegative := by
  by_cases h : le x y=true
  · simpa [orderGuard,h] using (le_iff x y).mp h
  · have hn : ¬(sub y x).LexNonnegative := by simpa only [← le_iff] using h
    rcases x with ⟨xa,xb,xc⟩
    rcases y with ⟨ya,yb,yc⟩
    simp only [sub,Label.add,Label.neg,Label.LexNonnegative] at hn
    simp [orderGuard,h,sub,Label.add,Label.neg,Label.constant,Label.LexNonnegative]
    omega

theorem orderGuard_at (x y : Label) (a b : ℤ)
    (h : 0≤(orderGuard x y).evaluate a b) :
    le x y=true ↔ x.evaluate a b≤y.evaluate a b := by
  by_cases hc : le x y=true
  · simpa [orderGuard,hc,sub,Label.evaluate_add,Label.evaluate_neg] using h
  · simp only [orderGuard,hc,Bool.false_eq_true,if_false,Label.evaluate_add,
      Label.evaluate_constant,sub,Label.evaluate_neg] at h
    constructor
    · exact False.elim ∘ hc
    · intro he; omega

/-- The three comparisons made by the runtime's absolute-value test. -/
def triangleGuards (x y z : Label) : List Label :=
  [orderGuard (Label.constant 0) (sub x y),
   orderGuard (abs (sub x y)) z,orderGuard z (x.add y)]

theorem triangleGuards_nonnegative (x y z : Label) :
    ∀ l ∈ triangleGuards x y z, l.LexNonnegative := by
  intro l hl
  simp only [triangleGuards,List.mem_cons,List.not_mem_nil,or_false] at hl
  rcases hl with rfl | rfl | rfl <;> exact orderGuard_nonnegative _ _

theorem abs_at (x : Label) (a b : ℤ)
    (h : 0≤(orderGuard (Label.constant 0) x).evaluate a b) :
    (abs x).evaluate a b=|x.evaluate a b| := by
  have he := orderGuard_at (Label.constant 0) x a b h
  simp only [Label.evaluate_constant] at he
  by_cases hc : le (Label.constant 0) x=true
  · simp [abs,hc,abs_of_nonneg (he.mp hc)]
  · have hn0 : ¬0≤x.evaluate a b := fun hp => hc (he.mpr hp)
    have hn : x.evaluate a b<0 := by omega
    simp [abs,hc,Label.evaluate_neg,abs_of_neg hn]

theorem admissible_at (x y z : Label) (a b : ℤ)
    (hx : 0≤x.evaluate a b) (hy : 0≤y.evaluate a b)
    (hp : ((x.add y).add z).AllEven)
    (hg : ∀ l ∈ triangleGuards x y z, 0≤l.evaluate a b) :
    admissible x y z=true ↔
      IntegerAdmissible (x.evaluate a b) (y.evaluate a b) (z.evaluate a b) := by
  have habs := abs_at (sub x y) a b (hg _ (by simp [triangleGuards]))
  have hlo := orderGuard_at (abs (sub x y)) z a b (hg _ (by simp [triangleGuards]))
  have hhi := orderGuard_at z (x.add y) a b (hg _ (by simp [triangleGuards]))
  have heven := Label.allEven_evaluate ((x.add y).add z) hp a b
  simp only [Label.evaluate_add] at heven
  rw [show (sub x y).evaluate a b = x.evaluate a b-y.evaluate a b by
    simp [sub,sub_eq_add_neg]] at habs
  rw [habs] at hlo
  simp only [Label.evaluate_add] at hhi
  simp only [admissible,Bool.and_eq_true,decide_eq_true_eq,hp,true_and,hlo,hhi]
  unfold IntegerAdmissible
  constructor
  · rintro ⟨hl,hh⟩
    exact ⟨hx,hy,(abs_nonneg _).trans hl,hl,hh,heven⟩
  · exact fun h => ⟨h.2.2.2.1,h.2.2.2.2.1⟩

/-- Completeness of the raw interval does not require big ≥ small: the
admissibility filter removes its negative and too-small terms. -/
theorem admissible_raw_channel (small big c : ℤ)
    (h : IntegerAdmissible small big c) :
    ∃ i : ℤ, 0 ≤ i ∧ i ≤ small ∧ c = channel small big i := by
  rcases h with ⟨hs,hb,hc,habs,hupper,k,hk⟩
  have hlower := (abs_le.mp habs).1
  refine ⟨k-big,by omega,by omega,?_⟩
  unfold channel
  omega

theorem integerAdmissible_nat (a b c : ℕ) :
    IntegerAdmissible (a:ℤ) b c ↔ TLC.TLCat.Adm a b c := by
  simp only [IntegerAdmissible,TLC.TLCat.Adm,abs_le,Int.even_iff]
  omega

/-- Source loop indices, before either triangle is filtered. -/
def rawChannels (small : ℕ) (big : Label) : List Label :=
  (List.range (small+1)).map fun (i : ℕ) => big.add (Label.constant (-(small:ℤ)+2*(i:ℤ)))

theorem rawChannels_eval (small : ℕ) (big : Label) (a b : ℤ) :
    (rawChannels small big).map (fun l => l.evaluate a b)=
      (List.range (small+1)).map (fun (i : ℕ) => channel small (big.evaluate a b) (i:ℤ)) := by
  simp only [rawChannels,List.map_map,Function.comp_def]
  apply List.map_congr_left
  intro i hi
  simp [Label.evaluate_add,channel]
  <;> ring

 theorem rawChannels_even (small : ℕ) (big : Label) (l : Label)
    (h : l ∈ rawChannels small big) :
    (((Label.constant small).add big).add l).AllEven := by
  obtain ⟨i,hi,rfl⟩ := List.mem_map.mp h
  rcases big with ⟨x,y,z⟩
  refine ⟨⟨x,?_⟩,⟨y,?_⟩,⟨z+i,?_⟩⟩ <;>
    simp [Label.add,Label.constant] <;> omega

end
end JonesRec.SkeinUV.Producer.Affine
#print axioms JonesRec.SkeinUV.Producer.Affine.admissible_at
#print axioms JonesRec.SkeinUV.Producer.Affine.admissible_raw_channel
