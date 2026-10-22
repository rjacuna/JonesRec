import JonesRec.SkeinUV.RelativeAmbient

/-! The independent y-copies occupy one fixed interior set for every finite
count. These are the literal rational coordinates of basis_geometry.py. -/
namespace JonesRec.SkeinUV.SlideBasis
open Projection
noncomputable section

abbrev Point := ℝ × ℝ × ℝ

def offset (i : ℕ) : ℝ := (i:ℝ)/(1000+16*(i:ℝ))

theorem offset_bounds (i : ℕ) : 0≤offset i ∧ offset i<1/16 := by
  have hi : 0≤(i:ℝ) := Nat.cast_nonneg i
  have hd : 0<1000+16*(i:ℝ) := by positivity
  constructor
  · exact div_nonneg hi hd.le
  · unfold offset
    apply (div_lt_iff₀ hd).mpr
    linarith

theorem offset_strict {i j : ℕ} (h : i<j) : offset i<offset j := by
  have hi : 0≤(i:ℝ) := Nat.cast_nonneg i
  have hj : 0≤(j:ℝ) := Nat.cast_nonneg j
  have hij : (i:ℝ)<j := by exact_mod_cast h
  unfold offset
  apply (div_lt_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith

def vertex (i : ℕ) (k : Fin 4) : Point :=
  if k.val=0 then (1/4-offset i,1/4-offset i,1/2)
  else if k.val=1 then (23/4+offset i,1/4-offset i,1/2)
  else if k.val=2 then (23/4+offset i,7/4+offset i,1/2)
  else (1/4-offset i,7/4+offset i,1/2)

def next (k : Fin 4) : Fin 4 := ⟨(k.val+1)%4,Nat.mod_lt _ (by norm_num)⟩

def point (i : ℕ) (k : Fin 4) (t : ℝ) : Point :=
  let a := vertex i k
  let b := vertex i (next k)
  ((1-t)*a.1+t*b.1,(1-t)*a.2.1+t*b.2.1,(1-t)*a.2.2+t*b.2.2)

/-- This fixed set contains every basis copy, independently of its index. -/
def fixed : Set Point := {p | 1/8≤p.1 ∧ p.1≤47/8 ∧
  1/8≤p.2.1 ∧ p.2.1≤15/8 ∧ p.2.2=1/2}

theorem convex_bounds (lo hi a b t : ℝ)
    (ha : lo≤a ∧ a≤hi) (hb : lo≤b ∧ b≤hi) (ht : 0≤t ∧ t≤1) :
    lo≤(1-t)*a+t*b ∧ (1-t)*a+t*b≤hi := by
  constructor
  · nlinarith [mul_nonneg (show 0≤1-t by linarith [ht.2]) (sub_nonneg.mpr ha.1),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.1)]
  · nlinarith [mul_nonneg (show 0≤1-t by linarith [ht.2]) (sub_nonneg.mpr ha.2),
      mul_nonneg ht.1 (sub_nonneg.mpr hb.2)]

theorem vertex_bounds (i : ℕ) (k : Fin 4) :
    3/16≤(vertex i k).1 ∧ (vertex i k).1≤93/16 ∧
    3/16≤(vertex i k).2.1 ∧ (vertex i k).2.1≤29/16 ∧ (vertex i k).2.2=1/2 := by
  have ho := offset_bounds i
  fin_cases k <;> norm_num [vertex] <;> repeat' constructor
  all_goals linarith [ho.1,ho.2]

theorem point_bounds (i : ℕ) (k : Fin 4) (t : ℝ) (ht : 0≤t ∧ t≤1) :
    3/16≤(point i k t).1 ∧ (point i k t).1≤93/16 ∧
    3/16≤(point i k t).2.1 ∧ (point i k t).2.1≤29/16 ∧ (point i k t).2.2=1/2 := by
  have ha := vertex_bounds i k
  have hb := vertex_bounds i (next k)
  have hx := convex_bounds _ _ _ _ t ⟨ha.1,ha.2.1⟩ ⟨hb.1,hb.2.1⟩ ht
  have hy := convex_bounds _ _ _ _ t ⟨ha.2.2.1,ha.2.2.2.1⟩ ⟨hb.2.2.1,hb.2.2.2.1⟩ ht
  exact ⟨hx.1,hx.2,hy.1,hy.2,by simp [point,ha.2.2.2.2,hb.2.2.2.2];ring⟩

theorem point_fixed (i : ℕ) (k : Fin 4) (t : ℝ) (ht : 0≤t ∧ t≤1) :
    point i k t∈fixed := by
  have h := point_bounds i k t ht
  exact ⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2.1],
    by linarith [h.2.2.2.1],h.2.2.2.2⟩

/-- The actual small horizontal generic perturbations remain in the same
fixed set; this margin does not decrease with the number of basis copies. -/
theorem perturbed_point_fixed (i : ℕ) (k : Fin 4) (t dx dy : ℝ)
    (ht : 0≤t ∧ t≤1) (hx : |dx|≤1/32) (hy : |dy|≤1/32) :
    ((point i k t).1+dx,(point i k t).2.1+dy,(point i k t).2.2)∈fixed := by
  have h := point_bounds i k t ht
  obtain ⟨hx0,hx1⟩ := abs_le.mp hx
  obtain ⟨hy0,hy1⟩ := abs_le.mp hy
  exact ⟨by linarith [h.1],by linarith [h.2.1],by linarith [h.2.2.1],
    by linarith [h.2.2.2.1],h.2.2.2.2⟩

def copy (i : ℕ) : Set Point := {p | ∃ k t, 0≤t ∧ t≤1 ∧ point i k t=p}

def copies (count : ℕ) : Set Point := {p | ∃ i<count, p∈copy i}

theorem copies_subset_fixed (count : ℕ) : copies count⊆fixed := by
  rintro p ⟨i,_,k,t,h0,h1,rfl⟩
  exact point_fixed i k t ⟨h0,h1⟩

/-- A single relative slide supplies every independently placed basis link.
No multiplication operation on the quotient skein module is assumed. -/
theorem relative_all_copies {left right : Set Point}
    (slide : AmbientRel fixed left right) (count : ℕ) :
    AmbientRel fixed (left∪copies count) (right∪copies count) :=
  slide.union_right (copies_subset_fixed count)

end
end JonesRec.SkeinUV.SlideBasis
#print axioms JonesRec.SkeinUV.SlideBasis.copies_subset_fixed
#print axioms JonesRec.SkeinUV.SlideBasis.relative_all_copies
