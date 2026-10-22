import JonesRec.SkeinUV.PeripheralHelix

/-! The actual four-vertex meridional polygon, parametrized by turns.
All integer translates are handled, including negative turns. -/
namespace JonesRec.SkeinUV.PeripheralSquare
open PeripheralTorus PeripheralHelix
noncomputable section

def axis (j : ℤ) : ℝ × ℝ :=
  if j%4=0 then (1,0) else if j%4=1 then (0,1)
  else if j%4=2 then (-1,0) else (0,-1)

def quarter (j : ℤ) (u : ℝ) : ℝ × ℝ :=
  ((1-u)*(axis j).1+u*(axis (j+1)).1,
   (1-u)*(axis j).2+u*(axis (j+1)).2)

def diamond (x : ℝ) : ℝ × ℝ :=
  if x≤1 then (1-x,x) else if x≤2 then (1-x,2-x)
  else if x≤3 then (x-3,2-x) else (x-3,x-4)

theorem diamond_continuous : Continuous diamond := by
  unfold diamond
  refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
  · refine Continuous.if_le (by fun_prop) ?_ continuous_id continuous_const ?_
    · refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const ?_
      intro x hx
      simp only [hx]
      norm_num
    · intro x hx
      simp only [hx]
      norm_num
  · intro x hx
    simp only [hx]
    norm_num

def square : C(Circle,ℝ × ℝ) where
  toFun := AddCircle.liftIco 1 0 (fun x => diamond (4*x))
  continuous_toFun := AddCircle.liftIco_zero_continuous
    (by norm_num [diamond])
    (diamond_continuous.comp (by fun_prop)).continuousOn

theorem square_at (x : ℝ) (hx : x∈Set.Ico (0:ℝ) 1) :
    square (x:Circle)=diamond (4*x) := by
  exact AddCircle.liftIco_zero_coe_apply (f:=fun x => diamond (4*x)) hx

theorem axis_mod (j : ℤ) : axis (j%4)=axis j := by simp [axis]

theorem quarter_mod (j : ℤ) (u : ℝ) : quarter (j%4) u=quarter j u := by
  simp [quarter,axis,Int.add_emod]

theorem quarter_diamond (r : Fin 4) (u : ℝ) (hu : 0≤u ∧ u<1) :
    diamond ((r:ℕ)+u)=quarter (r:ℕ) u := by
  fin_cases r
  · simp [diamond,quarter,axis,show u≤1 by linarith [hu.2]]
  · by_cases hz : u=0
    · subst u; norm_num [diamond,quarter,axis]
    · have hp : 0<u := lt_of_le_of_ne hu.1 (Ne.symm hz)
      simp [diamond,quarter,axis,show ¬(1:ℝ)+u≤1 by linarith [hu.1],
        show (1:ℝ)+u≤2 by linarith [hu.2]]
      ring
  · by_cases hz : u=0
    · subst u; norm_num [diamond,quarter,axis]
    · have hp : 0<u := lt_of_le_of_ne hu.1 (Ne.symm hz)
      simp [diamond,quarter,axis,show ¬(2:ℝ)+u≤1 by linarith [hu.1],
        show ¬(2:ℝ)+u≤2 by linarith [hu.1],show (2:ℝ)+u≤3 by linarith [hu.2]]
      ring
  · by_cases hz : u=0
    · subst u; norm_num [diamond,quarter,axis]
    · have hp : 0<u := lt_of_le_of_ne hu.1 (Ne.symm hz)
      simp [diamond,quarter,axis,show ¬(3:ℝ)+u≤1 by linarith [hu.1],
        show ¬(3:ℝ)+u≤2 by linarith [hu.1],show ¬(3:ℝ)+u≤3 by linarith [hu.1]]
      ring

theorem coe_int_zero (q : ℤ) : ((q:ℝ):Circle)=0 := by
  have h : (q:ℝ)=q • (1:ℝ) := by simp
  rw [h,AddCircle.coe_zsmul]
  simp [AddCircle.coe_period]

/-- Every edge of every positive or negative turn is the corresponding
part of the same continuous square-circle parametrization. -/
theorem square_quarter (j : ℤ) (u : ℝ) (hu : 0≤u ∧ u<1) :
    square ((((j:ℝ)+u)/4:ℝ):Circle)=quarter j u := by
  let r : Fin 4 := ⟨(j%4).toNat,by omega⟩
  have hr : ((r:ℕ):ℤ)=j%4 := by dsimp [r]; omega
  have hj : (j:ℝ)=4*(j/4:ℤ)+ (r:ℕ) := by
    have hh : j=4*(j/4)+ (r:ℕ) := by omega
    exact_mod_cast hh
  have hp : ((j:ℝ)+u)/4=(j/4:ℤ)+((r:ℕ)+u)/4 := by rw [hj]; ring
  rw [hp,AddCircle.coe_add,coe_int_zero,zero_add]
  have hx : ((r:ℕ)+u)/4∈Set.Ico (0:ℝ) 1 := by
    have hb : (r:ℕ)≤3 := by omega
    have hb' : ((r:ℕ):ℝ)≤3 := by exact_mod_cast hb
    have hz : 0≤((r:ℕ):ℝ) := Nat.cast_nonneg _
    constructor <;> linarith [hu.1,hu.2]
  rw [square_at _ hx]
  have hs : 4*(((r:ℕ)+u)/4)=(r:ℕ)+u := by ring
  rw [hs,quarter_diamond r u hu,hr,quarter_mod]

theorem square_quarter_closed (j : ℤ) (u : ℝ) (hu : 0≤u ∧ u≤1) :
    square ((((j:ℝ)+u)/4:ℝ):Circle)=quarter j u := by
  by_cases h : u=1
  · subst u
    have he : ((j:ℝ)+1)/4=(((j+1:ℤ):ℝ)+0)/4 := by push_cast; ring
    rw [he,square_quarter (j+1) 0 (by norm_num)]
    simp [quarter]
  · exact square_quarter j u ⟨hu.1,lt_of_le_of_ne hu.2 h⟩

def signedQuarter (turns : ℤ) (j : ℕ) (u : ℝ) : ℝ × ℝ :=
  if 0≤turns then quarter j u else quarter (-(j:ℤ)-1) (1-u)

theorem square_signed_phase (turns : ℤ) (j : ℕ) (u : ℝ) (hu : 0≤u ∧ u≤1) :
    square (segmentPhase turns j u:Circle)=signedQuarter turns j u := by
  unfold signedQuarter segmentPhase direction
  split_ifs with h
  · simp only [Int.cast_one,one_mul]
    exact square_quarter_closed j u hu
  · simp only [Int.cast_neg,Int.cast_one,neg_mul,one_mul]
    have he : -((j:ℝ)+u)/4=(((-(j:ℤ)-1:ℤ):ℝ)+(1-u))/4 := by push_cast; ring
    rw [he,square_quarter_closed _ _ ⟨by linarith [hu.2],by linarith [hu.1]⟩]

/-- The signed chart is exactly the runtime's interpolation between
circle[+j mod 4] vertices, or circle[-j mod 4] for negative turns. -/
theorem signedQuarter_vertices (turns : ℤ) (j : ℕ) (u : ℝ) :
    signedQuarter turns j u=
      ((1-u)*(axis (direction turns*j)).1+u*(axis (direction turns*(j+1))).1,
       (1-u)*(axis (direction turns*j)).2+u*(axis (direction turns*(j+1))).2) := by
  unfold signedQuarter direction
  split_ifs with h
  · simp [quarter]
  · simp only [neg_mul,one_mul]
    have h1 : -(j:ℤ)-1+1= -(j:ℤ) := by omega
    have h2 : -((j:ℤ)+1)= -(j:ℤ)-1 := by omega
    simp only [quarter,h1,h2]
    ext <;> simp only [Prod.fst,Prod.snd] <;> ring

end
end JonesRec.SkeinUV.PeripheralSquare
#print axioms JonesRec.SkeinUV.PeripheralSquare.square_quarter
