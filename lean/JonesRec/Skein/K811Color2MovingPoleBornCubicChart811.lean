import JonesRec.Skein.K811Color2MovingPoleBornCubic811

/-! Fixed five-shape coefficients for the scaled rank-four entries. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornCubicChart811
open K811Color2MovingPoleBornCubic811 K811Color2MovingPoleBornFutureReduction811
open K811Color2MovingPoleBornCanceledCoefficients811
open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

def shapes (v N Y : K) : Fin 5 → K :=
  ![1,Y,1/(Y-1/(v^4*N^2)),1/(Y-1/v^2),1/(Y-1/v^2)^2]
def weights (v D : K) (a : Fin 4 → K) : Fin 5 → K :=
  let s := 1/v^2
  ![(a 2+2*s*a 3)/(D*v^4),a 3/(D*v^4),0,
    (a 1+2*s*a 2+3*s^2*a 3)/(D*v^4),
    (a 0+s*a 1+s^2*a 2+s^3*a 3)/(D*v^4)]

theorem cubic_chart (v N Y D : K) (a : Fin 4 → K)
    (hv : v≠0) (hs : v^2*Y-1≠0) :
    (a 0+a 1*Y+a 2*Y^2+a 3*Y^3)/(D*(v^2*Y-1)^2) =
      dotProduct (weights v D a) (shapes v N Y) := by
  by_cases hD : D=0
  · simp [hD,weights,dotProduct,Fin.sum_univ_succ]
  have hp : Y-1/v^2≠0 := by
    have he : Y-1/v^2=(v^2*Y-1)/v^2 := by field_simp
    rw [he]
    exact div_ne_zero hs (pow_ne_zero _ hv)
  simp only [dotProduct,Fin.sum_univ_succ,weights,shapes,
    Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.cons_val,Fin.sum_univ_zero,
    add_zero,mul_one,zero_mul,zero_add]
  have hpoly : (1-v^2*Y*2+v^4*Y^2)≠0 := by
    convert pow_ne_zero 2 hs using 1 <;> ring
  field_simp [hv,hs,hp,hD]
  <;> ring_nf
  <;> field_simp [hpoly]
  <;> ring

theorem scaled_chart0 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient0 v N Y =
      dotProduct (weights v (normalizer0 v N) (coefficients0 v N)) (shapes v N Y) := by
  rw [scaled_cubic0 v N Y hy hm]
  exact cubic_chart v N Y (normalizer0 v N) (coefficients0 v N) hv hs

#print axioms scaled_chart0
theorem scaled_chart1 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient1 v N Y =
      dotProduct (weights v (normalizer1 v N) (coefficients1 v N)) (shapes v N Y) := by
  rw [scaled_cubic1 v N Y hy hm]
  exact cubic_chart v N Y (normalizer1 v N) (coefficients1 v N) hv hs

#print axioms scaled_chart1
theorem scaled_chart2 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient2 v N Y =
      dotProduct (weights v (normalizer2 v N) (coefficients2 v N)) (shapes v N Y) := by
  rw [scaled_cubic2 v N Y hy hm]
  exact cubic_chart v N Y (normalizer2 v N) (coefficients2 v N) hv hs

#print axioms scaled_chart2
theorem scaled_chart3 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient3 v N Y =
      dotProduct (weights v (normalizer3 v N) (coefficients3 v N)) (shapes v N Y) := by
  rw [scaled_cubic3 v N Y hy hm]
  exact cubic_chart v N Y (normalizer3 v N) (coefficients3 v N) hv hs

#print axioms scaled_chart3
theorem scaled_chart4 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient4 v N Y =
      dotProduct (weights v (normalizer4 v N) (coefficients4 v N)) (shapes v N Y) := by
  rw [scaled_cubic4 v N Y hy hm]
  exact cubic_chart v N Y (normalizer4 v N) (coefficients4 v N) hv hs

#print axioms scaled_chart4
theorem scaled_chart5 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient5 v N Y =
      dotProduct (weights v (normalizer5 v N) (coefficients5 v N)) (shapes v N Y) := by
  rw [scaled_cubic5 v N Y hy hm]
  exact cubic_chart v N Y (normalizer5 v N) (coefficients5 v N) hv hs

#print axioms scaled_chart5
theorem scaled_chart6 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient6 v N Y =
      dotProduct (weights v (normalizer6 v N) (coefficients6 v N)) (shapes v N Y) := by
  rw [scaled_cubic6 v N Y hy hm]
  exact cubic_chart v N Y (normalizer6 v N) (coefficients6 v N) hv hs

#print axioms scaled_chart6
theorem scaled_chart7 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient7 v N Y =
      dotProduct (weights v (normalizer7 v N) (coefficients7 v N)) (shapes v N Y) := by
  rw [scaled_cubic7 v N Y hy hm]
  exact cubic_chart v N Y (normalizer7 v N) (coefficients7 v N) hv hs

#print axioms scaled_chart7
theorem scaled_chart8 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient8 v N Y =
      dotProduct (weights v (normalizer8 v N) (coefficients8 v N)) (shapes v N Y) := by
  rw [scaled_cubic8 v N Y hy hm]
  exact cubic_chart v N Y (normalizer8 v N) (coefficients8 v N) hv hs

#print axioms scaled_chart8
theorem scaled_chart9 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient9 v N Y =
      dotProduct (weights v (normalizer9 v N) (coefficients9 v N)) (shapes v N Y) := by
  rw [scaled_cubic9 v N Y hy hm]
  exact cubic_chart v N Y (normalizer9 v N) (coefficients9 v N) hv hs

#print axioms scaled_chart9
theorem scaled_chart10 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient10 v N Y =
      dotProduct (weights v (normalizer10 v N) (coefficients10 v N)) (shapes v N Y) := by
  rw [scaled_cubic10 v N Y hy hm]
  exact cubic_chart v N Y (normalizer10 v N) (coefficients10 v N) hv hs

#print axioms scaled_chart10
theorem scaled_chart11 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient11 v N Y =
      dotProduct (weights v (normalizer11 v N) (coefficients11 v N)) (shapes v N Y) := by
  rw [scaled_cubic11 v N Y hy hm]
  exact cubic_chart v N Y (normalizer11 v N) (coefficients11 v N) hv hs

#print axioms scaled_chart11
theorem scaled_chart12 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient12 v N Y =
      dotProduct (weights v (normalizer12 v N) (coefficients12 v N)) (shapes v N Y) := by
  rw [scaled_cubic12 v N Y hy hm]
  exact cubic_chart v N Y (normalizer12 v N) (coefficients12 v N) hv hs

#print axioms scaled_chart12
theorem scaled_chart13 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient13 v N Y =
      dotProduct (weights v (normalizer13 v N) (coefficients13 v N)) (shapes v N Y) := by
  rw [scaled_cubic13 v N Y hy hm]
  exact cubic_chart v N Y (normalizer13 v N) (coefficients13 v N) hv hs

#print axioms scaled_chart13
theorem scaled_chart14 (v N Y : K) (hv : v≠0) (hy : Y≠0)
    (hm : v^4*N^2*Y-1≠0) (hs : v^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient14 v N Y =
      dotProduct (weights v (normalizer14 v N) (coefficients14 v N)) (shapes v N Y) := by
  rw [scaled_cubic14 v N Y hy hm]
  exact cubic_chart v N Y (normalizer14 v N) (coefficients14 v N) hv hs

#print axioms scaled_chart14
end
end JonesRec.Skein.K811Color2MovingPoleBornCubicChart811
