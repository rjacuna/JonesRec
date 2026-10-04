import JonesRec.Skein.K811Color2MovingPoleBornReducedReadout811

/-! Exact cubic numerator forms for the fifteen scaled rank-four entries.
These are polynomial identities, not reconstruction from sequence samples. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornCubic811
open Holonomic FirstK2CoefficientRecipes811
open K811Color2MovingPoleBornCanceledCoefficients811
open K811Color2MovingPoleBornFutureReduction811
open K811Color2MovingPoleBornFutureFlux811 K811Color2MovingPoleBornPartialFractions811
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

private theorem cancel_scaled (a b y m s c : K) (hy : y≠0) (hm : m≠0) :
    (-m/(a*y))*(y*c/(-b*s*m))=c/(a*b*s) := by
  by_cases ha : a=0
  · simp [ha]
  by_cases hb : b=0
  · simp [hb]
  by_cases hs : s=0
  · simp [hs]
  field_simp [ha,hb,hy,hm,hs]

def coefficients0 (v N : K) : Fin 4 → K :=
  ![(-1*v*N^2)+(2*v^3*N^2)+(-1*v^5*N^2),(v^5*N^4)+(-2*v^7*N^4)+(v^9*N^4),(v)+(-2*v^3)+(v^5),0]
def cubic0 (v N Y : K) : K :=
  coefficients0 v N 0+coefficients0 v N 1*Y+
    coefficients0 v N 2*Y^2+coefficients0 v N 3*Y^3
def colorDenominator0 (v N : K) : K := (1 : K)*v^0*N^0*(v^6*N^4-1)^0
def normalizer0 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator0 v N

theorem numerator_cubic0 (v N Y : K) : numerator0 v N Y=Y*cubic0 v N Y := by
  simp [numerator0,cubic0,coefficients0]
  <;> ring

theorem scaled_cubic0 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient0 v N Y =
      cubic0 v N Y/(normalizer0 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator0 v N Y =
      -colorDenominator0 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator0 colorDenominator0
    ring
  unfold raisedFactor canceledCoefficient0 normalizer0
  rw [hd,numerator_cubic0]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic0

def coefficients1 (v N : K) : Fin 4 → K :=
  ![0,(-1*v^2*N^2)+(2*v^4*N^2)+(-1*v^6*N^2),(1)+(-2*v^2)+(v^4),0]
def cubic1 (v N Y : K) : K :=
  coefficients1 v N 0+coefficients1 v N 1*Y+
    coefficients1 v N 2*Y^2+coefficients1 v N 3*Y^3
def colorDenominator1 (v N : K) : K := (1 : K)*v^3*N^2*(v^6*N^4-1)^0
def normalizer1 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator1 v N

theorem numerator_cubic1 (v N Y : K) : numerator1 v N Y=Y*cubic1 v N Y := by
  simp [numerator1,cubic1,coefficients1]
  <;> ring

theorem scaled_cubic1 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient1 v N Y =
      cubic1 v N Y/(normalizer1 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator1 v N Y =
      -colorDenominator1 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator1 colorDenominator1
    ring
  unfold raisedFactor canceledCoefficient1 normalizer1
  rw [hd,numerator_cubic1]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic1

def coefficients2 (v N : K) : Fin 4 → K :=
  ![0,(-1*v^3*N^2)+(2*v^5*N^2)+(-1*v^7*N^2),(v)+(-2*v^3)+(v^5),0]
def cubic2 (v N Y : K) : K :=
  coefficients2 v N 0+coefficients2 v N 1*Y+
    coefficients2 v N 2*Y^2+coefficients2 v N 3*Y^3
def colorDenominator2 (v N : K) : K := (-1 : K)*v^0*N^0*(v^6*N^4-1)^1
def normalizer2 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator2 v N

theorem numerator_cubic2 (v N Y : K) : numerator2 v N Y=Y*cubic2 v N Y := by
  simp [numerator2,cubic2,coefficients2]
  <;> ring

theorem scaled_cubic2 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient2 v N Y =
      cubic2 v N Y/(normalizer2 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator2 v N Y =
      -colorDenominator2 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator2 colorDenominator2
    ring
  unfold raisedFactor canceledCoefficient2 normalizer2
  rw [hd,numerator_cubic2]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic2

def coefficients3 (v N : K) : Fin 4 → K :=
  ![0,(-1*v^2*N^2)+(2*v^4*N^2)+(-1*v^6*N^2),(1)+(-2*v^2)+(v^4),0]
def cubic3 (v N Y : K) : K :=
  coefficients3 v N 0+coefficients3 v N 1*Y+
    coefficients3 v N 2*Y^2+coefficients3 v N 3*Y^3
def colorDenominator3 (v N : K) : K := (1 : K)*v^3*N^2*(v^6*N^4-1)^0
def normalizer3 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator3 v N

theorem numerator_cubic3 (v N Y : K) : numerator3 v N Y=Y*cubic3 v N Y := by
  simp [numerator3,cubic3,coefficients3]
  <;> ring

theorem scaled_cubic3 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient3 v N Y =
      cubic3 v N Y/(normalizer3 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator3 v N Y =
      -colorDenominator3 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator3 colorDenominator3
    ring
  unfold raisedFactor canceledCoefficient3 normalizer3
  rw [hd,numerator_cubic3]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic3

def coefficients4 (v N : K) : Fin 4 → K :=
  ![0,0,(-1*v)+(2*v^3)+(v^3*N^2)+(-1*v^5)+(-2*v^5*N^2)+(v^7*N^2),0]
def cubic4 (v N Y : K) : K :=
  coefficients4 v N 0+coefficients4 v N 1*Y+
    coefficients4 v N 2*Y^2+coefficients4 v N 3*Y^3
def colorDenominator4 (v N : K) : K := (1 : K)*v^0*N^0*(v^6*N^4-1)^1
def normalizer4 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator4 v N

theorem numerator_cubic4 (v N Y : K) : numerator4 v N Y=Y*cubic4 v N Y := by
  simp [numerator4,cubic4,coefficients4]
  <;> ring

theorem scaled_cubic4 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient4 v N Y =
      cubic4 v N Y/(normalizer4 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator4 v N Y =
      -colorDenominator4 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator4 colorDenominator4
    ring
  unfold raisedFactor canceledCoefficient4 normalizer4
  rw [hd,numerator_cubic4]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic4

def coefficients5 (v N : K) : Fin 4 → K :=
  ![0,(-1*v^2*N^2)+(2*v^4*N^2)+(-1*v^6*N^2),(1)+(-2*v^2)+(v^4),0]
def cubic5 (v N Y : K) : K :=
  coefficients5 v N 0+coefficients5 v N 1*Y+
    coefficients5 v N 2*Y^2+coefficients5 v N 3*Y^3
def colorDenominator5 (v N : K) : K := (1 : K)*v^3*N^2*(v^6*N^4-1)^0
def normalizer5 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator5 v N

theorem numerator_cubic5 (v N Y : K) : numerator5 v N Y=Y*cubic5 v N Y := by
  simp [numerator5,cubic5,coefficients5]
  <;> ring

theorem scaled_cubic5 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient5 v N Y =
      cubic5 v N Y/(normalizer5 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator5 v N Y =
      -colorDenominator5 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator5 colorDenominator5
    ring
  unfold raisedFactor canceledCoefficient5 normalizer5
  rw [hd,numerator_cubic5]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic5

def coefficients6 (v N : K) : Fin 4 → K :=
  ![0,(v*N^2)+(-2*v^3*N^2)+(v^5*N^2)+(-1*v^5*N^4)+(2*v^7*N^4)+(-1*v^9*N^4),(-1*v*N^2)+(2*v^3*N^2)+(-1*v^5*N^2)+(v^5*N^4)+(-2*v^7*N^4)+(v^9*N^4),0]
def cubic6 (v N Y : K) : K :=
  coefficients6 v N 0+coefficients6 v N 1*Y+
    coefficients6 v N 2*Y^2+coefficients6 v N 3*Y^3
def colorDenominator6 (v N : K) : K := (-1 : K)*v^0*N^0*(v^6*N^4-1)^1
def normalizer6 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator6 v N

theorem numerator_cubic6 (v N Y : K) : numerator6 v N Y=Y*cubic6 v N Y := by
  simp [numerator6,cubic6,coefficients6]
  <;> ring

theorem scaled_cubic6 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient6 v N Y =
      cubic6 v N Y/(normalizer6 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator6 v N Y =
      -colorDenominator6 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator6 colorDenominator6
    ring
  unfold raisedFactor canceledCoefficient6 normalizer6
  rw [hd,numerator_cubic6]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic6

def coefficients7 (v N : K) : Fin 4 → K :=
  ![0,(-1*v^3*N^2)+(2*v^5*N^2)+(v^5*N^4)+(-1*v^7*N^2)+(-2*v^7*N^4)+(v^9*N^4),(v)+(-2*v^3)+(-1*v^3*N^2)+(v^5)+(2*v^5*N^2)+(-1*v^7*N^2),0]
def cubic7 (v N Y : K) : K :=
  coefficients7 v N 0+coefficients7 v N 1*Y+
    coefficients7 v N 2*Y^2+coefficients7 v N 3*Y^3
def colorDenominator7 (v N : K) : K := (1 : K)*v^0*N^0*(v^6*N^4-1)^2
def normalizer7 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator7 v N

theorem numerator_cubic7 (v N Y : K) : numerator7 v N Y=Y*cubic7 v N Y := by
  simp [numerator7,cubic7,coefficients7]
  <;> ring

theorem scaled_cubic7 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient7 v N Y =
      cubic7 v N Y/(normalizer7 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator7 v N Y =
      -colorDenominator7 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator7 colorDenominator7
    ring
  unfold raisedFactor canceledCoefficient7 normalizer7
  rw [hd,numerator_cubic7]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic7

def coefficients8 (v N : K) : Fin 4 → K :=
  ![0,(v^2*N^2)+(-2*v^4*N^2)+(v^6*N^2),(-1)+(2*v^2)+(-1*v^4),0]
def cubic8 (v N Y : K) : K :=
  coefficients8 v N 0+coefficients8 v N 1*Y+
    coefficients8 v N 2*Y^2+coefficients8 v N 3*Y^3
def colorDenominator8 (v N : K) : K := (-1 : K)*v^3*N^2*(v^6*N^4-1)^0
def normalizer8 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator8 v N

theorem numerator_cubic8 (v N Y : K) : numerator8 v N Y=Y*cubic8 v N Y := by
  simp [numerator8,cubic8,coefficients8]
  <;> ring

theorem scaled_cubic8 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient8 v N Y =
      cubic8 v N Y/(normalizer8 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator8 v N Y =
      -colorDenominator8 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator8 colorDenominator8
    ring
  unfold raisedFactor canceledCoefficient8 normalizer8
  rw [hd,numerator_cubic8]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic8

def coefficients9 (v N : K) : Fin 4 → K :=
  ![0,(-1*v^3*N^4)+(2*v^5*N^4)+(-1*v^7*N^4)+(2*v^7*N^6)+(-4*v^9*N^6)+(2*v^11*N^6)+(-1*v^11*N^8)+(2*v^13*N^8)+(-1*v^15*N^8),(v*N^2)+(-2*v^3*N^2)+(v^5*N^2)+(-2*v^5*N^4)+(4*v^7*N^4)+(-2*v^9*N^4)+(v^9*N^6)+(-2*v^11*N^6)+(v^13*N^6),0]
def cubic9 (v N Y : K) : K :=
  coefficients9 v N 0+coefficients9 v N 1*Y+
    coefficients9 v N 2*Y^2+coefficients9 v N 3*Y^3
def colorDenominator9 (v N : K) : K := (-1 : K)*v^0*N^0*(v^6*N^4-1)^2
def normalizer9 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator9 v N

theorem numerator_cubic9 (v N Y : K) : numerator9 v N Y=Y*cubic9 v N Y := by
  simp [numerator9,cubic9,coefficients9]
  <;> ring

theorem scaled_cubic9 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient9 v N Y =
      cubic9 v N Y/(normalizer9 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator9 v N Y =
      -colorDenominator9 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator9 colorDenominator9
    ring
  unfold raisedFactor canceledCoefficient9 normalizer9
  rw [hd,numerator_cubic9]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic9

def coefficients10 (v N : K) : Fin 4 → K :=
  ![(-1*v*N^2)+(2*v^3*N^2)+(-1*v^5*N^2),(v^5*N^4)+(-2*v^7*N^4)+(v^9*N^4),(v^3*N^2)+(-2*v^5*N^2)+(v^7*N^2)+(-1*v^7*N^4)+(2*v^9*N^4)+(-1*v^11*N^4),0]
def cubic10 (v N Y : K) : K :=
  coefficients10 v N 0+coefficients10 v N 1*Y+
    coefficients10 v N 2*Y^2+coefficients10 v N 3*Y^3
def colorDenominator10 (v N : K) : K := (1 : K)*v^0*N^0*(v^6*N^4-1)^0
def normalizer10 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator10 v N

theorem numerator_cubic10 (v N Y : K) : numerator10 v N Y=Y*cubic10 v N Y := by
  simp [numerator10,cubic10,coefficients10]
  <;> ring

theorem scaled_cubic10 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient10 v N Y =
      cubic10 v N Y/(normalizer10 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator10 v N Y =
      -colorDenominator10 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator10 colorDenominator10
    ring
  unfold raisedFactor canceledCoefficient10 normalizer10
  rw [hd,numerator_cubic10]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic10

def coefficients11 (v N : K) : Fin 4 → K :=
  ![0,(v*N^2)+(-2*v^3*N^2)+(v^5*N^2)+(-1*v^5*N^4)+(2*v^7*N^4)+(-1*v^9*N^4),(-1*v*N^2)+(2*v^3*N^2)+(-1*v^5*N^2)+(v^5*N^4)+(-2*v^7*N^4)+(v^9*N^4),0]
def cubic11 (v N Y : K) : K :=
  coefficients11 v N 0+coefficients11 v N 1*Y+
    coefficients11 v N 2*Y^2+coefficients11 v N 3*Y^3
def colorDenominator11 (v N : K) : K := (-1 : K)*v^0*N^0*(v^6*N^4-1)^0
def normalizer11 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator11 v N

theorem numerator_cubic11 (v N Y : K) : numerator11 v N Y=Y*cubic11 v N Y := by
  simp [numerator11,cubic11,coefficients11]
  <;> ring

theorem scaled_cubic11 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient11 v N Y =
      cubic11 v N Y/(normalizer11 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator11 v N Y =
      -colorDenominator11 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator11 colorDenominator11
    ring
  unfold raisedFactor canceledCoefficient11 normalizer11
  rw [hd,numerator_cubic11]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic11

def coefficients12 (v N : K) : Fin 4 → K :=
  ![0,(2*v^5*N^4)+(-4*v^7*N^4)+(-2*v^7*N^6)+(2*v^9*N^4)+(3*v^9*N^6)+(v^11*N^8)+(-1*v^13*N^6)+(-2*v^13*N^8)+(v^15*N^8),(-2*v^3*N^2)+(4*v^5*N^2)+(2*v^5*N^4)+(-2*v^7*N^2)+(-3*v^7*N^4)+(-1*v^9*N^6)+(v^11*N^4)+(2*v^11*N^6)+(-1*v^13*N^6),0]
def cubic12 (v N Y : K) : K :=
  coefficients12 v N 0+coefficients12 v N 1*Y+
    coefficients12 v N 2*Y^2+coefficients12 v N 3*Y^3
def colorDenominator12 (v N : K) : K := (1 : K)*v^0*N^0*(v^6*N^4-1)^1
def normalizer12 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator12 v N

theorem numerator_cubic12 (v N Y : K) : numerator12 v N Y=Y*cubic12 v N Y := by
  simp [numerator12,cubic12,coefficients12]
  <;> ring

theorem scaled_cubic12 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient12 v N Y =
      cubic12 v N Y/(normalizer12 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator12 v N Y =
      -colorDenominator12 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator12 colorDenominator12
    ring
  unfold raisedFactor canceledCoefficient12 normalizer12
  rw [hd,numerator_cubic12]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic12

def coefficients13 (v N : K) : Fin 4 → K :=
  ![0,(3*v^3*N^4)+(-6*v^5*N^4)+(-3*v^5*N^6)+(3*v^7*N^4)+(2*v^7*N^6)+(5*v^9*N^6)+(4*v^9*N^8)+(-4*v^11*N^6)+(-7*v^11*N^8)+(2*v^13*N^8)+(-1*v^13*N^10)+(v^15*N^8)+(2*v^15*N^10)+(-1*v^17*N^10),(-3*v*N^2)+(6*v^3*N^2)+(3*v^3*N^4)+(-3*v^5*N^2)+(-2*v^5*N^4)+(-5*v^7*N^4)+(-4*v^7*N^6)+(4*v^9*N^4)+(7*v^9*N^6)+(-2*v^11*N^6)+(v^11*N^8)+(-1*v^13*N^6)+(-2*v^13*N^8)+(v^15*N^8),0]
def cubic13 (v N Y : K) : K :=
  coefficients13 v N 0+coefficients13 v N 1*Y+
    coefficients13 v N 2*Y^2+coefficients13 v N 3*Y^3
def colorDenominator13 (v N : K) : K := (1 : K)*v^0*N^0*(v^6*N^4-1)^1
def normalizer13 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator13 v N

theorem numerator_cubic13 (v N Y : K) : numerator13 v N Y=Y*cubic13 v N Y := by
  simp [numerator13,cubic13,coefficients13]
  <;> ring

theorem scaled_cubic13 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient13 v N Y =
      cubic13 v N Y/(normalizer13 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator13 v N Y =
      -colorDenominator13 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator13 colorDenominator13
    ring
  unfold raisedFactor canceledCoefficient13 normalizer13
  rw [hd,numerator_cubic13]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic13

def coefficients14 (v N : K) : Fin 4 → K :=
  ![0,(-1*v^2*N^4)+(2*v^4*N^4)+(v^4*N^6)+(-1*v^6*N^4)+(-3*v^8*N^6)+(-2*v^8*N^8)+(2*v^10*N^6)+(3*v^10*N^8)+(v^12*N^10)+(-1*v^14*N^8)+(-2*v^14*N^10)+(v^16*N^10),(N^2)+(-2*v^2*N^2)+(-1*v^2*N^4)+(v^4*N^2)+(3*v^6*N^4)+(2*v^6*N^6)+(-2*v^8*N^4)+(-3*v^8*N^6)+(-1*v^10*N^8)+(v^12*N^6)+(2*v^12*N^8)+(-1*v^14*N^8),0]
def cubic14 (v N Y : K) : K :=
  coefficients14 v N 0+coefficients14 v N 1*Y+
    coefficients14 v N 2*Y^2+coefficients14 v N 3*Y^3
def colorDenominator14 (v N : K) : K := (-1 : K)*v^1*N^0*(v^6*N^4-1)^1
def normalizer14 (v N : K) : K :=
  ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*colorDenominator14 v N

theorem numerator_cubic14 (v N Y : K) : numerator14 v N Y=Y*cubic14 v N Y := by
  simp [numerator14,cubic14,coefficients14]
  <;> ring

theorem scaled_cubic14 (v N Y : K) (hy : Y≠0) (hm : v^4*N^2*Y-1≠0) :
    raisedFactor v N Y*canceledCoefficient14 v N Y =
      cubic14 v N Y/(normalizer14 v N*(v^2*Y-1)^2) := by
  have hd : canceledDenominator14 v N Y =
      -colorDenominator14 v N*(v^2*Y-1)^2*(v^4*N^2*Y-1) := by
    unfold canceledDenominator14 colorDenominator14
    ring
  unfold raisedFactor canceledCoefficient14 normalizer14
  rw [hd,numerator_cubic14]
  have ha : (futurePoint v N-normalizationPoint v N)*(N^2*Y*v*(v^2-1)^2) =
      ((futurePoint v N-normalizationPoint v N)*N^2*v*(v^2-1)^2)*Y := by ring
  rw [ha]
  exact cancel_scaled _ _ _ _ _ _ hy hm

#print axioms scaled_cubic14

end
end JonesRec.Skein.K811Color2MovingPoleBornCubic811
