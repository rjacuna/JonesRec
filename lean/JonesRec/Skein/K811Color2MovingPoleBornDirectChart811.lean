import JonesRec.Skein.K811Color2MovingPoleBornRankFourChart811

/-! Five scalar shape decompositions cover all direct rows and the child. -/
namespace JonesRec.Skein.K811Color2MovingPoleBornDirectChart811
open Holonomic K811Color2MovingPoleBornCubicChart811
open K811Color2MovingPoleBornFutureReduction811 K811Color2MovingPoleBornPartialFractions811
open K811Color2MovingPoleBornFutureFlux811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option autoImplicit false
set_option maxHeartbeats 3000000

def gap (v N : K) : K := futurePoint v N-normalizationPoint v N

def numerators (v N : K) : Fin 5 → Fin 4 → K :=
  ![![0,v^2,-v^4,0],
    ![-v^4*N^2,v^6*N^2+v^2,-v^4,0],
    ![-1,v^2+1,-v^2,0],
    ![0,-v^6*N^2*(v^2*N^2-1),v^4*(v^2*N^2-1),0],
    ![-v^2*N^2,v^6*N^4+1,-v^4*N^2,0]]
def denominators (v N : K) : Fin 5 → K :=
  ![gap v N,gap v N*v^4*N^2,gap v N,gap v N*(v^6*N^4-1),gap v N*N^2*v^2]
def scalars (v N Y : K) : Fin 5 → K :=
  ![SecondSourceDirectVolume811.constantCoefficient v Y,
    SecondSourceDirectVolume811.mixedCoefficient v N Y,
    SecondSourceDirectVolume811.selfCoefficient v Y,
    SecondSourceDirectVolume811.topCoefficient v N Y,
    RankFourPrimitive811.topMultiplier v N Y]
def scalarWeights (v N : K) (i : Fin 5) : Fin 5 → K :=
  weights v (denominators v N i) (numerators v N i)

theorem scalar_cubic (v N Y : K) (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : gap v N≠0) (i : Fin 5) :
    raisedFactor v N Y*K811Color2MovingPoleBornCanceledMatrix811.indexFactor v N Y*
      scalars v N Y i =
    (numerators v N i 0+numerators v N i 1*Y+
      numerators v N i 2*Y^2+numerators v N i 3*Y^3)/
      (denominators v N i*(v^2*Y-1)^2) := by
  have hg : futurePoint v N-normalizationPoint v N≠0 := ha
  fin_cases i <;>
    simp [numerators,denominators,scalars,raisedFactor,gap,
      K811Color2MovingPoleBornCanceledMatrix811.indexFactor,
      SecondSourceDirectVolume811.constantCoefficient,
      SecondSourceDirectVolume811.mixedCoefficient,
      SecondSourceDirectVolume811.selfCoefficient,
      SecondSourceDirectVolume811.topCoefficient,RankFourPrimitive811.topMultiplier] <;>
    field_simp [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.self,h.mixed,hc,hg] <;> ring

theorem scalar_chart (v N Y : K) (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : gap v N≠0) (i : Fin 5) :
    raisedFactor v N Y*K811Color2MovingPoleBornCanceledMatrix811.indexFactor v N Y*
      scalars v N Y i = dotProduct (scalarWeights v N i) (shapes v N Y) := by
  rw [scalar_cubic v N Y h hc ha i]
  exact cubic_chart v N Y _ _ h.v_ne h.self

/-- The child uses the same scalar shape row as the top multiplier. -/
theorem child_chart (v N Y : K) (h : RankFourPrimitive811.Regular v N Y)
    (hc : v^6*N^4-1≠0) (ha : gap v N≠0) :
    raisedFactor v N Y*K811Color2MovingPoleBornCanceledMatrix811.childScalar v N Y =
      dotProduct (scalarWeights v N 4) (shapes v N Y) := by
  rw [← scalar_chart v N Y h hc ha 4]
  have he : K811Color2MovingPoleBornCanceledMatrix811.childScalar v N Y =
      K811Color2MovingPoleBornCanceledMatrix811.indexFactor v N Y*scalars v N Y 4 := by
    change K811Color2MovingPoleBornCanceledMatrix811.childScalar v N Y =
      K811Color2MovingPoleBornCanceledMatrix811.indexFactor v N Y*
        RankFourPrimitive811.topMultiplier v N Y
    unfold K811Color2MovingPoleBornCanceledMatrix811.childScalar
      K811Color2MovingPoleBornCanceledMatrix811.indexFactor RankFourPrimitive811.topMultiplier
    have hp : (1-v^2*Y*2+v^4*Y^2)≠0 := by
      convert pow_ne_zero 2 h.self using 1 <;> ring
    have hm : (-1+v^2*Y*2+v^4*N^2*Y-v^4*Y^2-v^6*N^2*Y^2*2+v^8*N^2*Y^3)≠0 := by
      convert mul_ne_zero (pow_ne_zero 2 h.self) h.mixed using 1 <;> ring
    field_simp [h.v_ne,h.N_ne,h.X_ne,h.quantum,h.self,h.mixed]
    <;> ring_nf
    <;> field_simp [hp,hm]
    <;> ring
  rw [he,mul_assoc]

#print axioms scalar_chart
#print axioms child_chart
end
end JonesRec.Skein.K811Color2MovingPoleBornDirectChart811
