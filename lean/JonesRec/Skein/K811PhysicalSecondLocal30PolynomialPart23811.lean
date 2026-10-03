import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem factor19 (v N Y Z : K) : p19 v N Y Z = (f6 v N Y Z)^2 := by
  unfold f6 p19
  ring

#print axioms factor19

theorem factor26 (v N Y Z : K) : p26 v N Y Z = (((f0 v N Y Z)^6*(f1 v N Y Z)^8)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p26
  ring

#print axioms factor26

theorem factor29 (v N Y Z : K) : p29 v N Y Z = (((f0 v N Y Z)^8*(f1 v N Y Z)^10)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p29
  ring

#print axioms factor29

theorem factor1 (v N Y Z : K) : p1 v N Y Z = 1 := by
  unfold p1
  ring

#print axioms factor1

theorem factor31 (v N Y Z : K) : p31 v N Y Z = ((f10 v N Y Z)^1*(f1 v N Y Z)^2) := by
  unfold f1 f10 p31
  ring

#print axioms factor31

theorem factor44 (v N Y Z : K) : p44 v N Y Z = ((((-1 : K)/(1 : K))*((f0 v N Y Z)^2*(f13 v N Y Z)^1))*((f6 v N Y Z)^2*((f7 v N Y Z)^2*(f8 v N Y Z)^2))) := by
  unfold f0 f13 f6 f7 f8 p44
  ring

#print axioms factor44

theorem factor53 (v N Y Z : K) : p53 v N Y Z = (((f0 v N Y Z)^6*((f1 v N Y Z)^8*(f2 v N Y Z)^1))*(((f3 v N Y Z)^1*(f7 v N Y Z)^1)*((f8 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f7 f8 p53
  ring

#print axioms factor53

theorem factor56 (v N Y Z : K) : p56 v N Y Z = (((f0 v N Y Z)^8*((f1 v N Y Z)^10*(f2 v N Y Z)^1))*(((f3 v N Y Z)^1*(f7 v N Y Z)^1)*((f8 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f7 f8 p56
  ring

#print axioms factor56

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
