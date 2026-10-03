import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem node96_num (v N Y Z : K) : (p0 v N Y Z)*(p1 v N Y Z)+(p189 v N Y Z)*(p1 v N Y Z) = (p189 v N Y Z)*(p1 v N Y Z) := by
  unfold p0 p1 p189
  ring

#print axioms node96_num

theorem node96_den (v N Y Z : K) : (p1 v N Y Z)*(p1 v N Y Z) = (p1 v N Y Z)*(p1 v N Y Z) := by
  unfold p1
  ring

#print axioms node96_den

theorem node97_num (v N Y Z : K) : (p196 v N Y Z)*(p1 v N Y Z) = (p196 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p196 p196part0 p196part1 p196part2 p196part3 p196part4 p196part5 p196part6 p196part7 p196part8 p196part9 p196part10
  ring

#print axioms node97_num

theorem node97_den (v N Y Z : K) : (p167 v N Y Z)*(p189 v N Y Z) = (p200 v N Y Z)*(p1 v N Y Z) := by
  unfold p1 p167 p189 p200 p167part0 p167part1 p167part2 p200part0 p200part1 p200part2
  ring

#print axioms node97_den

theorem factor3 (v N Y Z : K) : p3 v N Y Z = (((f0 v N Y Z)^6*((f1 v N Y Z)^6*(f2 v N Y Z)^1))*((f3 v N Y Z)^1*((f4 v N Y Z)^1*(f5 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 f5 p3
  ring

#print axioms factor3

theorem factor6 (v N Y Z : K) : p6 v N Y Z = (((f0 v N Y Z)^10*(f1 v N Y Z)^14)*((f2 v N Y Z)^1*((f3 v N Y Z)^1*(f4 v N Y Z)^1))) := by
  unfold f0 f1 f2 f3 f4 p6
  ring

#print axioms factor6

theorem factor9 (v N Y Z : K) : p9 v N Y Z = (f5 v N Y Z)^1 := by
  unfold f5 p9
  ring

#print axioms factor9

theorem factor16 (v N Y Z : K) : p16 v N Y Z = ((f0 v N Y Z)^8*((f1 v N Y Z)^14*(f4 v N Y Z)^1)) := by
  unfold f0 f1 f4 p16
  ring

#print axioms factor16

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
