import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem factor151 (v N Y Z : K) : p151 v N Y Z = (((((-1 : K)/(1 : K))*(f9 v N Y Z)^1)*((f0 v N Y Z)^4*((f1 v N Y Z)^4*(f11 v N Y Z)^1)))*(((f12 v N Y Z)^1*((f2 v N Y Z)^2*(f3 v N Y Z)^2))*((f7 v N Y Z)^2*((f8 v N Y Z)^2*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f11 f12 f2 f3 f4 f7 f8 f9 p151 p151part0 p151part1 p151part2
  ring

#print axioms factor151

theorem factor154 (v N Y Z : K) : p154 v N Y Z = (((((-1 : K)/(1 : K))*(f9 v N Y Z)^1)*((f0 v N Y Z)^6*((f1 v N Y Z)^6*(f11 v N Y Z)^1)))*(((f12 v N Y Z)^1*((f2 v N Y Z)^2*(f3 v N Y Z)^2))*((f7 v N Y Z)^2*((f8 v N Y Z)^2*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f11 f12 f2 f3 f4 f7 f8 f9 p154 p154part0 p154part1 p154part2
  ring

#print axioms factor154

theorem factor167 (v N Y Z : K) : p167 v N Y Z = ((((f9 v N Y Z)^1*(f0 v N Y Z)^8)*((f1 v N Y Z)^8*((f11 v N Y Z)^1*(f12 v N Y Z)^1)))*(((f2 v N Y Z)^2*(f3 v N Y Z)^2)*((f7 v N Y Z)^2*((f8 v N Y Z)^2*(f4 v N Y Z)^1)))) := by
  unfold f0 f1 f11 f12 f2 f3 f4 f7 f8 f9 p167 p167part0 p167part1 p167part2
  ring

#print axioms factor167

theorem factor181 (v N Y Z : K) : p181 v N Y Z = (((f0 v N Y Z)^2*(f1 v N Y Z)^2)*((f13 v N Y Z)^1*(f6 v N Y Z)^2)) := by
  unfold f0 f1 f13 f6 p181
  ring

#print axioms factor181

theorem factor189 (v N Y Z : K) : p189 v N Y Z = (f10 v N Y Z)^1 := by
  unfold f10 p189
  ring

#print axioms factor189

theorem factorCommon (v N Y Z : K) : p203 v N Y Z = ((((f0 v N Y Z)^10*((f1 v N Y Z)^10*(f2 v N Y Z)^2))*((f3 v N Y Z)^2*((f4 v N Y Z)^1*(f5 v N Y Z)^1)))*(((f6 v N Y Z)^2*((f7 v N Y Z)^2*(f8 v N Y Z)^2))*(((f9 v N Y Z)^1*(f10 v N Y Z)^1)*((f11 v N Y Z)^1*(f12 v N Y Z)^1)))) := by
  unfold f0 f1 f10 f11 f12 f2 f3 f4 f5 f6 f7 f8 f9 p203 p203part0 p203part1 p203part2 p203part3 p203part4 p203part5 p203part6 p203part7 p203part8 p203part9 p203part10 p203part11 p203part12
  ring

#print axioms factorCommon

theorem common0 (v N Y Z : K) : (p11 v N Y Z)*(p202 v N Y Z) = p203 v N Y Z := by
  unfold p11 p202 p203 p202part0 p202part1 p202part2 p202part3 p203part0 p203part1 p203part2 p203part3 p203part4 p203part5 p203part6 p203part7 p203part8 p203part9 p203part10 p203part11 p203part12
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : (p21 v N Y Z)*(p205 v N Y Z) = p203 v N Y Z := by
  unfold p203 p205 p21 p203part0 p203part1 p203part2 p203part3 p203part4 p203part5 p203part6 p203part7 p203part8 p203part9 p203part10 p203part11 p203part12 p205part0 p205part1 p205part2
  ring

#print axioms common1

end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
