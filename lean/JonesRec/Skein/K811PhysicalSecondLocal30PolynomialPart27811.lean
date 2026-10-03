import JonesRec.Skein.K811PhysicalSecondLocal30Data811

/-! Generated from original selected local class exact DAG SHA256 5984e392684dd09b6b02e1aa59836831d23d43bcec156e56f850844e11c94ebe. -/
namespace JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
open K811PhysicalSecondLocal30Data811
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 2000000

theorem cleared_sum (v N Y Z : K) : (((((p5 v N Y Z)*(p202 v N Y Z))+((p15 v N Y Z)*(p205 v N Y Z)))+(((p46 v N Y Z)*(p207 v N Y Z))+(((p71 v N Y Z)*(p209 v N Y Z))+((p97 v N Y Z)*(p211 v N Y Z)))))+((((p121 v N Y Z)*(p213 v N Y Z))+((p144 v N Y Z)*(p215 v N Y Z)))+(((p183 v N Y Z)*(p217 v N Y Z))+(-((p196 v N Y Z)*(p219 v N Y Z))+-((p2 v N Y Z)*(p221 v N Y Z)))))) = 0 := by
  unfold p121 p144 p15 p183 p196 p2 p202 p205 p207 p209 p211 p213 p215 p217 p219 p221 p46 p5 p71 p97 p183part0 p183part1 p183part2 p183part3 p183part4 p183part5 p183part6 p183part7 p183part8 p183part9 p183part10 p183part11 p183part12 p183part13 p183part14 p183part15 p183part16 p183part17 p183part18 p183part19 p183part20 p183part21 p183part22 p183part23 p183part24 p196part0 p196part1 p196part2 p196part3 p196part4 p196part5 p196part6 p196part7 p196part8 p196part9 p196part10 p202part0 p202part1 p202part2 p202part3 p205part0 p205part1 p205part2 p221part0 p221part1 p221part2 p221part3 p71part0 p71part1 p71part2 p97part0 p97part1 p97part2
  ring

#print axioms cleared_sum
end JonesRec.Skein.K811PhysicalSecondLocal30Polynomial811
