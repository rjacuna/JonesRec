import JonesRec.Holonomic.PhysicalSecondLocal00Data811

/-! Generated from exact coordinate00 SHA256 2fe25644bc59ef54538563b2a31f1f2b0527546d92f4d7a7717b0f8a0656ab0f.
Original v,N,Y,Z order and every signed integer coefficient are retained. -/
namespace JonesRec.Holonomic.PhysicalSecondLocal00Polynomial811
open PhysicalSecondLocal00Data811
variable {K : Type*} [Field K]

theorem node8_num (v N Y Z : K) : p8 v N Y Z*p11 v N Y Z = p8 v N Y Z*p11 v N Y Z := by
  unfold p8 p11
  ring

#print axioms node8_num

theorem node8_den (v N Y Z : K) : p9 v N Y Z*p12 v N Y Z = p14 v N Y Z*p11 v N Y Z := by
  unfold p9 p12 p14 p11
  ring

#print axioms node8_den

theorem common0 (v N Y Z : K) : p6 v N Y Z*p12 v N Y Z = p14 v N Y Z := by
  unfold p6 p12 p14
  ring

#print axioms common0

theorem common1 (v N Y Z : K) : p14 v N Y Z*1 = p14 v N Y Z := by
  unfold p14
  ring

#print axioms common1

theorem common2 (v N Y Z : K) : p3 v N Y Z*p11 v N Y Z = p14 v N Y Z := by
  unfold p3 p11 p14
  ring

#print axioms common2

theorem cleared_sum (v N Y Z : K) : p5 v N Y Z*p12 v N Y Z+p8 v N Y Z*1+(-p2 v N Y Z)*p11 v N Y Z = 0 := by
  unfold p5 p12 p8 p2 p11
  ring

#print axioms cleared_sum

theorem factor3 (v N Y Z : K) : p3 v N Y Z = (((N)^6*((v)^6*(((-1 : K)+v^2*N))))*((((1 : K)+v^2*N))*((((-1 : K)+v^4*N^2*Z))*(((-1 : K)+v^4*N^2*Y))))) := by
  unfold p3
  ring

#print axioms factor3

theorem factor6 (v N Y Z : K) : p6 v N Y Z = (((N)^8*(v)^10)*((((-1 : K)+v^2*N))*((((1 : K)+v^2*N))*(((-1 : K)+v^4*N^2*Z))))) := by
  unfold p6
  ring

#print axioms factor6

theorem factor9 (v N Y Z : K) : p9 v N Y Z = (((N)^10*(v)^14)*((((-1 : K)+v^2*N))*((((1 : K)+v^2*N))*(((-1 : K)+v^4*N^2*Z))))) := by
  unfold p9
  ring

#print axioms factor9

theorem factor12 (v N Y Z : K) : p12 v N Y Z = (((-1 : K)+v^4*N^2*Y)) := by
  unfold p12
  ring

#print axioms factor12
end JonesRec.Holonomic.PhysicalSecondLocal00Polynomial811
