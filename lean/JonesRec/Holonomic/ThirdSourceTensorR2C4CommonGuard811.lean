import JonesRec.Holonomic.ThirdSourceTensorR1C1Actual811
namespace JonesRec.Holonomic.ThirdSourceTensorR2C4CommonGuard811
noncomputable section
variable {K : Type*} [Field K]
def commonDenominator (v N Y Z : K) : K := ((2)*v^16*N^4*Z^4*Y^3 + (-1)*v^16*N^4*Z^3*Y^3 + (-2)*v^16*N^2*Z^5*Y^3 + v^16*N^2*Z^4*Y^3 + (-4)*v^14*N^4*Z^4*Y^2 + (-4)*v^14*N^4*Z^3*Y^3 + (2)*v^14*N^4*Z^3*Y^2 + (4)*v^14*N^2*Z^5*Y^2 + (2)*v^14*N^4*Z^2*Y^3 + (4)*v^14*N^2*Z^4*Y^3 + (-2)*v^14*N^2*Z^4*Y^2 + (-2)*v^14*N^2*Z^3*Y^3 + (2)*v^12*N^4*Z^4*Y + (8)*v^12*N^4*Z^3*Y^2 + (2)*v^12*N^4*Z^2*Y^3 + (-1)*v^12*N^4*Z^3*Y + (-2)*v^12*N^2*Z^5*Y + (-4)*v^12*N^4*Z^2*Y^2 + (-8)*v^12*N^2*Z^4*Y^2 + (-1)*v^12*N^4*Z*Y^3 + (-2)*v^12*N^2*Z^3*Y^3 + v^12*N^2*Z^4*Y + (4)*v^12*N^2*Z^3*Y^2 + v^12*N^2*Z^2*Y^3 + (-4)*v^10*N^4*Z^3*Y + (-4)*v^10*N^4*Z^2*Y^2 + (2)*v^10*N^4*Z^2*Y + (4)*v^10*N^2*Z^4*Y + (2)*v^10*N^4*Z*Y^2 + (4)*v^10*N^2*Z^3*Y^2 + (-2)*v^10*N^2*Z^3*Y + (-2)*v^10*N^2*Z^2*Y^2 + (2)*v^8*N^4*Z^2*Y + (-1)*v^8*N^4*Z*Y + (-2)*v^8*N^2*Z^3*Y + v^8*N^2*Z^2*Y)
theorem common_factor (v N Y Z : K) : commonDenominator v N Y Z =
    (-1)*Y*Z*(2*Z-1)*N^2*v^8*(Z-N^2)*(v^2*Y-1)^2*(v^2*Z-1)^2 := by
  unfold commonDenominator
  ring

theorem common_ne (v N Y Z : K) (hOuter : ThirdSourceIndex811.Regular v N 1 Z)
    (hMoment : ThirdSourceMoments811.Regular v N Y) (hY : Y ≠ 0)
    (hFrame : 2*Z-1 ≠ 0) : commonDenominator v N Y Z ≠ 0 := by
  have hInterior : Z-N^2 ≠ 0 := by
    convert neg_ne_zero.mpr hOuter.interior using 1 <;> ring
  rw [common_factor]
  repeat' first | apply mul_ne_zero | apply pow_ne_zero | exact hY | exact hOuter.x3_ne |
    exact hOuter.v_ne | exact hOuter.N_ne | exact hFrame | exact hInterior |
    exact hMoment.self | exact hOuter.self | norm_num

#print axioms common_factor
#print axioms common_ne
end
end JonesRec.Holonomic.ThirdSourceTensorR2C4CommonGuard811
