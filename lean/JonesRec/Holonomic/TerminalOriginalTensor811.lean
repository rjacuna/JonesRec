import JonesRec.Holonomic.TerminalOriginalTensor811.Geometry
import JonesRec.Holonomic.TerminalOriginalTensor811.F0
import JonesRec.Holonomic.TerminalOriginalTensor811.F1
import JonesRec.Holonomic.TerminalOriginalTensor811.F2
import JonesRec.Holonomic.TerminalOriginalTensor811.F3
import JonesRec.Holonomic.TerminalOriginalTensor811.F4
import JonesRec.Holonomic.TerminalOriginalTensor811.F5
import JonesRec.Holonomic.TerminalOriginalTensor811.F6
import JonesRec.Holonomic.TerminalOriginalTensor811.F7
import JonesRec.Holonomic.TerminalOriginalTensor811.F8
import JonesRec.Holonomic.TerminalOriginalTensor811.F9
import JonesRec.Holonomic.TerminalOriginalTensor811.F10
import JonesRec.Holonomic.TerminalOriginalTensor811.F11
import JonesRec.Holonomic.TerminalOriginalTensor811.F12
import JonesRec.Holonomic.TerminalOriginalTensor811.F13
import JonesRec.Holonomic.TerminalOriginalTensor811.F14
import JonesRec.Holonomic.TerminalOriginalTensor811.F15
import JonesRec.Holonomic.TerminalOriginalTensor811.F16
import JonesRec.Holonomic.TerminalOriginalTensor811.F17
import JonesRec.Holonomic.TerminalOriginalTensor811.F18
import JonesRec.Holonomic.TerminalOriginalTensor811.F19
import JonesRec.Holonomic.TerminalOriginalTensor811.F20
import JonesRec.Holonomic.TerminalOriginalTensor811.F21
import JonesRec.Holonomic.TerminalOriginalTensor811.F22
import JonesRec.Holonomic.TerminalOriginalTensor811.F23
import JonesRec.Holonomic.TerminalOriginalTensor811.F24
import JonesRec.Holonomic.TerminalOriginalTensor811.F25
import JonesRec.Holonomic.TerminalOriginalTensor811.F26
import JonesRec.Holonomic.TerminalOriginalTensor811.F27
import JonesRec.Holonomic.TerminalOriginalTensor811.F28
import JonesRec.Holonomic.TerminalOriginalTensor811.F29
import JonesRec.Holonomic.TerminalOriginalTensor811.F30
import JonesRec.Holonomic.TerminalOriginalTensor811.F31
import JonesRec.Holonomic.TerminalOriginalTensor811.F32
import JonesRec.Holonomic.TerminalOriginalTensor811.F33
import JonesRec.Holonomic.TerminalOriginalTensor811.F34
import JonesRec.Holonomic.TerminalOriginalTensor811.F35
import JonesRec.Holonomic.TerminalOriginalTensor811.F36
import JonesRec.Holonomic.TerminalOriginalTensor811.F37
import JonesRec.Holonomic.TerminalOriginalTensor811.F38
import JonesRec.Holonomic.TerminalOriginalTensor811.F39
import JonesRec.Holonomic.TerminalOriginalTensor811.F40
import JonesRec.Holonomic.TerminalOriginalTensor811.F41
import JonesRec.Holonomic.TerminalOriginalTensor811.F42
import JonesRec.Holonomic.TerminalOriginalTensor811.F43
import JonesRec.Holonomic.TerminalOriginalTensor811.F44
import JonesRec.Holonomic.TerminalOriginalTensor811.F45
import JonesRec.Holonomic.TerminalOriginalTensor811.F46
import JonesRec.Holonomic.TerminalOriginalTensor811.F47
import JonesRec.Holonomic.TerminalOriginalTensor811.F48
import JonesRec.Holonomic.TerminalOriginalTensor811.F49
import JonesRec.Holonomic.TerminalOriginalTensor811.F50
import JonesRec.Holonomic.TerminalOriginalTensor811.F51
import JonesRec.Holonomic.TerminalOriginalScalar811

namespace JonesRec.Holonomic.TerminalOriginalTensor811
open Data TerminalOriginalScalar811.Data Geometry
export Geometry (scalarTensor tensor_geometry)
open TerminalFirstRecipes811 (Regular)
open SecondSourceTerminalSource811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem original_tensor_binding (v N Y Z : K) (h : Regular v N 1)
    (hA : lowerPole v N Z≠0) : originalMatrix v N Y Z=scalarTensor v N Z := by
  funext r c
  fin_cases r
  · fin_cases c
    · change originalValue0 v N Y Z=targetValue0 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F0.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue0 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue0 v N Y Z=targetValue0 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F0.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue0 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue1 v N Y Z=targetValue1 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F1.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue1 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue2 v N Y Z=targetValue2 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F2.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue2 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=targetValue0 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue3 v N Y Z=targetValue0 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F3.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue0 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue3 v N Y Z=targetValue0 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F3.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue1 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue4 v N Y Z=targetValue1 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F4.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue2 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue2 v N Y Z=targetValue2 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F2.fraction_binding v N Y Z h hA
  · fin_cases c
    · change originalValue5 v N Y Z=targetValue0 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F5.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue0 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue5 v N Y Z=targetValue0 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F5.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue0 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue6 v N Y Z=targetValue1 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F6.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue1 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue7 v N Y Z=targetValue2 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F7.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue2 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=targetValue0 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue8 v N Y Z=targetValue0 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F8.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue0 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue8 v N Y Z=targetValue0 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F8.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue1 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue9 v N Y Z=targetValue1 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F9.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue2 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue7 v N Y Z=targetValue2 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F7.fraction_binding v N Y Z h hA
  · fin_cases c
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change originalValue12 v N Y Z=targetValue4 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F12.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue4 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue13 v N Y Z=targetValue5 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F13.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue5 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue14 v N Y Z=targetValue6 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F14.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue6 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue15 v N Y Z=targetValue7 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F15.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue7 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue16 v N Y Z=targetValue8 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F16.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue8 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=targetValue4 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue17 v N Y Z=targetValue4 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F17.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue5 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue13 v N Y Z=targetValue5 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F13.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue6 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue18 v N Y Z=targetValue6 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F18.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue7 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue19 v N Y Z=targetValue7 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F19.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue8 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue16 v N Y Z=targetValue8 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F16.fraction_binding v N Y Z h hA
  · fin_cases c
    · change originalValue20 v N Y Z=targetValue4 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F20.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue4 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue21 v N Y Z=targetValue5 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F21.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue5 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue22 v N Y Z=targetValue6 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F22.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue6 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue23 v N Y Z=targetValue7 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F23.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue7 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue24 v N Y Z=targetValue8 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F24.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue8 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=targetValue4 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue25 v N Y Z=targetValue4 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F25.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue5 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue21 v N Y Z=targetValue5 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F21.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue6 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue26 v N Y Z=targetValue6 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F26.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue7 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue27 v N Y Z=targetValue7 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F27.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue8 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue24 v N Y Z=targetValue8 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F24.fraction_binding v N Y Z h hA
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue28 v N Y Z=targetValue9 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F28.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue9 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue29 v N Y Z=targetValue10 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F29.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue10 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue9 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue30 v N Y Z=targetValue9 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F30.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue10 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue29 v N Y Z=targetValue10 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F29.fraction_binding v N Y Z h hA
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue31 v N Y Z=targetValue9 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F31.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue9 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue32 v N Y Z=targetValue10 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F32.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue10 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue9 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue33 v N Y Z=targetValue9 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F33.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue10 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue32 v N Y Z=targetValue10 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F32.fraction_binding v N Y Z h hA
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue34 v N Y Z=targetValue11 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F34.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue11 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue35 v N Y Z=targetValue12 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F35.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue12 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue36 v N Y Z=targetValue13 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F36.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue13 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue37 v N Y Z=targetValue14 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F37.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue14 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue11 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue34 v N Y Z=targetValue11 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F34.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue12 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue38 v N Y Z=targetValue12 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F38.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue13 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue36 v N Y Z=targetValue13 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F36.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue14 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue37 v N Y Z=targetValue14 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F37.fraction_binding v N Y Z h hA
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue39 v N Y Z=targetValue11 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F39.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue11 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue40 v N Y Z=targetValue12 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F40.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue12 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue41 v N Y Z=targetValue13 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F41.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue13 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue42 v N Y Z=targetValue14 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F42.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue14 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue11 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue39 v N Y Z=targetValue11 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F39.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue12 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue43 v N Y Z=targetValue12 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F43.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue13 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue41 v N Y Z=targetValue13 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F41.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue14 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue42 v N Y Z=targetValue14 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F42.fraction_binding v N Y Z h hA
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue44 v N Y Z=targetValue15 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F44.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue15 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue45 v N Y Z=targetValue16 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F45.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue16 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue46 v N Y Z=targetValue17 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F46.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue17 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue15 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue47 v N Y Z=targetValue15 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F47.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue16 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue45 v N Y Z=targetValue16 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F45.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue17 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue46 v N Y Z=targetValue17 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F46.fraction_binding v N Y Z h hA
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue48 v N Y Z=targetValue15 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F48.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue15 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue49 v N Y Z=targetValue16 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F49.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue16 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue50 v N Y Z=targetValue17 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F50.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue17 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue15 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue51 v N Y Z=targetValue15 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F51.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue16 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue49 v N Y Z=targetValue16 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F49.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue17 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue50 v N Y Z=targetValue17 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F50.fraction_binding v N Y Z h hA
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*(1 : K)*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*(1 : K)*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue10 v N Y Z=targetValue3 v N*(1 : K)*(1 : K)
      simpa only [mul_one] using F10.fraction_binding v N Y Z h hA
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
  · fin_cases c
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=(0 : K)*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simp only [zero_mul,mul_zero]
    · change (0 : K)=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(0 : K)
      simp only [zero_mul,mul_zero]
    · change originalValue11 v N Y Z=targetValue3 v N*SecondSourceTerminalPoint811.positiveRatio v N Z*(1 : K)
      simpa only [mul_one] using F11.fraction_binding v N Y Z h hA
theorem original_canonical_binding (v N Y Z : K) (h : Regular v N 1)
    (hA : lowerPole v N Z≠0) :
    originalMatrix v N Y Z=serializedTerminalMatrix v N Z*
      TerminalFirstRecovery811.recoveryMatrix16x12 v N := by
  rw [original_tensor_binding v N Y Z h hA,tensor_geometry v N Z h]
#print axioms original_tensor_binding
#print axioms tensor_geometry
#print axioms original_canonical_binding
end
end JonesRec.Holonomic.TerminalOriginalTensor811
