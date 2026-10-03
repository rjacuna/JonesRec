import JonesRec.Holonomic.FirstK2RemainingRows811.Definitions

namespace JonesRec.Holonomic.FirstK2RemainingRows811.R0T0
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
theorem original_binding (v N Y Z : K) (h : ThirdSourceIndex811.Regular v N 1 Y)
    (hZ : Z ≠ 0) (hQ : v^2*N^2-1 ≠ 0) (hT : v^4*N^2-1 ≠ 0) (c : Fin 44) :
    originalRemaining v N Y Z 0 0 c=targetEntry v N Y Z 0 0 c := by
  have hminus := (split_color3 v N Y h).1
  have hplus := (split_color3 v N Y h).2
  have hY : Y-N^2 ≠ 0 := by convert neg_ne_zero.mpr h.interior using 1 <;> ring
  fin_cases c
  · change originalValue v N Y Z 1=FirstK2RankFour811.reducedCoefficients v N Y 0 0*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 1]
    simp [originalNumerator,factorDenominator,eval,originalNumerator1,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient0,FirstK2CoefficientRecipes811.numerator0,FirstK2CoefficientRecipes811.denominator_binding0,FirstK2CoefficientRecipes811.factorDenominator0]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 0*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 2=FirstK2RankFour811.reducedCoefficients v N Y 0 0*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 2]
    simp [originalNumerator,factorDenominator,eval,originalNumerator2,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient0,FirstK2CoefficientRecipes811.numerator0,FirstK2CoefficientRecipes811.denominator_binding0,FirstK2CoefficientRecipes811.factorDenominator0]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 0*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 3=FirstK2RankFour811.reducedCoefficients v N Y 0 1*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 3]
    simp [originalNumerator,factorDenominator,eval,originalNumerator3,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient1,FirstK2CoefficientRecipes811.numerator1,FirstK2CoefficientRecipes811.denominator_binding1,FirstK2CoefficientRecipes811.factorDenominator1]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 1*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 4=FirstK2RankFour811.reducedCoefficients v N Y 0 1*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 4]
    simp [originalNumerator,factorDenominator,eval,originalNumerator4,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient1,FirstK2CoefficientRecipes811.numerator1,FirstK2CoefficientRecipes811.denominator_binding1,FirstK2CoefficientRecipes811.factorDenominator1]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 1*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 5=FirstK2RankFour811.reducedCoefficients v N Y 0 2*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 5]
    simp [originalNumerator,factorDenominator,eval,originalNumerator5,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient2,FirstK2CoefficientRecipes811.numerator2,FirstK2CoefficientRecipes811.denominator_binding2,FirstK2CoefficientRecipes811.factorDenominator2]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 2*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 6=FirstK2RankFour811.reducedCoefficients v N Y 0 2*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 6]
    simp [originalNumerator,factorDenominator,eval,originalNumerator6,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient2,FirstK2CoefficientRecipes811.numerator2,FirstK2CoefficientRecipes811.denominator_binding2,FirstK2CoefficientRecipes811.factorDenominator2]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 2*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 3=FirstK2RankFour811.reducedCoefficients v N Y 0 3*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 3]
    simp [originalNumerator,factorDenominator,eval,originalNumerator3,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient3,FirstK2CoefficientRecipes811.numerator3,FirstK2CoefficientRecipes811.denominator_binding3,FirstK2CoefficientRecipes811.factorDenominator3]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 3*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 4=FirstK2RankFour811.reducedCoefficients v N Y 0 3*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 4]
    simp [originalNumerator,factorDenominator,eval,originalNumerator4,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient3,FirstK2CoefficientRecipes811.numerator3,FirstK2CoefficientRecipes811.denominator_binding3,FirstK2CoefficientRecipes811.factorDenominator3]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 3*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 7=FirstK2RankFour811.reducedCoefficients v N Y 0 4*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 7]
    simp [originalNumerator,factorDenominator,eval,originalNumerator7,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient4,FirstK2CoefficientRecipes811.numerator4,FirstK2CoefficientRecipes811.denominator_binding4,FirstK2CoefficientRecipes811.factorDenominator4]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 4*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 8=FirstK2RankFour811.reducedCoefficients v N Y 0 4*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 8]
    simp [originalNumerator,factorDenominator,eval,originalNumerator8,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient4,FirstK2CoefficientRecipes811.numerator4,FirstK2CoefficientRecipes811.denominator_binding4,FirstK2CoefficientRecipes811.factorDenominator4]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 4*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 3=FirstK2RankFour811.reducedCoefficients v N Y 0 5*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 3]
    simp [originalNumerator,factorDenominator,eval,originalNumerator3,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient5,FirstK2CoefficientRecipes811.numerator5,FirstK2CoefficientRecipes811.denominator_binding5,FirstK2CoefficientRecipes811.factorDenominator5]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 5*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 4=FirstK2RankFour811.reducedCoefficients v N Y 0 5*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 4]
    simp [originalNumerator,factorDenominator,eval,originalNumerator4,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient5,FirstK2CoefficientRecipes811.numerator5,FirstK2CoefficientRecipes811.denominator_binding5,FirstK2CoefficientRecipes811.factorDenominator5]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 5*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 9=FirstK2RankFour811.reducedCoefficients v N Y 0 6*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 9]
    simp [originalNumerator,factorDenominator,eval,originalNumerator9,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient6,FirstK2CoefficientRecipes811.numerator6,FirstK2CoefficientRecipes811.denominator_binding6,FirstK2CoefficientRecipes811.factorDenominator6]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 6*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 10=FirstK2RankFour811.reducedCoefficients v N Y 0 6*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 10]
    simp [originalNumerator,factorDenominator,eval,originalNumerator10,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient6,FirstK2CoefficientRecipes811.numerator6,FirstK2CoefficientRecipes811.denominator_binding6,FirstK2CoefficientRecipes811.factorDenominator6]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 6*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 11=FirstK2RankFour811.reducedCoefficients v N Y 0 7*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 11]
    simp [originalNumerator,factorDenominator,eval,originalNumerator11,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient7,FirstK2CoefficientRecipes811.numerator7,FirstK2CoefficientRecipes811.denominator_binding7,FirstK2CoefficientRecipes811.factorDenominator7]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 7*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 12=FirstK2RankFour811.reducedCoefficients v N Y 0 7*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 12]
    simp [originalNumerator,factorDenominator,eval,originalNumerator12,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient7,FirstK2CoefficientRecipes811.numerator7,FirstK2CoefficientRecipes811.denominator_binding7,FirstK2CoefficientRecipes811.factorDenominator7]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 7*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 13=FirstK2RankFour811.reducedCoefficients v N Y 0 8*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 13]
    simp [originalNumerator,factorDenominator,eval,originalNumerator13,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient8,FirstK2CoefficientRecipes811.numerator8,FirstK2CoefficientRecipes811.denominator_binding8,FirstK2CoefficientRecipes811.factorDenominator8]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 8*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 14=FirstK2RankFour811.reducedCoefficients v N Y 0 8*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 14]
    simp [originalNumerator,factorDenominator,eval,originalNumerator14,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient8,FirstK2CoefficientRecipes811.numerator8,FirstK2CoefficientRecipes811.denominator_binding8,FirstK2CoefficientRecipes811.factorDenominator8]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 8*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 15=FirstK2RankFour811.reducedCoefficients v N Y 0 9*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 15]
    simp [originalNumerator,factorDenominator,eval,originalNumerator15,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient9,FirstK2CoefficientRecipes811.numerator9,FirstK2CoefficientRecipes811.denominator_binding9,FirstK2CoefficientRecipes811.factorDenominator9]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 9*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 16=FirstK2RankFour811.reducedCoefficients v N Y 0 9*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 16]
    simp [originalNumerator,factorDenominator,eval,originalNumerator16,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
    all_goals simp only [FirstK2CoefficientRecipes811.coefficient9,FirstK2CoefficientRecipes811.numerator9,FirstK2CoefficientRecipes811.denominator_binding9,FirstK2CoefficientRecipes811.factorDenominator9]
    all_goals (try simp only [RankFourPrimitive811.gConst,RankFourPrimitive811.gSelf,
      RankFourPrimitiveBinding811.literalBirth,RankFourPrimitive811.literal_denominator,RankFourPrimitive811.common])
    all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior,hY,hZ,hQ,hT,hminus,hplus]
    all_goals ring
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 9*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 10*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 10*((-v*(v^2*Y*Z-1)/(Z*(v^2-1)^2))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 10*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*1)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
  · change originalValue v N Y Z 0=FirstK2RankFour811.reducedCoefficients v N Y 0 10*(((v^2*N^2-Y)*(v^2*N^2-Z)/(N^2*Y*Z*v*(v^2-1)^2*(v^6*N^4-1)))*0)
    unfold originalValue
    rw [denominator_binding v N Y Z 0]
    simp [originalNumerator,factorDenominator,eval,originalNumerator0,FirstK2RankFour811.reducedCoefficients,FirstK2CoefficientRecipes811.coefficientMatrix]
#print axioms original_binding
end
end JonesRec.Holonomic.FirstK2RemainingRows811.R0T0
