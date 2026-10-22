import JonesRec.SkeinUV.AffineNativeUV
import JonesRec.SkeinUV.ProducerUV
import JonesRec.SkeinUV.AffineBoundary
import JonesRec.SkeinUV.AffineSupport
import JonesRec.SkeinUV.ProjectionSweep
import JonesRec.SkeinUV.SweepBandIsotopy
import JonesRec.SkeinUV.SweepCrossingConvention
import JonesRec.SkeinUV.SweepLocal
import JonesRec.SkeinUV.SweepNative
import JonesRec.SkeinUV.RelativeTopology
import JonesRec.SkeinUV.ProjectionShear
import JonesRec.SkeinUV.PolygonMotion
import JonesRec.SkeinUV.BlockStraightening
import JonesRec.SkeinUV.ProducerNativeUV
import JonesRec.SkeinUV.AffineExportExamples
import JonesRec.SkeinUV.EncirclingExamples
import JonesRec.SkeinUV.DictionaryDescentExamples
import JonesRec.SkeinUV.DescentSerialization
import JonesRec.SkeinUV.ProductionAssemblyExamples
import JonesRec.SkeinUV.SerialAutomaticExamples
import JonesRec.SkeinUV.SerialCompositionExamples
import JonesRec.SkeinUV.SerialBoundary
import JonesRec.SkeinUV.MorseCompilerExamples
import JonesRec.SkeinUV.FusionSequenceExamples
import JonesRec.SkeinUV.AffineRacahNative
import JonesRec.SkeinUV.AffineRacahExamples
import JonesRec.SkeinUV.FuseLocalExamples
import JonesRec.SkeinUV.FuseLocalScalar
import JonesRec.SkeinUV.AffineExamples
import JonesRec.SkeinUV.ProductionTreeExamples
import JonesRec.SkeinUV.DescentExamples
import JonesRec.SkeinUV.GluingExamples
import JonesRec.SkeinUV.FramedColumns
import JonesRec.SkeinUV.Coefficients
import JonesRec.SkeinUV.Parity
import JonesRec.SkeinUV.Halving
import JonesRec.SkeinUV.Channels
import JonesRec.SkeinUV.Chamber
import JonesRec.SkeinUV.FactorialCancellation
import JonesRec.SkeinUV.QuantumFactorial
import JonesRec.SkeinUV.RuntimeFactorials
import JonesRec.SkeinUV.Scheduling
import JonesRec.SkeinUV.SlideReduction
import JonesRec.SkeinUV.Columns
import JonesRec.SkeinUV.Twist
import JonesRec.SkeinUV.EngineBridge
import JonesRec.SkeinUV.HVerification
import JonesRec.SkeinUV.RowNormalization
import JonesRec.SkeinUV.Semantics
import JonesRec.SkeinUV.PeripheralColumns
import JonesRec.SkeinUV.AnnihilationCertificate
import JonesRec.SkeinUV.CertificateExamples

/-! Small kernel-checked boundary fixtures. The universal specialization theorem,
not these examples alone, establishes the integer-color correspondence. -/
namespace JonesRec.SkeinUV

example : (⟨2, -1, 3⟩ : Label).evaluate 3 5 = 4 := by decide

example (A : ℚˣ) : Label.power A (A^(3 : ℤ)) (A^(5 : ℤ))
    (⟨2, -1, 3⟩ : Label) = A^(4 : ℤ) := by
  simpa [Label.evaluate] using
    Label.power_specialize A (⟨2, -1, 3⟩ : Label) 3 5

-- An inconsistent color binding cannot satisfy the theorem's hypothesis.
example : (⟨2, -1, 3⟩ : Label).evaluate 3 5 ≠ 5 := by decide

example (A : ℚˣ) : balanced A 0 = 0 := by simp [balanced]

example (A : ℚˣ) : balanced A 1 = 1 := by simp [balanced]

example : (⟨2, -4, 6⟩ : Label).SignAccepted := by
  exact ⟨⟨1, by decide⟩, ⟨-2, by decide⟩⟩

example : ¬ (⟨1, 0, 0⟩ : Label).SignAccepted := by
  norm_num [Label.SignAccepted]

example : (⟨2, -4, -6⟩ : Label).AllEven := by
  exact ⟨⟨1, by decide⟩, ⟨-2, by decide⟩, ⟨-3, by decide⟩⟩

example : ¬ (⟨2, 0, 1⟩ : Label).AllEven := by
  norm_num [Label.AllEven]

example : (⟨2, -4, -6⟩ : Label).half = ⟨1,-2,-3⟩ := by decide

example : channelSet 2 5 = {3,5,7} := by decide

example : ¬ IntegerAdmissible 2 5 4 := by
  rintro ⟨_,_,_,_,_,k,hk⟩
  omega

-- Positive lexicographic order need not hold outside the admitted chamber.
example : (⟨1,0,-100⟩ : Label).LexNonnegative := Or.inl (by decide)
example : (⟨1,0,-100⟩ : Label).evaluate 1 0 < 0 := by decide

example (A : ℚˣ) : quantumFactorial A 0 = 1 := quantumFactorial_zero A

example (A : ℚˣ) : quantumTail A 3 0 = 1 := by simp [quantumTail]

-- Without balanced exponents a common prefix cannot simply disappear.
example : ((2 : ℚ)*3)^(1 : ℤ) ≠ (3 : ℚ)^(1 : ℤ) := by norm_num

-- At the excluded denominator-zero point, the quotient and its balanced
-- Laurent continuation differ. The regularity hypothesis is essential.
example : genericQi (1 : ℚˣ) 1 1 (Label.constant 1) ≠ balanced (1 : ℚˣ) 1 := by
  norm_num [genericQi, Label.power, Label.add, Label.constant, balanced]

end JonesRec.SkeinUV
