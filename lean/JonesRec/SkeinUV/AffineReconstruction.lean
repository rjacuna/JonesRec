import JonesRec.SkeinUV.NativeDiagramSemantics
import JonesRec.SkeinUV.SharedGeometry

/-! Character reconstruction for all four jobs of the actual affine producer.
The source jobs, rows, and options come from its accepted public result.
No equality of a reported row with a native value is supplied as a premise. -/
namespace JonesRec.SkeinUV.Producer.Affine
open Polynomial RationalReplay RationalReplay.Wire Certificate
noncomputable section

/-- Retrieve the proof of successful production for the original source job. -/
def Result.sourceProduced {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) : (side : SourceSide) → (R.sourceJob side).Produced
  | .left => R.result.source.left
  | .right => R.result.source.right
  | .u => R.result.source.u
  | .v => R.result.source.v

@[simp] theorem Result.sourceProduced_rows {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) (side : SourceSide) :
    (R.sourceProduced side).rows=R.sourceRows side := by cases side <;> rfl

variable {K : Type*} [Field K] [CharZero K]

/-- The same coefficient embedding reconstructs all four symbolic jobs. -/
theorem Result.reconstructed_sources {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K)))
    (side : SourceSide) :
    (R.sourceRows side).map (ProductionPolynomial.realize A x)=
      (R.sourceJob side).reconstructedRows A u := by
  simpa only [R.sourceProduced_rows] using
    (R.sourceProduced side).canonical_reconstruction A x u hf hx

/-- Reflection is applied after reconstruction, exactly as in assembly.
The producer already included diagram framing; it is not applied a second time. -/
theorem Result.reflected_sources {I : Input} {ι : FormalField ≃+* FormalField}
    (R : Result I ι) (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K)))
    (reflection : K ≃+* K) (mirror : Bool) (side : SourceSide) :
    (R.sourceRows side).map (fun row => ProductionConvention.reflected reflection mirror
      (ProductionPolynomial.realize A x row))=
      ((R.sourceJob side).reconstructedRows A u).map
        (ProductionConvention.reflected reflection mirror) := by
  simpa only [List.map_map,Function.comp_def] using
    congrArg (List.map (ProductionConvention.reflected reflection mirror))
      (R.reconstructed_sources A x u hf hx side)

end
end JonesRec.SkeinUV.Producer.Affine

namespace JonesRec.SkeinUV.SharedGeometry
open Polynomial Producer Producer.Affine Producer.Certificate RationalReplay RationalReplay.Wire
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

/-- Full symbolic reconstruction and native specialization for one shared
geometry record. All four source jobs are tied to its original polygon sweeps. -/
theorem Production.reconstructed_native {g : Geometry} (p : Production g)
    {ι : FormalField ≃+* FormalField} (R : Result p.input ι)
    (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K))) :
    (∀ side, (R.sourceRows side).map (ProductionPolynomial.realize A x)=
      (R.sourceJob side).reconstructedRows A u) ∧
    (∀ side, (p.evaluation side).source.compile=some (R.sourceJob side)) ∧
    (∃ B : ℤ, ∀ b≥B, ∃ low : ℤ, ∀ a≥low, ∀ side : SourceSide,
      specializedRows (R.sourceRows side) a b=
        (p.evaluation side).marked.nativeValue
          ((p.evaluation side).reference-(p.evaluation side).projected)
          (p.evaluation side).count a b) :=
  ⟨R.reconstructed_sources A x u hf hx,p.compiled R,p.native R⟩

end
end JonesRec.SkeinUV.SharedGeometry
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.reconstructed_sources
#print axioms JonesRec.SkeinUV.Producer.Affine.Result.reflected_sources
#print axioms JonesRec.SkeinUV.SharedGeometry.Production.reconstructed_native
