import JonesRec.SkeinUV.ProjectionSweep
import JonesRec.SkeinUV.MorseCompiler

/-! Match compile_morse's left-over sign and its one-based object position
with the native TL generator. Oriented writhe is not the generator sign. -/
namespace JonesRec.SkeinUV.SweepCrossingConvention
open JonesRec.TLC
noncomputable section
universe u
variable {K : Type*} [Field K]

/-- Source p+1 counts objects. Native p is the total strand width preceding
those objects, hence the sum of the left-hand cable colors. -/
theorem object_position (left right : List ℕ) (a b : ℕ) (sign : Bool) :
    (Morse.Action.crossing left a b right sign).event=.crossing (left.length+1) sign := rfl

/-- The left-over unit crossing is A id + A^-1 e, and the right-over unit
crossing is A^-1 id + A e. The overpass is read from actual y coordinates. -/
theorem geometric_unit_crossing (T : TLCat.{u} K) (A : K)
    (left right : Projection.Segment) (z : ℚ) (n p : ℕ) (fit : p+1+1≤n) :
    (Morse.Code.crossing n p 1 1 (Projection.overFirst left right z) fit).eval T A =
      if (Projection.atHeight left.start left.finish z).2.1>
          (Projection.atHeight right.start right.finish z).2.1 then
        A • T.id n+A⁻¹ • T.e n (p+1)
      else A⁻¹ • T.id n+A • T.e n (p+1) := by
  have unit (B : K) : T.Xab B n p 1 1 = T.X B n (p+1) := by
    simp [TLCat.Xab,TLCat.sOver]
  change T.Xab (if Projection.overFirst left right z then A else A⁻¹) n p 1 1 = _
  rw [unit]
  by_cases h : (Projection.atHeight left.start left.finish z).2.1>
      (Projection.atHeight right.start right.finish z).2.1
  · simp [Projection.overFirst,h,TLCat.X,T.one_def]
  · simp [Projection.overFirst,h,TLCat.X,T.one_def]

/-- Changing the overpass chooses the inverse elementary crossing under the
usual Kauffman loop parameter, independently of oriented strand directions. -/
theorem opposite_overpass_inverse (T : TLCat.{u} K) (A : K) (hA : A≠0)
    (hδA : T.HδB A) (n p : ℕ) (fit : p+2≤n) :
    T.X A n (p+1)*T.X A⁻¹ n (p+1)=T.id n :=
  T.X_mul_X_inv hA hδA n (p+1) (by omega) (by omega)

end
end JonesRec.SkeinUV.SweepCrossingConvention
#print axioms JonesRec.SkeinUV.SweepCrossingConvention.geometric_unit_crossing
#print axioms JonesRec.SkeinUV.SweepCrossingConvention.opposite_overpass_inverse
