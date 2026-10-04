import JonesRec.Holonomic.PhysicalSecondClass30PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass30MatrixBinding811
open JonesRec.Skein.K811PhysicalSecondLocal30Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix21_alias (v N Y Z : K) :
    originalNode21 v N Y Z = row02 v N Y Z 30 := by
  change p43 v N Y Z / p44 v N Y Z = value5 v N Y Z
  unfold p43 p44 value5 numerator5 denominator5
  congr 1 <;> ring
#print axioms matrix21_alias
theorem matrix33_alias (v N Y Z : K) :
    originalNode33 v N Y Z = row18 v N Y Z 30 := by
  change p68 v N Y Z / p69 v N Y Z = value16 v N Y Z
  unfold p68 p69 value16 numerator16 denominator16
  congr 1 <;> ring
#print axioms matrix33_alias
theorem matrix45_alias (v N Y Z : K) :
    originalNode45 v N Y Z = row22 v N Y Z 30 := by
  change p95 v N Y Z / p69 v N Y Z = value9 v N Y Z
  unfold p95 p69 value9 numerator9 denominator9
  congr 1 <;> ring
#print axioms matrix45_alias
theorem matrix45_row26_alias (v N Y Z : K) :
    originalNode45 v N Y Z = row26 v N Y Z 30 := by
  change p95 v N Y Z / p69 v N Y Z = value9 v N Y Z
  unfold p95 p69 value9 numerator9 denominator9
  congr 1 <;> ring
#print axioms matrix45_row26_alias
theorem matrix68_alias (v N Y Z : K) :
    originalNode68 v N Y Z = row28 v N Y Z 30 := by
  change p141 v N Y Z / p142 v N Y Z = value12 v N Y Z
  unfold p141 p142 value12 numerator12 denominator12
  congr 1 <;> ring
#print axioms matrix68_alias
theorem matrix84_alias (v N Y Z : K) :
    originalNode84 v N Y Z = row30 v N Y Z 30 := by
  change p180 v N Y Z / p181 v N Y Z = value13 v N Y Z
  unfold p180 p181 value13 numerator13 denominator13
  congr 1 <;> ring
#print axioms matrix84_alias
end JonesRec.Holonomic.PhysicalSecondClass30MatrixBinding811
