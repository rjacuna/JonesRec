import JonesRec.Holonomic.PhysicalSecondClass34PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass34MatrixBinding811
open JonesRec.Skein.K811PhysicalSecondLocal34Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix21_alias (v N Y Z : K) :
    originalNode21 v N Y Z = row02 v N Y Z 34 := by
  change p43 v N Y Z / p44 v N Y Z = value1 v N Y Z
  unfold p43 p44 value1 numerator1 denominator1
  congr 1 <;> ring
#print axioms matrix21_alias

theorem matrix33_alias (v N Y Z : K) :
    originalNode33 v N Y Z = row22 v N Y Z 34 := by
  change p70 v N Y Z / p71 v N Y Z = value10 v N Y Z
  unfold p70 p71 value10 numerator10 denominator10
  congr 1 <;> ring
#print axioms matrix33_alias

theorem matrix45_alias (v N Y Z : K) :
    originalNode45 v N Y Z = row32 v N Y Z 34 := by
  change p93 v N Y Z / p94 v N Y Z = value12 v N Y Z
  unfold p93 p94 value12 numerator12 denominator12
  congr 1 <;> ring
#print axioms matrix45_alias

theorem matrix61_alias (v N Y Z : K) :
    originalNode61 v N Y Z = row34 v N Y Z 34 := by
  change p133 v N Y Z / p134 v N Y Z = value13 v N Y Z
  unfold p133 p134 value13 numerator13 denominator13
  congr 1 <;> ring
#print axioms matrix61_alias

end JonesRec.Holonomic.PhysicalSecondClass34MatrixBinding811
