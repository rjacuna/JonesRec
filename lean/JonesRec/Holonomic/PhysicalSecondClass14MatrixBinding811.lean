import JonesRec.Holonomic.PhysicalSecondClass14PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass14MatrixBinding811
open JonesRec.Skein.K811PhysicalSecondLocal14Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix21_alias (v N Y Z : K) :
    originalNode21 v N Y Z = row02 v N Y Z 14 := by
  change p43 v N Y Z / p44 v N Y Z = value1 v N Y Z
  unfold p43 p44 value1 numerator1 denominator1
  congr 1 <;> ring
#print axioms matrix21_alias

theorem matrix33_alias (v N Y Z : K) :
    originalNode33 v N Y Z = row06 v N Y Z 14 := by
  change p68 v N Y Z / p69 v N Y Z = value10 v N Y Z
  unfold p68 p69 value10 numerator10 denominator10
  congr 1 <;> ring
#print axioms matrix33_alias

theorem matrix45_alias (v N Y Z : K) :
    originalNode45 v N Y Z = row12 v N Y Z 14 := by
  change p91 v N Y Z / p92 v N Y Z = value12 v N Y Z
  unfold p91 p92 value12 numerator12 denominator12
  congr 1 <;> ring
#print axioms matrix45_alias

theorem matrix61_alias (v N Y Z : K) :
    originalNode61 v N Y Z = row14 v N Y Z 14 := by
  change p130 v N Y Z / p131 v N Y Z = value13 v N Y Z
  unfold p130 p131 value13 numerator13 denominator13
  congr 1 <;> ring
#print axioms matrix61_alias

end JonesRec.Holonomic.PhysicalSecondClass14MatrixBinding811
