import JonesRec.Holonomic.PhysicalSecondClass10PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass10MatrixBinding811
open JonesRec.Skein.K811PhysicalSecondLocal10Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix21_alias (v N Y Z : K) :
    originalNode21 v N Y Z = row02 v N Y Z 10 := by
  change p43 v N Y Z / p44 v N Y Z = value2 v N Y Z
  unfold p43 p44 value2 numerator2 denominator2
  congr 1 <;> ring
#print axioms matrix21_alias

theorem matrix33_alias (v N Y Z : K) :
    originalNode33 v N Y Z = row06 v N Y Z 10 := by
  change p67 v N Y Z / p68 v N Y Z = value9 v N Y Z
  unfold p67 p68 value9 numerator9 denominator9
  congr 1 <;> ring
#print axioms matrix33_alias

theorem matrix45_alias (v N Y Z : K) :
    originalNode45 v N Y Z = row08 v N Y Z 10 := by
  change p90 v N Y Z / p91 v N Y Z = value12 v N Y Z
  unfold p90 p91 value12 numerator12 denominator12
  congr 1 <;> ring
#print axioms matrix45_alias

theorem matrix61_alias (v N Y Z : K) :
    originalNode61 v N Y Z = row10 v N Y Z 10 := by
  change p127 v N Y Z / p128 v N Y Z = value13 v N Y Z
  unfold p127 p128 value13 numerator13 denominator13
  congr 1 <;> ring
#print axioms matrix61_alias

end JonesRec.Holonomic.PhysicalSecondClass10MatrixBinding811
