import JonesRec.Holonomic.PhysicalSecondClass06PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass06MatrixBinding811
open PhysicalSecondLocal06Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix24_alias (v N Y Z : K) :
    originalNode24 v N Y Z = row02 v N Y Z 6 := by
  change p52 v N Y Z / p53 v N Y Z = value1 v N Y Z
  unfold value1 p52 p53 numerator1 denominator1
  congr 1 <;> ring

theorem matrix36_alias (v N Y Z : K) :
    originalNode36 v N Y Z = row06 v N Y Z 6 := by
  change p77 v N Y Z / p78 v N Y Z = value8 v N Y Z
  unfold value8 p77 p78 numerator8 denominator8
  congr 1 <;> ring

#print axioms matrix24_alias
#print axioms matrix36_alias
end JonesRec.Holonomic.PhysicalSecondClass06MatrixBinding811
