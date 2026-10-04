import JonesRec.Holonomic.PhysicalSecondClass02PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass02MatrixBinding811
open PhysicalSecondLocal02Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix24_alias (v N Y Z : K) :
    originalNode24 v N Y Z = row02 v N Y Z 2 := by
  change p52 v N Y Z / p53 v N Y Z = value0 v N Y Z
  unfold value0 p52 p53 numerator0 denominator0
  congr 1 <;> ring

theorem matrix36_alias (v N Y Z : K) :
    originalNode36 v N Y Z = row06 v N Y Z 2 := by
  change p76 v N Y Z / p77 v N Y Z = value7 v N Y Z
  unfold value7 p76 p77 numerator7 denominator7
  congr 1 <;> ring

#print axioms matrix24_alias
#print axioms matrix36_alias
end JonesRec.Holonomic.PhysicalSecondClass02MatrixBinding811
