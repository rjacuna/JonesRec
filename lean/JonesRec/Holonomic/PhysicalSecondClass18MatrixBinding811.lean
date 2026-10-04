import JonesRec.Holonomic.PhysicalSecondClass18PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass18MatrixBinding811
open JonesRec.Skein.K811PhysicalSecondLocal18Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix24_alias (v N Y Z : K) :
    originalNode24 v N Y Z = row02 v N Y Z 18 := by
  change p52 v N Y Z / p53 v N Y Z = value3 v N Y Z
  unfold p52 p53 value3 numerator3 denominator3
  congr 1 <;> ring
#print axioms matrix24_alias
theorem matrix36_alias (v N Y Z : K) :
    originalNode36 v N Y Z = row18 v N Y Z 18 := by
  change p77 v N Y Z / p78 v N Y Z = value14 v N Y Z
  unfold p77 p78 value14 numerator14 denominator14
  congr 1 <;> ring
#print axioms matrix36_alias
theorem matrix48_alias (v N Y Z : K) :
    originalNode48 v N Y Z = row22 v N Y Z 18 := by
  change p104 v N Y Z / p105 v N Y Z = value7 v N Y Z
  unfold p104 p105 value7 numerator7 denominator7
  congr 1 <;> ring
#print axioms matrix48_alias
theorem matrix48_row26_alias (v N Y Z : K) :
    originalNode48 v N Y Z = row26 v N Y Z 18 := by
  change p104 v N Y Z / p105 v N Y Z = value7 v N Y Z
  unfold p104 p105 value7 numerator7 denominator7
  congr 1 <;> ring
#print axioms matrix48_row26_alias
end JonesRec.Holonomic.PhysicalSecondClass18MatrixBinding811
