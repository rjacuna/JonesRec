import JonesRec.Holonomic.PhysicalSecondClass26PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass26MatrixBinding811
open JonesRec.Skein.K811PhysicalSecondLocal26Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix20_alias (v N Y Z : K) :
    originalNode20 v N Y Z = row02 v N Y Z 26 := by
  change p39 v N Y Z / p40 v N Y Z = value4 v N Y Z
  unfold p39 p40 value4 numerator4 denominator4
  congr 1 <;> ring
#print axioms matrix20_alias
theorem matrix32_alias (v N Y Z : K) :
    originalNode32 v N Y Z = row18 v N Y Z 26 := by
  change p39 v N Y Z / p64 v N Y Z = value15 v N Y Z
  unfold p39 p64 value15 numerator15 denominator15
  congr 1 <;> ring
#print axioms matrix32_alias
theorem matrix44_alias (v N Y Z : K) :
    originalNode44 v N Y Z = row26 v N Y Z 26 := by
  change p87 v N Y Z / p88 v N Y Z = value19 v N Y Z
  unfold p87 p88 value19 numerator19 denominator19
  congr 1 <;> ring
#print axioms matrix44_alias
end JonesRec.Holonomic.PhysicalSecondClass26MatrixBinding811
