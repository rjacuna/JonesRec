import JonesRec.Holonomic.PhysicalSecondClass38PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass38MatrixBinding811
open JonesRec.Skein.K811PhysicalSecondLocal38Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix14_alias (v N Y Z : K) :
    originalNode14 v N Y Z = row02 v N Y Z 38 := by
  change p20 v N Y Z / p21 v N Y Z = value6 v N Y Z
  unfold p20 p21 value6 numerator6 denominator6
  congr 1 <;> ring
#print axioms matrix14_alias
theorem matrix26_alias (v N Y Z : K) :
    originalNode26 v N Y Z = row18 v N Y Z 38 := by
  change p20 v N Y Z / p45 v N Y Z = value17 v N Y Z
  unfold p20 p45 value17 numerator17 denominator17
  congr 1 <;> ring
#print axioms matrix26_alias
theorem matrix38_alias (v N Y Z : K) :
    originalNode38 v N Y Z = row26 v N Y Z 38 := by
  change p68 v N Y Z / p45 v N Y Z = value20 v N Y Z
  unfold p68 p45 value20 numerator20 denominator20
  congr 1 <;> ring
#print axioms matrix38_alias
theorem matrix54_alias (v N Y Z : K) :
    originalNode54 v N Y Z = row38 v N Y Z 38 := by
  change p103 v N Y Z / p104 v N Y Z = value13 v N Y Z
  unfold p103 p104 value13 numerator13 denominator13
  congr 1 <;> ring
#print axioms matrix54_alias
end JonesRec.Holonomic.PhysicalSecondClass38MatrixBinding811
