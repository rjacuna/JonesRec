import JonesRec.Holonomic.PhysicalSecondClass42PrimitiveBinding811
import JonesRec.Holonomic.PhysicalSecondSelectedM811.Assembly
namespace JonesRec.Holonomic.PhysicalSecondClass42MatrixBinding811
open JonesRec.Skein.K811PhysicalSecondLocal42Data811 PhysicalSecondSelectedM811.Data
variable {K : Type*} [Field K]
theorem matrix21_alias (v N Y Z : K) :
    originalNode21 v N Y Z = row18 v N Y Z 42 := by
  change p43 v N Y Z / p44 v N Y Z = value18 v N Y Z
  unfold p43 p44 value18 numerator18 denominator18
  congr 1 <;> ring
#print axioms matrix21_alias
theorem matrix33_alias (v N Y Z : K) :
    originalNode33 v N Y Z = row40 v N Y Z 42 := by
  change p67 v N Y Z / p68 v N Y Z = value12 v N Y Z
  unfold p67 p68 value12 numerator12 denominator12
  congr 1 <;> ring
#print axioms matrix33_alias
theorem matrix49_alias (v N Y Z : K) :
    originalNode49 v N Y Z = row42 v N Y Z 42 := by
  change p110 v N Y Z / p111 v N Y Z = value13 v N Y Z
  unfold p110 p111 value13 numerator13 denominator13
  congr 1 <;> ring
#print axioms matrix49_alias
end JonesRec.Holonomic.PhysicalSecondClass42MatrixBinding811
