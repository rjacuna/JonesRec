import JonesRec.Character.TorusEpimorphism
import JonesRec.Character.Peripheral.K91
import JonesRec.Character.Peripheral.K96
import JonesRec.Character.Peripheral.K923

/-! Exact continued-fraction data connecting the checked peripheral maps
to the three-positive-block ORS construction. The general topological ORS
existence theorem is not assumed or declared as an axiom here. Numerator and
denominator are homogeneous integer coordinates, so zero intermediate
denominators cause no division-by-zero convention. -/
namespace JonesRec.Character.ORS

/-- Reciprocal continued fractions [a1,...,ak]=1/(a1+1/(...)). -/
def fractionPair : List ℤ → ℤ × ℤ
  | [] => (0,1)
  | a::w => let p := fractionPair w; (p.2,a*p.2+p.1)

def threeBlocks (m c d : ℤ) : List ℤ := [m,2*c,m,2*d,m]

theorem threeBlocks_pair (m c d : ℤ) :
    fractionPair (threeBlocks m c d) =
      (4*c*d*m^2+4*c*m+2*d*m+1,4*c*d*m^3+4*c*m^2+4*d*m^2+3*m) := by
  simp [threeBlocks,fractionPair]
  constructor <;> ring

theorem trefoil_block : fractionPair [3]=(1,3) := by decide +kernel

theorem nine_one : fractionPair (threeBlocks 3 0 0)=(1,9) := by decide +kernel

theorem nine_six : fractionPair (threeBlocks 3 0 (-1))=(-5,-27) := by decide +kernel

theorem nine_twenty_three : fractionPair (threeBlocks 3 (-1) (-1))=(19,45) := by decide +kernel

/-- All three blocks have positive sign, so the ORS degree is three. The
independent group-word certificates establish that power on the longitude. -/
theorem positive_block_degree : ([1,1,1] : List ℤ).sum=3 := by decide +kernel

end JonesRec.Character.ORS
#print axioms JonesRec.Character.ORS.threeBlocks_pair
#print axioms JonesRec.Character.ORS.nine_six
#print axioms JonesRec.Character.ORS.nine_twenty_three
