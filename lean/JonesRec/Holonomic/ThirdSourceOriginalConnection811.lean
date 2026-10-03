import JonesRec.Holonomic.ThirdSourceIndex811

/-! Literal original third44 coefficients, with their canceled fraction pairs
and every original component denominator retained. Source SHA256:
57ea1590de5ae9cb20db39c9bb96ff3b5db729f4ce438787219921229b10f1aa.
The exact source is the ten incident volume quadruples and genuine born1
child quadruple. These identities assert only strict third-index transport. -/
namespace JonesRec.Holonomic.ThirdSourceOriginalConnection811
open ThirdSourceIndex811 ThirdSourceTailTransport811 ThirdEndpointBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def sparseCoordinates  : Fin 9 → Fin 4 × Fin 4 :=
  ![
    (0,0),
    (0,1),
    (0,2),
    (0,3),
    (1,1),
    (1,3),
    (2,2),
    (2,3),
    (3,3)]

def literalNumerator (v N X2 X3 : K) : Fin 9 → K :=
  ![
    ((-v^2*N^2*X3+v^4*N^2*X2*X3^2) : K),
    (((v^10*N^6*X3^3+-v^12*N^6*X2*X3^4)+(-v^12*N^8*X3^2+v^14*N^8*X2*X3^3)) : K),
    (((X2*X3+-v^2*N^2*X3)+(-v^2*N^2*X2+v^4*N^4)) : K),
    (((-v^8*N^4*X2*X3^3+(v^10*N^6*X3^3+2*v^10*N^6*X2*X3^2))+(-2*v^12*N^8*X3^2+(-v^12*N^8*X2*X3+v^14*N^10*X3))) : K),
    (((-X3^2+v^2*X2*X3^3)+(v^2*N^2*X3+-v^4*N^2*X2*X3^2)) : K),
    (((X2*X3^2+(-v^2*N^2*X3^2+-2*v^2*N^2*X2*X3))+(2*v^4*N^4*X3+(v^4*N^4*X2+-v^6*N^6))) : K),
    ((-X3+v^2*N^2) : K),
    ((v^8*N^4*X3^3+(-2*v^10*N^6*X3^2+v^12*N^8*X3)) : K),
    (((X3^2+(-2*v^2*N^2*X3+-v^4*N^2*X3^3))+(v^4*N^4+(2*v^6*N^4*X3^2+-v^8*N^6*X3))) : K)]

def rootedLiteralNumerator (v N V2 V3 : K) : Fin 9 → K :=
  ![
    ((-v^2*N^2*V3^2+v^4*N^2*V2^2*V3^4) : K),
    (((v^10*N^6*V3^6+-v^12*N^6*V2^2*V3^8)+(-v^12*N^8*V3^4+v^14*N^8*V2^2*V3^6)) : K),
    (((V2^2*V3^2+-v^2*N^2*V3^2)+(-v^2*N^2*V2^2+v^4*N^4)) : K),
    (((-v^8*N^4*V2^2*V3^6+(v^10*N^6*V3^6+2*v^10*N^6*V2^2*V3^4))+(-2*v^12*N^8*V3^4+(-v^12*N^8*V2^2*V3^2+v^14*N^10*V3^2))) : K),
    (((-V3^4+v^2*V2^2*V3^6)+(v^2*N^2*V3^2+-v^4*N^2*V2^2*V3^4)) : K),
    (((V2^2*V3^4+(-v^2*N^2*V3^4+-2*v^2*N^2*V2^2*V3^2))+(2*v^4*N^4*V3^2+(v^4*N^4*V2^2+-v^6*N^6))) : K),
    ((-V3^2+v^2*N^2) : K),
    ((v^8*N^4*V3^6+(-2*v^10*N^6*V3^4+v^12*N^8*V3^2)) : K),
    (((V3^4+(-2*v^2*N^2*V3^2+-v^4*N^2*V3^6))+(v^4*N^4+(2*v^6*N^4*V3^4+-v^8*N^6*V3^2))) : K)]

def literalDenominator (v N X2 X3 : K) : Fin 9 → K :=
  ![
    ((((-X2*X3+N^2*X2)+(2*v^2*X2*X3^2+(-2*v^2*N^2*X2*X3+-v^4*X2*X3^3)))+((2*v^4*N^2*X2*X3^2+(-v^4*N^4*X2*X3+-2*v^6*N^2*X2*X3^3))+(2*v^6*N^4*X2*X3^2+(v^8*N^2*X2*X3^4+-v^8*N^4*X2*X3^3)))) : K),
    (((((X2*X3+-N^2*X2)+(-2*v^2*X2*X3^2+(2*v^2*N^2*X2*X3+v^4*X2*X3^3)))+((-2*v^4*N^2*X2*X3^2+(v^4*N^4*X2*X3+2*v^6*N^2*X2*X3^3))+(-v^6*N^4*X2*X3+(-2*v^6*N^4*X2*X3^2+v^6*N^6*X2))))+(((-v^8*N^2*X2*X3^4+2*v^8*N^4*X2*X3^2)+(v^8*N^4*X2*X3^3+(-2*v^8*N^6*X2*X3+-v^10*N^4*X2*X3^3)))+((2*v^10*N^6*X2*X3^2+(-v^10*N^8*X2*X3+-2*v^12*N^6*X2*X3^3))+(2*v^12*N^8*X2*X3^2+(v^14*N^6*X2*X3^4+-v^14*N^8*X2*X3^3))))) : K),
    (((((-X2*X3+N^2*X2)+(2*v^2*X2*X3^2+(-2*v^2*N^2*X2*X3+-v^4*X2*X3^3)))+((2*v^4*N^2*X2*X3^2+(-v^4*N^4*X2*X3+-2*v^6*N^2*X2*X3^3))+(v^6*N^4*X2*X3+(2*v^6*N^4*X2*X3^2+-v^6*N^6*X2))))+(((v^8*N^2*X2*X3^4+-2*v^8*N^4*X2*X3^2)+(-v^8*N^4*X2*X3^3+(2*v^8*N^6*X2*X3+v^10*N^4*X2*X3^3)))+((-2*v^10*N^6*X2*X3^2+(v^10*N^8*X2*X3+2*v^12*N^6*X2*X3^3))+(-2*v^12*N^8*X2*X3^2+(-v^14*N^6*X2*X3^4+v^14*N^8*X2*X3^3))))) : K),
    ((((((X2*X3+-N^2*X2)+(-2*v^2*X2*X3^2+2*v^2*N^2*X2*X3))+((v^4*X2*X3^3+-2*v^4*N^2*X2*X3^2)+(v^4*N^4*X2*X3+2*v^6*N^2*X2*X3^3)))+(((-2*v^6*N^4*X2*X3+-2*v^6*N^4*X2*X3^2)+(2*v^6*N^6*X2+-v^8*N^2*X2*X3^4))+((4*v^8*N^4*X2*X3^2+v^8*N^4*X2*X3^3)+(-4*v^8*N^6*X2*X3+-2*v^10*N^4*X2*X3^3))))+((((4*v^10*N^6*X2*X3^2+-2*v^10*N^8*X2*X3)+(-4*v^12*N^6*X2*X3^3+v^12*N^8*X2*X3))+((4*v^12*N^8*X2*X3^2+-v^12*N^10*X2)+(2*v^14*N^6*X2*X3^4+-2*v^14*N^8*X2*X3^2)))+(((-2*v^14*N^8*X2*X3^3+2*v^14*N^10*X2*X3)+(v^16*N^8*X2*X3^3+-2*v^16*N^10*X2*X3^2))+((v^16*N^12*X2*X3+2*v^18*N^10*X2*X3^3)+(-2*v^18*N^12*X2*X3^2+(-v^20*N^10*X2*X3^4+v^20*N^12*X2*X3^3)))))) : K),
    (((X2*X3+(-N^2*X2+-2*v^2*X2*X3^2))+(2*v^2*N^2*X2*X3+(v^4*X2*X3^3+-v^4*N^2*X2*X3^2))) : K),
    ((((v^2*N^2*X2*X3+(-v^2*N^4*X2+-2*v^4*N^2*X2*X3^2))+(2*v^4*N^4*X2*X3+(v^6*N^2*X2*X3^3+-v^6*N^4*X2*X3^2)))+((-v^8*N^6*X2*X3+(v^8*N^8*X2+2*v^10*N^6*X2*X3^2))+(-2*v^10*N^8*X2*X3+(-v^12*N^6*X2*X3^3+v^12*N^8*X2*X3^2)))) : K),
    (((-X3+(N^2+2*v^2*X3^2))+(-2*v^2*N^2*X3+(-v^4*X3^3+v^4*N^2*X3^2))) : K),
    ((((X3+(-N^2+-2*v^2*X3^2))+(2*v^2*N^2*X3+(v^4*X3^3+-v^4*N^2*X3^2)))+((-v^6*N^4*X3+(v^6*N^6+2*v^8*N^4*X3^2))+(-2*v^8*N^6*X3+(-v^10*N^4*X3^3+v^10*N^6*X3^2)))) : K),
    (((-v^2*N^2*X3+(v^2*N^4+2*v^4*N^2*X3^2))+(-2*v^4*N^4*X3+(-v^6*N^2*X3^3+v^6*N^4*X3^2))) : K)]

def rootedLiteralDenominator (v N V2 V3 : K) : Fin 9 → K :=
  ![
    ((((-V2^2*V3^2+N^2*V2^2)+(2*v^2*V2^2*V3^4+(-2*v^2*N^2*V2^2*V3^2+-v^4*V2^2*V3^6)))+((2*v^4*N^2*V2^2*V3^4+(-v^4*N^4*V2^2*V3^2+-2*v^6*N^2*V2^2*V3^6))+(2*v^6*N^4*V2^2*V3^4+(v^8*N^2*V2^2*V3^8+-v^8*N^4*V2^2*V3^6)))) : K),
    (((((V2^2*V3^2+-N^2*V2^2)+(-2*v^2*V2^2*V3^4+(2*v^2*N^2*V2^2*V3^2+v^4*V2^2*V3^6)))+((-2*v^4*N^2*V2^2*V3^4+(v^4*N^4*V2^2*V3^2+2*v^6*N^2*V2^2*V3^6))+(-v^6*N^4*V2^2*V3^2+(-2*v^6*N^4*V2^2*V3^4+v^6*N^6*V2^2))))+(((-v^8*N^2*V2^2*V3^8+2*v^8*N^4*V2^2*V3^4)+(v^8*N^4*V2^2*V3^6+(-2*v^8*N^6*V2^2*V3^2+-v^10*N^4*V2^2*V3^6)))+((2*v^10*N^6*V2^2*V3^4+(-v^10*N^8*V2^2*V3^2+-2*v^12*N^6*V2^2*V3^6))+(2*v^12*N^8*V2^2*V3^4+(v^14*N^6*V2^2*V3^8+-v^14*N^8*V2^2*V3^6))))) : K),
    (((((-V2^2*V3^2+N^2*V2^2)+(2*v^2*V2^2*V3^4+(-2*v^2*N^2*V2^2*V3^2+-v^4*V2^2*V3^6)))+((2*v^4*N^2*V2^2*V3^4+(-v^4*N^4*V2^2*V3^2+-2*v^6*N^2*V2^2*V3^6))+(v^6*N^4*V2^2*V3^2+(2*v^6*N^4*V2^2*V3^4+-v^6*N^6*V2^2))))+(((v^8*N^2*V2^2*V3^8+-2*v^8*N^4*V2^2*V3^4)+(-v^8*N^4*V2^2*V3^6+(2*v^8*N^6*V2^2*V3^2+v^10*N^4*V2^2*V3^6)))+((-2*v^10*N^6*V2^2*V3^4+(v^10*N^8*V2^2*V3^2+2*v^12*N^6*V2^2*V3^6))+(-2*v^12*N^8*V2^2*V3^4+(-v^14*N^6*V2^2*V3^8+v^14*N^8*V2^2*V3^6))))) : K),
    ((((((V2^2*V3^2+-N^2*V2^2)+(-2*v^2*V2^2*V3^4+2*v^2*N^2*V2^2*V3^2))+((v^4*V2^2*V3^6+-2*v^4*N^2*V2^2*V3^4)+(v^4*N^4*V2^2*V3^2+2*v^6*N^2*V2^2*V3^6)))+(((-2*v^6*N^4*V2^2*V3^2+-2*v^6*N^4*V2^2*V3^4)+(2*v^6*N^6*V2^2+-v^8*N^2*V2^2*V3^8))+((4*v^8*N^4*V2^2*V3^4+v^8*N^4*V2^2*V3^6)+(-4*v^8*N^6*V2^2*V3^2+-2*v^10*N^4*V2^2*V3^6))))+((((4*v^10*N^6*V2^2*V3^4+-2*v^10*N^8*V2^2*V3^2)+(-4*v^12*N^6*V2^2*V3^6+v^12*N^8*V2^2*V3^2))+((4*v^12*N^8*V2^2*V3^4+-v^12*N^10*V2^2)+(2*v^14*N^6*V2^2*V3^8+-2*v^14*N^8*V2^2*V3^4)))+(((-2*v^14*N^8*V2^2*V3^6+2*v^14*N^10*V2^2*V3^2)+(v^16*N^8*V2^2*V3^6+-2*v^16*N^10*V2^2*V3^4))+((v^16*N^12*V2^2*V3^2+2*v^18*N^10*V2^2*V3^6)+(-2*v^18*N^12*V2^2*V3^4+(-v^20*N^10*V2^2*V3^8+v^20*N^12*V2^2*V3^6)))))) : K),
    (((V2^2*V3^2+(-N^2*V2^2+-2*v^2*V2^2*V3^4))+(2*v^2*N^2*V2^2*V3^2+(v^4*V2^2*V3^6+-v^4*N^2*V2^2*V3^4))) : K),
    ((((v^2*N^2*V2^2*V3^2+(-v^2*N^4*V2^2+-2*v^4*N^2*V2^2*V3^4))+(2*v^4*N^4*V2^2*V3^2+(v^6*N^2*V2^2*V3^6+-v^6*N^4*V2^2*V3^4)))+((-v^8*N^6*V2^2*V3^2+(v^8*N^8*V2^2+2*v^10*N^6*V2^2*V3^4))+(-2*v^10*N^8*V2^2*V3^2+(-v^12*N^6*V2^2*V3^6+v^12*N^8*V2^2*V3^4)))) : K),
    (((-V3^2+(N^2+2*v^2*V3^4))+(-2*v^2*N^2*V3^2+(-v^4*V3^6+v^4*N^2*V3^4))) : K),
    ((((V3^2+(-N^2+-2*v^2*V3^4))+(2*v^2*N^2*V3^2+(v^4*V3^6+-v^4*N^2*V3^4)))+((-v^6*N^4*V3^2+(v^6*N^6+2*v^8*N^4*V3^4))+(-2*v^8*N^6*V3^2+(-v^10*N^4*V3^6+v^10*N^6*V3^4)))) : K),
    (((-v^2*N^2*V3^2+(v^2*N^4+2*v^4*N^2*V3^4))+(-2*v^4*N^4*V3^2+(-v^6*N^2*V3^6+v^6*N^4*V3^4))) : K)]

def compactNumerator (v N X2 X3 : K) : Fin 9 → K :=
  ![
    ((X3)*(N)^2*(v)^2*((-1+v^2*X2*X3)) : K),
    (-(X3)^2*(N)^6*(v)^10*((X3+-v^2*N^2))*((-1+v^2*X2*X3)) : K),
    (((X3+-v^2*N^2))*((X2+-v^2*N^2)) : K),
    (-(X3)*(N)^4*(v)^8*((X2+-v^2*N^2))*((X3+-v^2*N^2))^2 : K),
    ((X3)*((X3+-v^2*N^2))*((-1+v^2*X2*X3)) : K),
    (((X2+-v^2*N^2))*((X3+-v^2*N^2))^2 : K),
    (-((X3+-v^2*N^2)) : K),
    ((X3)*(N)^4*(v)^8*((X3+-v^2*N^2))^2 : K),
    (-((X3+-v^2*N^2))^2*((-1+v^4*N^2*X3)) : K)]

def compactDenominator (v N X2 X3 : K) : Fin 9 → K :=
  ![
    (-X2*(N^2-X3)*(v^2*X3-1)^2*(v^4*N^2*X3-1) : K),
    (-X2*(N^2-X3)*(v^2*X3-1)^2*(v^6*N^4-1)*(v^4*N^2*X3-1) : K),
    (X2*(N^2-X3)*(v^2*X3-1)^2*(v^6*N^4-1)*(v^4*N^2*X3-1) : K),
    (X2*(N^2-X3)*(v^2*X3-1)^2*(v^6*N^4-1)^2*(v^4*N^2*X3-1) : K),
    (-X2*(N^2-X3)*(v^2*X3-1)^2 : K),
    (X2*N^2*v^2*(N^2-X3)*(v^2*X3-1)^2*(v^6*N^4-1) : K),
    ((N^2-X3)*(v^2*X3-1)^2 : K),
    ((N^2-X3)*(v^2*X3-1)^2*(v^6*N^4-1) : K),
    (N^2*v^2*(N^2-X3)*(v^2*X3-1)^2 : K)]

theorem literal_factor_binding (v N X2 X3 : K) (s : Fin 9) :
    literalNumerator v N X2 X3 s=compactNumerator v N X2 X3 s ∧
    literalDenominator v N X2 X3 s=compactDenominator v N X2 X3 s := by
  constructor <;> fin_cases s <;>
    simp [literalNumerator,literalDenominator,compactNumerator,compactDenominator] <;> ring

theorem rooted_literal_binding (v N V2 V3 : K) (s : Fin 9) :
    rootedLiteralNumerator v N V2 V3 s=literalNumerator v N (V2^2) (V3^2) s ∧
    rootedLiteralDenominator v N V2 V3 s=literalDenominator v N (V2^2) (V3^2) s := by
  constructor <;> fin_cases s <;>
    simp [rootedLiteralNumerator,rootedLiteralDenominator,literalNumerator,literalDenominator,← pow_mul]

theorem literal_denominators_ne (v N X2 X3 : K) (h : Regular v N X2 X3) (s : Fin 9) :
    literalDenominator v N X2 X3 s ≠ 0 := by
  rw [(literal_factor_binding v N X2 X3 s).2]
  fin_cases s <;> simp [compactDenominator,mul_ne_zero,h.v_ne,h.N_ne,h.x2_ne,
    h.self,h.mixed,h.interior,h.color3]

def literalFraction (v N X2 X3 : K) (s : Fin 9) : K :=
  literalNumerator v N X2 X3 s/literalDenominator v N X2 X3 s

theorem literal_fraction_binding (v N X2 X3 : K) (h : Regular v N X2 X3) (s : Fin 9) :
    literalFraction v N X2 X3 s=flatTail v N X2 X3 (sparseCoordinates s).1 (sparseCoordinates s).2 := by
  unfold literalFraction
  rw [(literal_factor_binding v N X2 X3 s).1,(literal_factor_binding v N X2 X3 s).2]
  have hd (i : Fin 9) : compactDenominator v N X2 X3 i ≠ 0 := by
    rw [← (literal_factor_binding v N X2 X3 i).2]
    exact literal_denominators_ne v N X2 X3 h i
  fin_cases s
  · change compactNumerator v N X2 X3 0/compactDenominator v N X2 X3 0 =
      indexFactor v N X3*(-v*(v^2*X3*X2-1)/(X2*(v^2-1)^2))*(-v/(X3*(v^2-1)^2))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 0)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring
  · change compactNumerator v N X2 X3 1/compactDenominator v N X2 X3 1 =
      indexFactor v N X3*(-v*(v^2*X3*X2-1)/(X2*(v^2-1)^2))*(-N^4*v^9*(v^2*N^2-X3)/((v^2-1)^2*(v^6*N^4-1)))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 1)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring
  · change compactNumerator v N X2 X3 2/compactDenominator v N X2 X3 2 =
      indexFactor v N X3*((v^2*N^2-X3)*(v^2*N^2-X2)/(N^2*X3*X2*v*(v^2-1)^2*(v^6*N^4-1)))*(-v/(X3*(v^2-1)^2))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 2)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring
  · change compactNumerator v N X2 X3 3/compactDenominator v N X2 X3 3 =
      indexFactor v N X3*((v^2*N^2-X3)*(v^2*N^2-X2)/(N^2*X3*X2*v*(v^2-1)^2*(v^6*N^4-1)))*(-N^4*v^9*(v^2*N^2-X3)/((v^2-1)^2*(v^6*N^4-1)))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 3)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring
  · change compactNumerator v N X2 X3 4/compactDenominator v N X2 X3 4 =
      indexFactor v N X3*(-v*(v^2*X3*X2-1)/(X2*(v^2-1)^2))*((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 4)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring
  · change compactNumerator v N X2 X3 5/compactDenominator v N X2 X3 5 =
      indexFactor v N X3*((v^2*N^2-X3)*(v^2*N^2-X2)/(N^2*X3*X2*v*(v^2-1)^2*(v^6*N^4-1)))*((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 5)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring
  · change compactNumerator v N X2 X3 6/compactDenominator v N X2 X3 6 =
      indexFactor v N X3*((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))*(-v/(X3*(v^2-1)^2))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 6)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring
  · change compactNumerator v N X2 X3 7/compactDenominator v N X2 X3 7 =
      indexFactor v N X3*((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))*(-N^4*v^9*(v^2*N^2-X3)/((v^2-1)^2*(v^6*N^4-1)))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 7)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring
  · change compactNumerator v N X2 X3 8/compactDenominator v N X2 X3 8 =
      indexFactor v N X3*((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))*((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))
    unfold indexFactor
    rw [div_mul_div_comm,div_mul_div_comm]
    apply (div_eq_div_iff (hd 8)
      (by simp [h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior])).2
    dsimp only [compactNumerator,compactDenominator,Matrix.cons_val]
    ring

def originalTail4 (v N X2 X3 : K) : Matrix (Fin 4) (Fin 4) K :=
  !![literalFraction v N X2 X3 0,literalFraction v N X2 X3 1,
      literalFraction v N X2 X3 2,literalFraction v N X2 X3 3;
     0,literalFraction v N X2 X3 4,0,literalFraction v N X2 X3 5;
     0,0,literalFraction v N X2 X3 6,literalFraction v N X2 X3 7;
     0,0,0,literalFraction v N X2 X3 8]

theorem original_tail_binding (v N X2 X3 : K) (h : Regular v N X2 X3) :
    originalTail4 v N X2 X3=flatTail v N X2 X3 := by
  have hb := literal_fraction_binding v N X2 X3 h
  ext t d
  fin_cases t <;> fin_cases d <;>
    simp [originalTail4,hb,sparseCoordinates,flatTail,nodeFlat,leafFlat,
      ChannelState811.upper,Boundary13State811.tailBits]

def originalNodeDenominator (v N V2 V3 : K) : Fin 3 → K :=
  ![
    ((-V2^2+(2*v^2*V2^2+-v^4*V2^2)) : K),
    (((-v*N^2*V2^2*V3^2+(2*v^3*N^2*V2^2*V3^2+-v^5*N^2*V2^2*V3^2))+(v^7*N^6*V2^2*V3^2+(-2*v^9*N^6*V2^2*V3^2+v^11*N^6*V2^2*V3^2))) : K),
    ((v*N^2*V3^2+(-2*v^3*N^2*V3^2+v^5*N^2*V3^2)) : K)]

def originalLeafDenominator (v N _V2 V3 : K) : Fin 3 → K :=
  ![
    ((V3^2+(-2*v^2*V3^2+v^4*V3^2)) : K),
    (((-1+(2*v^2+-v^4))+(v^6*N^4+(-2*v^8*N^4+v^10*N^4))) : K),
    ((v*N^2*V3^2+(-2*v^3*N^2*V3^2+v^5*N^2*V3^2)) : K)]

theorem original_node_denominators_ne (v N V2 V3 : K) (h : Regular v N (V2^2) (V3^2))
    (s : Fin 3) : originalNodeDenominator v N V2 V3 s ≠ 0 := by
  have hf : originalNodeDenominator v N V2 V3 s =
    ![-V2^2*(v^2-1)^2, v*N^2*V2^2*V3^2*(v^2-1)^2*(v^6*N^4-1), v*N^2*V3^2*(v^2-1)^2] s := by
    fin_cases s <;> simp [originalNodeDenominator] <;> ring
  rw [hf]
  fin_cases s <;> simp [mul_ne_zero,h.v_ne,h.N_ne,h.x2_ne,h.x3_ne,h.quantum,h.color3]

theorem original_leaf_denominators_ne (v N V2 V3 : K) (h : Regular v N (V2^2) (V3^2))
    (s : Fin 3) : originalLeafDenominator v N V2 V3 s ≠ 0 := by
  have hf : originalLeafDenominator v N V2 V3 s =
    ![V3^2*(v^2-1)^2, (v^2-1)^2*(v^6*N^4-1), v*N^2*V3^2*(v^2-1)^2] s := by
    fin_cases s <;> simp [originalLeafDenominator] <;> ring
  rw [hf]
  fin_cases s <;> simp [mul_ne_zero,h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3]

def originalIndexNumerator (v N V3 : K) : K :=
  ((-N^2*V3^4+4*v^2*N^2*V3^4)+(-6*v^4*N^2*V3^4+(4*v^6*N^2*V3^4+-v^8*N^2*V3^4)))

def originalIndexDenominator (v N V3 : K) : K :=
  (((V3^2+-N^2)+(-2*v^2*V3^4+(2*v^2*N^2*V3^2+v^4*V3^6)))+((-2*v^4*N^2*V3^4+(v^4*N^4*V3^2+2*v^6*N^2*V3^6))+(-2*v^6*N^4*V3^4+(-v^8*N^2*V3^8+v^8*N^4*V3^6))))

theorem original_index_factor_binding (v N V3 : K) :
    originalIndexNumerator v N V3 = -N^2*(V3^2)^2*(v^2-1)^4 ∧
    originalIndexDenominator v N V3 =
      (v^2*V3^2-1)^2*(N^2-V3^2)*(v^4*N^2*V3^2-1) := by
  constructor <;> simp only [originalIndexNumerator,originalIndexDenominator] <;> ring

theorem original_index_denominator_ne (v N V2 V3 : K) (h : Regular v N (V2^2) (V3^2)) :
    originalIndexDenominator v N V3 ≠ 0 := by
  rw [(original_index_factor_binding v N V3).2]
  exact mul_ne_zero (mul_ne_zero (pow_ne_zero _ h.self) h.interior) h.mixed

/-- Original guard order: square tail9, node3, leaf3, rooted tail9,
and the scalar index-ratio denominator. The square variables are evaluated
in their actual squared-index coordinates. -/
def originalDenominatorGuards (v N V2 V3 : K) : Fin 25 → K :=
  Fin.append (literalDenominator v N (V2^2) (V3^2))
    (Fin.append (originalNodeDenominator v N V2 V3)
      (Fin.append (originalLeafDenominator v N V2 V3)
        (Fin.append (rootedLiteralDenominator v N V2 V3) ![originalIndexDenominator v N V3])))

theorem original_denominator_guards_ne (v N V2 V3 : K)
    (h : Regular v N (V2^2) (V3^2)) (s : Fin 25) :
    originalDenominatorGuards v N V2 V3 s ≠ 0 := by
  unfold originalDenominatorGuards
  refine Fin.addCases (m := 9) (n := 16) ?_ ?_ s
  · intro i
    simp only [Fin.append_left]
    exact literal_denominators_ne v N (V2^2) (V3^2) h i
  · intro i
    simp only [Fin.append_right]
    refine Fin.addCases (m := 3) (n := 13) ?_ ?_ i
    · intro j
      simp only [Fin.append_left]
      exact original_node_denominators_ne v N V2 V3 h j
    · intro j
      simp only [Fin.append_right]
      refine Fin.addCases (m := 3) (n := 10) ?_ ?_ j
      · intro k
        simp only [Fin.append_left]
        exact original_leaf_denominators_ne v N V2 V3 h k
      · intro k
        simp only [Fin.append_right]
        refine Fin.addCases (m := 9) (n := 1) ?_ ?_ k
        · intro l
          simp only [Fin.append_left]
          change rootedLiteralDenominator v N V2 V3 l ≠ 0
          rw [(rooted_literal_binding v N V2 V3 l).2]
          exact literal_denominators_ne v N (V2^2) (V3^2) h l
        · intro l
          simp only [Fin.append_right]
          fin_cases l
          exact original_index_denominator_ne v N V2 V3 h

/-- Exact original reduced52 row order:40 volume rows, then the four
created affine52..55 child rows. -/
def originalReducedRow44 (r : Fin 44) : Fin 52 :=
  ⟨if r.val < 40 then r.val else r.val+8,by split <;> omega⟩

def originalConnection44 (v N X2 X3 : K) : Matrix (Fin 44) (Fin 44) K :=
  fun r c => if (rowCoordinates r).1=(rowCoordinates c).1 then
    originalTail4 v N X2 X3 (rowCoordinates r).2 (rowCoordinates c).2 else 0

theorem original_connection_binding (v N V2 V3 : K) (h : Regular v N (V2^2) (V3^2)) :
    originalConnection44 v N (V2^2) (V3^2)=sourceMatrix44 v N V2 V3 := by
  unfold originalConnection44 sourceMatrix44
  rw [original_tail_binding v N (V2^2) (V3^2) h,← tail_matrix_flat v N V2 V3 h]

theorem original_guards_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n) (s : Fin 25) :
    originalDenominatorGuards v (v^n) (v^k2) (v^k3) s ≠ 0 :=
  original_denominator_guards_ne v (v^n) (v^k2) (v^k3) (regular_at v n k2 k3 hk) s

theorem actual_original_source_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n) :
    ThirdEndpointSource811.serializedSource44 v n k2 (k3+1)=
      (originalConnection44 v (v^n) ((v^k2)^2) ((v^k3)^2)).mulVec
        (ThirdEndpointSource811.serializedSource44 v n k2 k3) := by
  rw [original_connection_binding v (v^n) (v^k2) (v^k3) (regular_at v n k2 k3 hk)]
  exact actual_source_k3 v n k2 k3 hk

theorem actual_original_row_k3 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n)
    (a : Fin 44 → K) :
    dotProduct a (ThirdEndpointSource811.serializedSource44 v n k2 (k3+1))=
      dotProduct a ((originalConnection44 v (v^n) ((v^k2)^2) ((v^k3)^2)).mulVec
        (ThirdEndpointSource811.serializedSource44 v n k2 k3)) := by
  rw [actual_original_source_k3 v n k2 k3 hk]

#print axioms literal_factor_binding
#print axioms rooted_literal_binding
#print axioms literal_denominators_ne
#print axioms literal_fraction_binding
#print axioms original_tail_binding
#print axioms original_node_denominators_ne
#print axioms original_leaf_denominators_ne
#print axioms original_index_factor_binding
#print axioms original_index_denominator_ne
#print axioms original_denominator_guards_ne
#print axioms original_connection_binding
#print axioms original_guards_at
#print axioms actual_original_source_k3
#print axioms actual_original_row_k3
end
end JonesRec.Holonomic.ThirdSourceOriginalConnection811
