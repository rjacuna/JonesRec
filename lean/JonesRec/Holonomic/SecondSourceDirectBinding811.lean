import JonesRec.Holonomic.SecondSourceDirectVolume811

/-! Exact original incident coefficients for the eight zero-first-flux
source groups. Original numerator and denominator polynomials are retained
from the immutable original first quotient and compared with compact factors.
No sequence or independent-source premise enters the actual row law. -/
namespace JonesRec.Holonomic.SecondSourceDirectBinding811
open QSeries RankFourPrimitive811 ThirdEndpointSource811 SecondSourceDirectVolume811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def literalNumerator (v N Y : K) : Fin 7 → K :=
  ![((-v^7*N^2*Y^2 : K)+((2*v^5*N^2*Y^2 : K)+(-v^3*N^2*Y^2 : K))),
    (((-v^6*N^2*Y : K)+((2*v^4*N^2*Y : K)+(v^4*Y^2 : K)))+((-v^2*N^2*Y : K)+((-2*v^2*Y^2 : K)+(Y^2 : K)))),
    ((((-v^13*N^6*Y^2 : K)+((2*v^11*N^6*Y^2 : K)+(v^11*N^4*Y^3 : K)))+((v^11*N^4*Y^2 : K)+((-v^9*N^6*Y^2 : K)+(-2*v^9*N^4*Y^3 : K))))+(((-2*v^9*N^4*Y^2 : K)+((-v^9*N^2*Y^3 : K)+(v^7*N^4*Y^3 : K)))+((v^7*N^4*Y^2 : K)+((2*v^7*N^2*Y^3 : K)+(-v^5*N^2*Y^3 : K))))),
    ((((v^9*N^4*Y^2 : K)+((-2*v^7*N^4*Y^2 : K)+(-v^7*N^2*Y^3 : K)))+((-v^7*N^2*Y^2 : K)+((v^5*N^4*Y^2 : K)+(2*v^5*N^2*Y^3 : K))))+(((2*v^5*N^2*Y^2 : K)+((v^5*Y^3 : K)+(-v^3*N^2*Y^3 : K)))+((-v^3*N^2*Y^2 : K)+((-2*v^3*Y^3 : K)+(v*Y^3 : K))))),
    (((-v^6*N^2*Y : K)+((2*v^4*N^2*Y : K)+(v^4*Y^2 : K)))+((-v^2*N^2*Y : K)+((-2*v^2*Y^2 : K)+(Y^2 : K)))),
    (((v^5*N^2*Y^2 : K)+((-v^5*N^2*Y : K)+(-2*v^3*N^2*Y^2 : K)))+((2*v^3*N^2*Y : K)+((v*N^2*Y^2 : K)+(-v*N^2*Y : K)))),
    (((((v^15*N^8*Y^2 : K)+(-2*v^13*N^8*Y^2 : K))+((-v^13*N^6*Y^3 : K)+((-v^13*N^6*Y^2 : K)+(v^11*N^8*Y^2 : K))))+(((2*v^11*N^6*Y^3 : K)+(v^11*N^6*Y^2 : K))+((v^11*N^4*Y^3 : K)+((-v^9*N^6*Y^3 : K)+(v^9*N^6*Y^2 : K)))))+((((-v^9*N^4*Y^3 : K)+(v^9*N^4*Y^2 : K))+((-v^7*N^6*Y^2 : K)+((-v^7*N^4*Y^3 : K)+(-2*v^7*N^4*Y^2 : K))))+(((-v^7*N^2*Y^3 : K)+(v^5*N^4*Y^3 : K))+((v^5*N^4*Y^2 : K)+((2*v^5*N^2*Y^3 : K)+(-v^3*N^2*Y^3 : K))))))]

def literalDenominator (v N Y : K) : Fin 7 → K :=
  ![((((-v^6*N^4*Y^2 : K)+(v^6*N^2*Y^3 : K))+((v^4*N^4*Y : K)+(-v^4*N^2*Y^2 : K)))+(((v^2*N^2*Y : K)+(-v^2*Y^2 : K))+((-N^2 : K)+(Y : K)))),
    ((((v^7*N^4*Y^2 : K)+(-v^7*N^2*Y^3 : K))+((-v^5*N^4*Y : K)+(v^5*N^2*Y^2 : K)))+(((-v^3*N^2*Y : K)+(v^3*Y^2 : K))+((v*N^2 : K)+(-v*Y : K)))),
    (((((v^14*N^8*Y^3 : K)+(-v^14*N^6*Y^4 : K))+((-2*v^12*N^8*Y^2 : K)+((2*v^12*N^6*Y^3 : K)+(v^10*N^8*Y : K))))+(((-2*v^10*N^6*Y^2 : K)+((v^10*N^4*Y^3 : K)+(2*v^8*N^6*Y : K)))+((-v^8*N^4*Y^3 : K)+((-2*v^8*N^4*Y^2 : K)+(v^8*N^2*Y^4 : K)))))+((((-v^6*N^6 : K)+(2*v^6*N^4*Y^2 : K))+((v^6*N^4*Y : K)+((-2*v^6*N^2*Y^3 : K)+(-v^4*N^4*Y : K))))+(((2*v^4*N^2*Y^2 : K)+((-v^4*Y^3 : K)+(-2*v^2*N^2*Y : K)))+((2*v^2*Y^2 : K)+((N^2 : K)+(-Y : K)))))),
    ((((v^8*N^4*Y^3 : K)+(-v^8*N^2*Y^4 : K))+((-2*v^6*N^4*Y^2 : K)+((2*v^6*N^2*Y^3 : K)+(v^4*N^4*Y : K))))+(((-2*v^4*N^2*Y^2 : K)+((v^4*Y^3 : K)+(2*v^2*N^2*Y : K)))+((-2*v^2*Y^2 : K)+((-N^2 : K)+(Y : K))))),
    (((v^5*N^2*Y^2 : K)+((-v^5*Y^3 : K)+(-2*v^3*N^2*Y : K)))+((2*v^3*Y^2 : K)+((v*N^2 : K)+(-v*Y : K)))),
    ((((v^6*N^4*Y^2 : K)+(-v^6*N^2*Y^3 : K))+((-v^4*N^4*Y : K)+(v^4*N^2*Y^2 : K)))+(((-v^2*N^2*Y : K)+(v^2*Y^2 : K))+((N^2 : K)+(-Y : K)))),
    (((((v^14*N^8*Y^3 : K)+(-v^14*N^6*Y^4 : K))+((-2*v^12*N^8*Y^2 : K)+((2*v^12*N^6*Y^3 : K)+(v^10*N^8*Y : K))))+(((-2*v^10*N^6*Y^2 : K)+((v^10*N^4*Y^3 : K)+(2*v^8*N^6*Y : K)))+((-v^8*N^4*Y^3 : K)+((-2*v^8*N^4*Y^2 : K)+(v^8*N^2*Y^4 : K)))))+((((-v^6*N^6 : K)+(2*v^6*N^4*Y^2 : K))+((v^6*N^4*Y : K)+((-2*v^6*N^2*Y^3 : K)+(-v^4*N^4*Y : K))))+(((2*v^4*N^2*Y^2 : K)+((-v^4*Y^3 : K)+(-2*v^2*N^2*Y : K)))+((2*v^2*Y^2 : K)+((N^2 : K)+(-Y : K))))))]

def denominatorFactor (v N Y : K) : Fin 7 → K :=
  ![(-1 : K)*(v^2*Y-1)*(v^4*N^2*Y-1)*(N^2-Y),
    (1 : K)*v*(v^2*Y-1)*(v^4*N^2*Y-1)*(N^2-Y),
    (1 : K)*(v^6*N^4-1)*(v^2*Y-1)^2*(v^4*N^2*Y-1)*(N^2-Y),
    (1 : K)*(v^2*Y-1)^2*(v^4*N^2*Y-1)*(N^2-Y),
    (1 : K)*v*(v^2*Y-1)^2*(N^2-Y),
    (1 : K)*(v^2*Y-1)*(v^4*N^2*Y-1)*(N^2-Y),
    (1 : K)*(v^6*N^4-1)*(v^2*Y-1)^2*(v^4*N^2*Y-1)*(N^2-Y)]

theorem denominator_binding (v N Y : K) (j : Fin 7) :
    literalDenominator v N Y j=denominatorFactor v N Y j := by
  fin_cases j <;> simp [literalDenominator,denominatorFactor] <;> ring

theorem literal_denominators_ne (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) (j : Fin 7) :
    literalDenominator v N Y j ≠ 0 := by
  rw [denominator_binding]
  fin_cases j <;> dsimp only [denominatorFactor,Matrix.cons_val] <;>
    repeat first | apply mul_ne_zero | apply neg_ne_zero.mpr
  all_goals first | exact h.v_ne | exact h.N_ne | exact h.x3_ne |
    exact h.quantum | exact h.color3 | exact h.self | exact h.mixed |
    exact h.interior | exact pow_ne_zero 2 h.self | norm_num

def compactCoefficient (v N Y : K) : Fin 7 → K :=
  fun j => ThirdSourceIndex811.indexFactor v N Y*
    ![constantCoefficient v Y,mixedCoefficient v N Y,-topCoefficient v N Y,
      topCoefficient v N Y*(v^2*N^2-1/(v^4*N^2)),topMultiplier v N Y,
      selfCoefficient v Y,topCoefficient v N Y*(v^2*N^2-1/v^2)] j

theorem literal_coefficient_binding (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) (j : Fin 7) :
    literalNumerator v N Y j/literalDenominator v N Y j=compactCoefficient v N Y j := by
  rw [denominator_binding]
  fin_cases j
  · change ((-v^7*N^2*Y^2 : K)+((2*v^5*N^2*Y^2 : K)+(-v^3*N^2*Y^2 : K)))/((-1 : K)*(v^2*Y-1)*(v^4*N^2*Y-1)*(N^2-Y))=ThirdSourceIndex811.indexFactor v N Y*constantCoefficient v Y
    dsimp only [ThirdSourceIndex811.indexFactor,constantCoefficient,mixedCoefficient,selfCoefficient,topCoefficient,topMultiplier]
    field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior]
    ring
  · change (((-v^6*N^2*Y : K)+((2*v^4*N^2*Y : K)+(v^4*Y^2 : K)))+((-v^2*N^2*Y : K)+((-2*v^2*Y^2 : K)+(Y^2 : K))))/((1 : K)*v*(v^2*Y-1)*(v^4*N^2*Y-1)*(N^2-Y))=ThirdSourceIndex811.indexFactor v N Y*mixedCoefficient v N Y
    dsimp only [ThirdSourceIndex811.indexFactor,constantCoefficient,mixedCoefficient,selfCoefficient,topCoefficient,topMultiplier]
    field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior]
    ring
  · change ((((-v^13*N^6*Y^2 : K)+((2*v^11*N^6*Y^2 : K)+(v^11*N^4*Y^3 : K)))+((v^11*N^4*Y^2 : K)+((-v^9*N^6*Y^2 : K)+(-2*v^9*N^4*Y^3 : K))))+(((-2*v^9*N^4*Y^2 : K)+((-v^9*N^2*Y^3 : K)+(v^7*N^4*Y^3 : K)))+((v^7*N^4*Y^2 : K)+((2*v^7*N^2*Y^3 : K)+(-v^5*N^2*Y^3 : K)))))/((1 : K)*(v^6*N^4-1)*(v^2*Y-1)^2*(v^4*N^2*Y-1)*(N^2-Y))=ThirdSourceIndex811.indexFactor v N Y*(-topCoefficient v N Y)
    dsimp only [ThirdSourceIndex811.indexFactor,constantCoefficient,mixedCoefficient,selfCoefficient,topCoefficient,topMultiplier]
    field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior]
    ring
  · change ((((v^9*N^4*Y^2 : K)+((-2*v^7*N^4*Y^2 : K)+(-v^7*N^2*Y^3 : K)))+((-v^7*N^2*Y^2 : K)+((v^5*N^4*Y^2 : K)+(2*v^5*N^2*Y^3 : K))))+(((2*v^5*N^2*Y^2 : K)+((v^5*Y^3 : K)+(-v^3*N^2*Y^3 : K)))+((-v^3*N^2*Y^2 : K)+((-2*v^3*Y^3 : K)+(v*Y^3 : K)))))/((1 : K)*(v^2*Y-1)^2*(v^4*N^2*Y-1)*(N^2-Y))=ThirdSourceIndex811.indexFactor v N Y*(topCoefficient v N Y*(v^2*N^2-1/(v^4*N^2)))
    dsimp only [ThirdSourceIndex811.indexFactor,constantCoefficient,mixedCoefficient,selfCoefficient,topCoefficient,topMultiplier]
    field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior]
    ring
  · change (((-v^6*N^2*Y : K)+((2*v^4*N^2*Y : K)+(v^4*Y^2 : K)))+((-v^2*N^2*Y : K)+((-2*v^2*Y^2 : K)+(Y^2 : K))))/((1 : K)*v*(v^2*Y-1)^2*(N^2-Y))=ThirdSourceIndex811.indexFactor v N Y*topMultiplier v N Y
    dsimp only [ThirdSourceIndex811.indexFactor,constantCoefficient,mixedCoefficient,selfCoefficient,topCoefficient,topMultiplier]
    field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior]
    ring
  · change (((v^5*N^2*Y^2 : K)+((-v^5*N^2*Y : K)+(-2*v^3*N^2*Y^2 : K)))+((2*v^3*N^2*Y : K)+((v*N^2*Y^2 : K)+(-v*N^2*Y : K))))/((1 : K)*(v^2*Y-1)*(v^4*N^2*Y-1)*(N^2-Y))=ThirdSourceIndex811.indexFactor v N Y*selfCoefficient v Y
    dsimp only [ThirdSourceIndex811.indexFactor,constantCoefficient,mixedCoefficient,selfCoefficient,topCoefficient,topMultiplier]
    field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior]
    ring
  · change (((((v^15*N^8*Y^2 : K)+(-2*v^13*N^8*Y^2 : K))+((-v^13*N^6*Y^3 : K)+((-v^13*N^6*Y^2 : K)+(v^11*N^8*Y^2 : K))))+(((2*v^11*N^6*Y^3 : K)+(v^11*N^6*Y^2 : K))+((v^11*N^4*Y^3 : K)+((-v^9*N^6*Y^3 : K)+(v^9*N^6*Y^2 : K)))))+((((-v^9*N^4*Y^3 : K)+(v^9*N^4*Y^2 : K))+((-v^7*N^6*Y^2 : K)+((-v^7*N^4*Y^3 : K)+(-2*v^7*N^4*Y^2 : K))))+(((-v^7*N^2*Y^3 : K)+(v^5*N^4*Y^3 : K))+((v^5*N^4*Y^2 : K)+((2*v^5*N^2*Y^3 : K)+(-v^3*N^2*Y^3 : K))))))/((1 : K)*(v^6*N^4-1)*(v^2*Y-1)^2*(v^4*N^2*Y-1)*(N^2-Y))=ThirdSourceIndex811.indexFactor v N Y*(topCoefficient v N Y*(v^2*N^2-1/v^2))
    dsimp only [ThirdSourceIndex811.indexFactor,constantCoefficient,mixedCoefficient,selfCoefficient,topCoefficient,topMultiplier]
    field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.color3,h.self,h.mixed,h.interior]
    ring

def literalCoefficient (v N Y : K) (j : Fin 7) : K :=
  literalNumerator v N Y j/literalDenominator v N Y j

def originalIncidentMatrix (v N Y : K) : Matrix (Fin 8) (Fin 10) K :=
  ![![literalCoefficient v N Y 0,literalCoefficient v N Y 1,literalCoefficient v N Y 2,
      literalCoefficient v N Y 3,0,0,0,0,0,0],
    ![0,0,literalCoefficient v N Y 4,0,0,0,0,0,0,0],
    ![0,0,0,literalCoefficient v N Y 4,0,0,0,0,0,0],
    ![0,0,0,0,literalCoefficient v N Y 0,literalCoefficient v N Y 1,0,
      literalCoefficient v N Y 2,literalCoefficient v N Y 3,0],
    ![0,0,0,0,literalCoefficient v N Y 0,0,literalCoefficient v N Y 5,
      literalCoefficient v N Y 2,0,literalCoefficient v N Y 6],
    ![0,0,0,0,0,0,0,literalCoefficient v N Y 4,0,0],
    ![0,0,0,0,0,0,0,0,literalCoefficient v N Y 4,0],
    ![0,0,0,0,0,0,0,0,0,literalCoefficient v N Y 4]]

theorem original_incident_binding (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) (i : Fin 8) (j : Fin 10) :
    originalIncidentMatrix v N Y i j=
      ThirdSourceIndex811.indexFactor v N Y*incidentMatrix v N Y i j := by
  have hc (t : Fin 7) : literalCoefficient v N Y t=compactCoefficient v N Y t :=
    literal_coefficient_binding v N Y h t
  fin_cases i <;> fin_cases j <;>
    simp [originalIncidentMatrix,incidentMatrix,hc,compactCoefficient]

def originalDirectMatrix (v N V2 V3 : K) : Matrix (Fin 8 × Fin 4) (Fin 10 × Fin 4) K :=
  fun r c => originalIncidentMatrix v N (V2^2) r.1 c.1*
    tailNodeMatrix (ChannelLocalRational811.nodeKExpanded true v N V2 V3) r.2 c.2

theorem original_direct_binding (v N V2 V3 : K)
    (h : ThirdSourceIndex811.Regular v N 1 (V2^2)) :
    originalDirectMatrix v N V2 V3=directMatrix v N V2 V3 := by
  have hV2 : V2 ≠ 0 := by intro hz; apply h.x3_ne; simp [hz]
  ext r c
  unfold originalDirectMatrix directMatrix
  rw [original_incident_binding v N (V2^2) h,ThirdSourceIndex811.index_ratio_binding
    v N V2 h.v_ne h.N_ne hV2 h.quantum h.self h.interior]

theorem actual_original_direct_volume_k2 (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk : k2 < n) (i : Fin 8) (t : Fin 4) :
    source44Volume v n (k2+1) k3 (directIncident i) t=
      ∑ c : Fin 10 × Fin 4, originalDirectMatrix v (v^n) (v^k2) (v^k3) (i,t) c*
        source44Volume v n k2 k3 c.1 c.2 := by
  rw [original_direct_binding v (v^n) (v^k2) (v^k3)
    (by simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 hk)]
  exact actual_direct_volume_k2 v n k2 k3 hk i t

#print axioms denominator_binding
#print axioms literal_denominators_ne
#print axioms literal_coefficient_binding
#print axioms original_incident_binding
#print axioms original_direct_binding
#print axioms actual_original_direct_volume_k2
end
end JonesRec.Holonomic.SecondSourceDirectBinding811
