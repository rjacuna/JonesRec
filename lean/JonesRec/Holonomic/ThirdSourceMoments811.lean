import JonesRec.Holonomic.ThirdEndpointBinding811

/-! The four literal moment fractions and exact selected ambient rows in the
actual 130-coordinate second-index source. Original recipe:
actual_integrated_third_endpoint_selected_recipe_char0.json, SHA256
929803f36cc39ab1e859bb5d35ad228a959a5f0bd307007b0f4303f5365d2e77.
Every row is sparse; no quotient projection or dense endpoint expansion is
used to define the actual retained source. -/
namespace JonesRec.Holonomic.ThirdSourceMoments811
open QSeries ThirdEndpointSource811 ThirdEndpointBinding811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

/-- The original numerator and denominator pairs, including the uncancelled
quadratic denominator of the fourth moment. -/
def literalNumerator (v N : K) : Fin 4 → K := ![1,v^4*N^2,v^2,v^4]
def literalDenominator (v N X : K) : Fin 4 → K :=
  ![1,v^4*N^2*X-1,v^2*X-1,v^4*X^2-2*v^2*X+1]
def literalShape (v N X : K) (s : Fin 4) : K :=
  literalNumerator v N s/literalDenominator v N X s

/-- Original polynomial denominators over the nested coefficient field. -/
def nestedDenominator (v N X : K) : Fin 4 → K :=
  ![1,X-1/(v^4*N^2),X-1/v^2,1/v^4-2/v^2*X+X^2]
def nestedShape (v N X : K) (s : Fin 4) : K := 1/nestedDenominator v N X s

structure Regular (v N X : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  mixed : v^4*N^2*X-1 ≠ 0
  self : v^2*X-1 ≠ 0

theorem fourth_denominator_factor (v N X : K) :
    literalDenominator v N X 3=(v^2*X-1)^2 := by
  simp [literalDenominator]
  ring

theorem literal_denominators_ne (v N X : K) (h : Regular v N X) (s : Fin 4) :
    literalDenominator v N X s ≠ 0 := by
  fin_cases s
  · simp [literalDenominator]
  · simpa [literalDenominator] using h.mixed
  · simpa [literalDenominator] using h.self
  · have he : v^4*X^2-2*v^2*X+1=(v^2*X-1)^2 := by ring
    have hn : v^4*X^2-2*v^2*X+1 ≠ 0 := by
      rw [he]
      exact pow_ne_zero _ h.self
    simpa [literalDenominator] using hn

theorem regular_at (v : K) [Ore.QGeneric v] (n k : ℕ) :
    Regular v (v^n) ((v^k)^2) := by
  have hd := original_shape_denominators v n k
  exact ⟨Ore.QGeneric.ne_zero,pow_ne_zero _ Ore.QGeneric.ne_zero,hd.1,hd.2⟩

theorem literal_denominators_at (v : K) [Ore.QGeneric v] (n k : ℕ) (s : Fin 4) :
    literalDenominator v (v^n) ((v^k)^2) s ≠ 0 :=
  literal_denominators_ne v (v^n) ((v^k)^2) (regular_at v n k) s

theorem nested_denominator_binding (v N X : K) (hv : v ≠ 0) (hN : N ≠ 0) (s : Fin 4) :
    nestedDenominator v N X s=literalDenominator v N X s/literalNumerator v N s := by
  fin_cases s <;> simp [nestedDenominator,literalDenominator,literalNumerator] <;>
    field_simp [hv,hN] <;> ring

theorem nested_fraction_binding (v N X : K) (hv : v ≠ 0) (hN : N ≠ 0) (s : Fin 4) :
    nestedShape v N X s=literalShape v N X s := by
  unfold nestedShape literalShape
  rw [nested_denominator_binding v N X hv hN s,one_div_div]

theorem nested_denominators_ne (v N X : K) (h : Regular v N X) (s : Fin 4) :
    nestedDenominator v N X s ≠ 0 := by
  rw [nested_denominator_binding v N X h.v_ne h.N_ne s]
  apply div_ne_zero (literal_denominators_ne v N X h s)
  fin_cases s <;> simp [literalNumerator,h.v_ne,h.N_ne]

/-- Original ambient176 row indices in their immutable quotient130 order. -/
def originalKeep130 : Fin 130 → Fin 176 := ![
    0,1,4,5,16,17,20,21,24,25,44,45,
    46,47,48,49,50,51,52,53,54,55,56,57,
    58,59,60,61,62,63,64,65,66,67,68,69,
    70,71,72,73,74,75,76,77,78,79,80,81,
    82,83,84,85,86,87,88,89,90,91,92,93,
    94,95,96,97,100,101,104,105,106,107,108,109,
    110,111,112,113,114,115,116,117,120,121,124,125,
    128,129,132,133,134,135,136,137,138,139,140,141,
    142,143,144,145,146,147,148,149,150,151,152,153,
    154,155,156,157,158,159,160,161,162,163,164,165,
    166,167,168,169,170,171,172,173,174,175]

def momentCoordinates (r : Fin 130) : Fin 4 × Fin 44 :=
  finProdFinEquiv.symm (originalKeep130 r)

def selectedMatrix130 (v N X : K) : Matrix (Fin 130) (Fin 44) K :=
  fun r j => if j=(momentCoordinates r).2 then
    literalShape v N X (momentCoordinates r).1 else 0

theorem selected_matrix_mulVec (v N X : K) (f : Fin 44 → K) (r : Fin 130) :
    (selectedMatrix130 v N X).mulVec f r=
      literalShape v N X (momentCoordinates r).1*f (momentCoordinates r).2 := by
  classical
  simp [selectedMatrix130,Matrix.mulVec,dotProduct,ite_mul]

theorem selected_matrix_endpoint_entry (v N X : K) (r : Fin 130) (j : Fin 11) :
    (selectedMatrix130 v N X*originalEndpointMatrix v N X) r j=
      literalShape v N X (momentCoordinates r).1*
        originalEndpointMatrix v N X (momentCoordinates r).2 j := by
  classical
  simp [selectedMatrix130,Matrix.mul_apply,ite_mul]

theorem selected_original_nested_fraction (v N X : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (r : Fin 130) :
    selectedMatrix130 v N X r (momentCoordinates r).2=
      nestedShape v N X (momentCoordinates r).1 := by
  simp only [selectedMatrix130,ite_true,nested_fraction_binding v N X hv hN]

theorem selected_original_guard_at (v : K) [Ore.QGeneric v] (n k : ℕ) (r : Fin 130) :
    literalDenominator v (v^n) ((v^k)^2) (momentCoordinates r).1 ≠ 0 :=
  literal_denominators_at v n k _

#print axioms fourth_denominator_factor
#print axioms literal_denominators_ne
#print axioms regular_at
#print axioms literal_denominators_at
#print axioms nested_denominator_binding
#print axioms nested_fraction_binding
#print axioms nested_denominators_ne
#print axioms selected_matrix_mulVec
#print axioms selected_matrix_endpoint_entry
#print axioms selected_original_nested_fraction
#print axioms selected_original_guard_at
end
end JonesRec.Holonomic.ThirdSourceMoments811
