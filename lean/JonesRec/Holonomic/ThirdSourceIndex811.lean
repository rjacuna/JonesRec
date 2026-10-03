import JonesRec.Holonomic.ThirdSourceTailTransport811

/-! Formal squared-index tail factors for the original strict third44
connection. The interior factor is retained and is discharged only for
k3<n; no endpoint value of the singular connection is inferred. -/
namespace JonesRec.Holonomic.ThirdSourceIndex811
open QSeries QSeries.RacahNewton ThirdSourceTailTransport811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

structure Regular (v N X2 X3 : K) : Prop where
  v_ne : v ≠ 0
  N_ne : N ≠ 0
  x2_ne : X2 ≠ 0
  x3_ne : X3 ≠ 0
  quantum : v^2-1 ≠ 0
  color3 : v^6*N^4-1 ≠ 0
  self : v^2*X3-1 ≠ 0
  mixed : v^4*N^2*X3-1 ≠ 0
  interior : N^2-X3 ≠ 0

theorem regular_at (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ) (hk : k3 < n) :
    Regular v (v^n) ((v^k2)^2) ((v^k3)^2) := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd := ThirdEndpointSource811.original_shape_denominators v n k3
  have hc : v^6*(v^n)^4-1 ≠ 0 := by
    simpa only [pow_add,pow_mul] using power_minus_ne v (6+n*4) (by omega)
  have hi : (v^n)^2-(v^k3)^2 ≠ 0 := by
    rw [← pow_mul,← pow_mul]
    exact power_difference_ne v _ _ (by omega)
  exact ⟨hv,pow_ne_zero _ hv,pow_ne_zero _ (pow_ne_zero _ hv),
    pow_ne_zero _ (pow_ne_zero _ hv),power_minus_ne v 2 (by omega),hc,hd.2,hd.1,hi⟩

def indexFactor (v N X3 : K) : K :=
  -N^2*X3^2*(v^2-1)^4/((v^2*X3-1)^2*(N^2-X3)*(v^4*N^2*X3-1))

def nodeFlat (v N X2 X3 : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper
    (-v*(v^2*X3*X2-1)/(X2*(v^2-1)^2))
    ((v^2*N^2-X3)*(v^2*N^2-X2)/
      (N^2*X3*X2*v*(v^2-1)^2*(v^6*N^4-1)))
    ((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))

def leafFlat (v N X3 : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper
    (-v/(X3*(v^2-1)^2))
    (-N^4*v^9*(v^2*N^2-X3)/((v^2-1)^2*(v^6*N^4-1)))
    ((v^2*N^2-X3)*(v^4*N^2*X3-1)/(N^2*X3*v*(v^2-1)^2))

def flatTail (v N X2 X3 : K) : Matrix (Fin 4) (Fin 4) K :=
  fun t d => indexFactor v N X3*
    nodeFlat v N X2 X3 (Boundary13State811.tailBits t).1 (Boundary13State811.tailBits d).1*
    leafFlat v N X3 (Boundary13State811.tailBits t).2 (Boundary13State811.tailBits d).2

private theorem quantum_den_ne (v : K) (hv : v ≠ 0) (hS : v^2-1 ≠ 0) : v-v⁻¹ ≠ 0 := by
  have he : v*(v-v⁻¹)=v^2-1 := by field_simp [hv]
  intro hz
  apply hS
  rw [← he,hz,mul_zero]

private theorem quantum_single (v V : K) (hv : v ≠ 0) (hV : V ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v*V)=(v^2*V^2-1)/(V*(v^2-1)) := by
  unfold Q
  field_simp [hv,hV,hS,quantum_den_ne v hv hS]

private theorem quantum_difference (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (N/V)=v*(N^2-V^2)/(N*V*(v^2-1)) := by
  unfold Q
  field_simp [hv,hN,hV,hS,quantum_den_ne v hv hS]

private theorem quantum_upper (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hV : V ≠ 0) (hS : v^2-1 ≠ 0) :
    Q v (v^2*N*V)=(v^4*N^2*V^2-1)/(v*N*V*(v^2-1)) := by
  unfold Q
  field_simp [hv,hN,hV,hS,quantum_den_ne v hv hS]

theorem index_ratio_binding (v N V : K) (hv : v ≠ 0) (hN : N ≠ 0) (hV : V ≠ 0)
    (hS : v^2-1 ≠ 0) (hself : v^2*V^2-1 ≠ 0)
    (hi : N^2-V^2 ≠ 0) :
    WeightedChannelRational811.indexRatio v N V=indexFactor v N (V^2) := by
  unfold WeightedChannelRational811.indexRatio indexFactor
  rw [quantum_single v V hv hV hS,quantum_difference v N V hv hN hV hS,
    quantum_upper v N V hv hN hV hS]
  field_simp [hv,hN,hV,hS,hself,hi]

theorem tail_matrix_flat (v N V2 V3 : K) (h : Regular v N (V2^2) (V3^2)) :
    Boundary13State811.tailMatrix v N V2 V3=flatTail v N (V2^2) (V3^2) := by
  have hV3 : V3 ≠ 0 := by
    intro hz
    apply h.x3_ne
    simp [hz]
  ext t d
  unfold Boundary13State811.tailMatrix flatTail
  rw [index_ratio_binding v N V3 h.v_ne h.N_ne hV3 h.quantum h.self h.interior]
  rfl

#print axioms regular_at
#print axioms index_ratio_binding
#print axioms tail_matrix_flat
end
end JonesRec.Holonomic.ThirdSourceIndex811
