import JonesRec.Holonomic.ThirdSourceReadout811

/-! Concrete initial values of the original actual source, obtained from
its defining one-point finite boxes. The created child and born3 outside
weight are retained. These are symbolic source values, not sampled zeros. -/
namespace JonesRec.Holonomic.ThirdSourceInitial811
open QSeries QSeries.RacahNewton ThirdEndpointSource811 ThirdSourceMoments811
open ThirdEndpointBinding811 ThirdCoupledSource811 RankFourPrimitive811 BirthStratumPrimitive811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

private theorem quantum_one (v : K) [Ore.QGeneric v] : qn v 1 = 1 := by
  have hd : v-v⁻¹ ≠ 0 := by
    intro h
    have hq := quantum_generic v 1 1 (by omega) le_rfl
    simp [qn,h] at hq
  simp [qn,hd]

def initialLeaf (p : Bool) (v : K) : K × K :=
  (1,(if p then v^4 else -v^(-6 : ℤ))*qn v 3)
def initialNode (p : Bool) (v : K) : K × K :=
  (1,(if p then v^4 else -v^(-2 : ℤ))*qn v 3)

theorem leaf_initial (v : K) [Ore.QGeneric v] (p : Bool) :
    TwistedChannel.state p v 0 0 = initialLeaf p v := by
  cases p <;> simp [TwistedChannel.state,TwistedChannel.source,TwistedChannel.term,
    TwistedChannel.weight,initialLeaf,rf,qfac,quantum_one]
  left
  simp only [zpow_ofNat]

theorem node_initial (v : K) [Ore.QGeneric v] (p : Bool) :
    TwoIndexChannel.state p v 0 0 0 = initialNode p v := by
  cases p <;> simp [TwoIndexChannel.state,TwoIndexChannel.source,TwoIndexChannel.term,
    TwoIndexChannel.weight,initialNode,rf,qfac,quantum_one]
  left
  simp only [zpow_ofNat]

theorem leaf_top_initial (v : K) [Ore.QGeneric v] (p : Bool) :
    TwistedChannel.term p v 0 1 = (initialLeaf p v).2 :=
  congrArg Prod.snd (leaf_initial v p)

theorem edge_initial (v : K) [Ore.QGeneric v] : NewtonSource811.edgeWeight v 0 0 = 1 := by
  simp [NewtonSource811.edgeWeight,qfac,quantum_one]

theorem scale_initial (v : K) [Ore.QGeneric v] : TwistedSource811.scale v 0 = 1 := by
  simp [TwistedSource811.scale,quantum_one]

def initialVertices (v : K) : Fin 4 → Fin 2 → K :=
  ![ChannelState811.vec (initialLeaf true v),ChannelState811.vec (initialNode false v),
    ChannelState811.vec (initialNode true v),ChannelState811.vec (initialLeaf false v)]

theorem vertices_initial (v : K) [Ore.QGeneric v] :
    ChannelState811.vertices v 0 0 0 0 = initialVertices v := by
  simp only [ChannelState811.vertices,initialVertices,leaf_initial,node_initial]

theorem state_initial (v : K) [Ore.QGeneric v] (c : Fin 4 → Fin 2) :
    WeightedChannelState811.state v 0 0 0 0 c =
      ChannelTensorState.tensorState (initialVertices v) c := by
  simp only [WeightedChannelState811.state,WeightedChannelState811.scalar,
    scale_initial,edge_initial,one_mul,ChannelState811.tensor,vertices_initial]

def initialTail (v : K) (t : Fin 4) : K :=
  ChannelState811.vec (initialNode true v) (Boundary13State811.tailBits t).1 *
    ChannelState811.vec (initialLeaf false v) (Boundary13State811.tailBits t).2
def initialChild (v : K) : K :=
  (-qn v 2)*(initialLeaf true v).2*(initialNode false v).2

theorem born_weight_initial (v : K) [Ore.QGeneric v] : bornWeight v 0 = -qn v 2 := by
  simp [bornWeight,qfac,quantum_one]

theorem negative_leaf_initial (v : K) [Ore.QGeneric v] :
    NegativeFace811.leafTerm v 0 1 = (initialNode false v).2 := by
  rw [← NegativeFace811.term_face v 0 1]
  exact congrArg Prod.snd (node_initial v false)

theorem tail_initial (v : K) [Ore.QGeneric v] (t : Fin 4) :
    LowerFaceState811.tail v 0 0 0 (Boundary13State811.tailBits t) = initialTail v t := by
  simp only [LowerFaceState811.tail,initialTail,node_initial,leaf_initial]

theorem child_initial (v W : K) [Ore.QGeneric v] : child v W 0 0 = W*initialChild v := by
  unfold child initialChild
  rw [born_weight_initial,negative_leaf_initial]
  change W*(-qn v 2)*TwistedChannel.term true v 0 1*(initialNode false v).2 = _
  rw [leaf_top_initial]
  ring

theorem birth1_initial (v : K) [Ore.QGeneric v] (t : Fin 4) :
    birth1 v 0 0 0 (Boundary13State811.tailBits t) = initialChild v*initialTail v t := by
  unfold birth1 initialChild
  rw [scale_initial,born_weight_initial,edge_initial,negative_leaf_initial,tail_initial]
  change 1*(-qn v 2)*1*1*TwistedChannel.term true v 0 1*(initialNode false v).2*
    initialTail v t = _
  rw [leaf_top_initial]
  ring

theorem volume_initial (v : K) [Ore.QGeneric v] (i : Fin 10) (t : Fin 4) :
    source44Volume v 0 0 0 i t =
      originalShape v 1 1 i * ChannelTensorState.tensorState (initialVertices v)
        (Boundary13State811.coordinate (originalIncident i) t) := by
  simp only [source44Volume,Nat.zero_add,Finset.sum_range_one,pow_zero,one_pow,state_initial]

def initialSource44 (v : K) (r : Fin 44) : K :=
  let it := rowCoordinates r
  if h : it.1.val < 10 then
    originalShape v 1 1 ⟨it.1.val,h⟩ *
      ChannelTensorState.tensorState (initialVertices v)
        (Boundary13State811.coordinate (originalIncident ⟨it.1.val,h⟩) it.2)
  else initialChild v*initialTail v it.2

theorem source44_initial (v : K) [Ore.QGeneric v] :
    serializedSource44 v 0 0 0 = initialSource44 v := by
  funext r
  unfold serializedSource44 source44 initialSource44 rowCoordinates
  dsimp only
  split_ifs with hi
  · exact volume_initial v _ _
  · exact birth1_initial v _

def initialQuotient130 (v : K) (r : Fin 130) : K :=
  literalShape v 1 1 (momentCoordinates r).1 * initialSource44 v (momentCoordinates r).2
def initialLower32 (v : K) (r : Fin 32) : K := initialSource44 v (originalLowerRow r)
def initialTerminal12 (v : K) (r : Fin 12) : K := initialSource44 v (originalTerminalRow r)
def initialCoupled174 (v : K) : Fin 174 → K :=
  Fin.append (initialQuotient130 v) (Fin.append (initialLower32 v) (initialTerminal12 v))

theorem quotient_initial (v : K) [Ore.QGeneric v] :
    actualQuotient130 v 0 0 = initialQuotient130 v := by
  funext r
  rw [actual_quotient_component]
  simp only [Nat.zero_add,Finset.sum_range_one,pow_zero,one_pow,source44_initial,initialQuotient130]

theorem lower_initial (v : K) [Ore.QGeneric v] : actualLowerFamily32 v 0 0 = initialLower32 v := by
  funext r
  exact congrFun (source44_initial v) (originalLowerRow r)

theorem terminal_initial (v : K) [Ore.QGeneric v] :
    actualTerminalFamily12 v 0 0 = initialTerminal12 v := by
  funext r
  exact congrFun (source44_initial v) (originalTerminalRow r)

theorem coupled_initial (v : K) [Ore.QGeneric v] :
    actualCoupled174 v 0 0 = initialCoupled174 v := by
  unfold actualCoupled174 initialCoupled174
  rw [quotient_initial,lower_initial,terminal_initial]

def initialBorn3Outside (v : K) : K :=
  (-qn v 2)*(initialLeaf true v).2*(initialLeaf false v).2

theorem born3_outside_initial (v : K) [Ore.QGeneric v] :
    born3Outside v 0 0 = initialBorn3Outside v := by
  unfold born3Outside initialBorn3Outside
  rw [scale_initial,born_weight_initial,edge_initial]
  change 1*(-qn v 2)*1*TwistedChannel.term true v 0 1*TwistedChannel.term false v 0 1 = _
  rw [leaf_top_initial,leaf_top_initial]
  ring

def initialBorn3Source (v : K) (i : Fin 11) : K :=
  if h : i.val < 10 then
    originalShape v 1 1 ⟨i.val,h⟩ * initialBorn3Outside v *
      ChannelState811.vec (initialLeaf true v) (Boundary13State811.incident (originalIncident ⟨i.val,h⟩)).1 *
      ChannelState811.vec (initialNode false v) (Boundary13State811.incident (originalIncident ⟨i.val,h⟩)).2
  else initialBorn3Outside v*initialChild v

theorem born3_volume_initial (v : K) [Ore.QGeneric v] (i : Fin 10) :
    born3Volume v 0 0 i = originalShape v 1 1 i * initialBorn3Outside v *
      ChannelState811.vec (initialLeaf true v) (Boundary13State811.incident (originalIncident i)).1 *
      ChannelState811.vec (initialNode false v) (Boundary13State811.incident (originalIncident i)).2 := by
  simp only [born3Volume,Nat.zero_add,Finset.sum_range_one,pow_zero,one_pow,born3Atom,
    born3_outside_initial,edge_initial,leaf_initial,node_initial,mul_one]
  ring

theorem born3_source_initial (v : K) [Ore.QGeneric v] :
    born3Source v 0 0 = initialBorn3Source v := by
  funext i
  unfold born3Source initialBorn3Source
  split_ifs with hi
  · exact born3_volume_initial v _
  · rw [born3_outside_initial,child_initial]

#print axioms leaf_initial
#print axioms node_initial
#print axioms leaf_top_initial
#print axioms edge_initial
#print axioms scale_initial
#print axioms vertices_initial
#print axioms state_initial
#print axioms born_weight_initial
#print axioms negative_leaf_initial
#print axioms tail_initial
#print axioms child_initial
#print axioms birth1_initial
#print axioms volume_initial
#print axioms source44_initial
#print axioms quotient_initial
#print axioms lower_initial
#print axioms terminal_initial
#print axioms coupled_initial
#print axioms born3_outside_initial
#print axioms born3_volume_initial
#print axioms born3_source_initial
end
end JonesRec.Holonomic.ThirdSourceInitial811
