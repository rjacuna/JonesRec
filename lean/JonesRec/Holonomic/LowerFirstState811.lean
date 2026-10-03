import JonesRec.Holonomic.SecondSourceLower811
import JonesRec.Holonomic.LowerQBinomialSource811

/-! The normalized lower first-source8 lives at the actual second lower face,
k2=0. Its seven volume coordinates keep the original retained incident
shapes, and its eighth coordinate is the genuine created first child. -/
namespace JonesRec.Holonomic.LowerFirstState811
open QSeries QSeries.RacahNewton ThirdEndpointSource811
open SecondSourceDirectVolume811 SecondSourceLower811 ThirdCoupledSource811
open ThirdEndpointBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def retainedVolume : Fin 7 → Fin 10 := ![0,1,2,4,5,6,7]
def firstVolume (v : K) (n : ℕ) (a : Fin 7) : K :=
  ∑ k ∈ Finset.range (n+1), NewtonSource811.edgeWeight v n k*
    actualIncident v n k 0 (retainedVolume a)
def firstChild (v : K) (n : ℕ) : K := BirthStratumPrimitive811.child v 1 n 0
def firstSource8 (v : K) (n : ℕ) (a : Fin 8) : K :=
  if h : a.val < 7 then firstVolume v n ⟨a.val,h⟩ else firstChild v n

def alpha3Source (v : K) (n : ℕ) : K :=
  LowerQBinomialSource811.prefactor v n*ChannelWeights811.vertexOne v 3 n 0
def alpha3Top (v : K) (n : ℕ) : K :=
  LowerQBinomialSource811.prefactor v n*TwistedSource811.vertexWeight v 3 (n+1)*
    qn v (2*(n:ℤ)+3)*NewtonSource811.labelFactor v (n+1) 0
def alpha3State2 (v : K) (n : ℕ) : Fin 2 → K := ![alpha3Source v n,alpha3Top v n]

/-- The checked finite q-binomial transform is exactly coordinate zero of
the normalized actual lower source, including its first upper endpoint. -/
theorem actual_qbinomial_seed (v : K) [Ore.QGeneric v] (n : ℕ) :
    firstSource8 v n 0=alpha3Source v n := by
  change firstVolume v n 0=alpha3Source v n
  simpa [firstVolume,retainedVolume,actualIncident,incidentValues,originalShape,
    originalIncident,Boundary13State811.incident,ChannelState811.vec,
    TwistedChannel.state,TwoIndexChannel.state,alpha3Source,mul_assoc] using
    LowerQBinomialSource811.actual_lower_transform v n

def outside (v : K) (n k3 : ℕ) (t : Fin 4) : K :=
  TwistedSource811.scale v n*NewtonSource811.edgeWeight v n 0*
    NewtonSource811.edgeWeight v n k3*
      LowerFaceState811.tail v n 0 k3 (Boundary13State811.tailBits t)

theorem actual_lower_summand (v : K) (n k k3 : ℕ) (i : Fin 10) (t : Fin 4) :
    originalShape v (v^n) ((v^k)^2) i*
      WeightedChannelState811.state v n k 0 k3
        (Boundary13State811.coordinate (originalIncident i) t)=
      outside v n k3 t*(NewtonSource811.edgeWeight v n k*actualIncident v n k 0 i) := by
  rw [actual_integrand]
  unfold outside actualWeight
  ring

theorem actual_lower_volume (v : K) (n k3 : ℕ) (a : Fin 7) (t : Fin 4) :
    source44Volume v n 0 k3 (retainedVolume a) t=
      outside v n k3 t*firstVolume v n a := by
  unfold source44Volume firstVolume
  simp only [actual_lower_summand,Finset.mul_sum]

theorem actual_lower_child (v : K) (n k3 : ℕ) (t : Fin 4) :
    RankFourPrimitive811.birth1 v n 0 k3 (Boundary13State811.tailBits t)=
      outside v n k3 t*firstChild v n := by
  unfold RankFourPrimitive811.birth1 outside firstChild BirthStratumPrimitive811.child
  ring

/-- All four genuine lower tail coordinates use the same actual first source;
the child retains the original bornWeight and both incident top terms. -/
theorem actual_lower_source32 (v : K) (n k3 : ℕ) (a : Fin 8) (t : Fin 4) :
    lowerSource32 v n k3 (a,t)=outside v n k3 t*firstSource8 v n a := by
  fin_cases a
  · exact actual_lower_volume v n k3 0 t
  · exact actual_lower_volume v n k3 1 t
  · exact actual_lower_volume v n k3 2 t
  · exact actual_lower_volume v n k3 3 t
  · exact actual_lower_volume v n k3 4 t
  · exact actual_lower_volume v n k3 5 t
  · exact actual_lower_volume v n k3 6 t
  · exact actual_lower_child v n k3 t

theorem actual_serialized_lower_source32 (v : K) (n k3 : ℕ) (a : Fin 32) :
    actualLowerFamily32 v n k3 a=
      outside v n k3 ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).symm a).2*
        firstSource8 v n ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).symm a).1 := by
  simpa [actualLowerFamily32,originalLowerRow,serializedSource44,lowerSource32] using
    actual_lower_source32 v n k3
      ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).symm a).1
      ((finProdFinEquiv : Fin 8 × Fin 4 ≃ Fin 32).symm a).2

/-- An arbitrary first-source row contracts before the genuine tail factor. -/
theorem actual_lower_row (v : K) (n k3 : ℕ) (a : Fin 8 → K) (t : Fin 4) :
    (∑ i : Fin 8, a i*lowerSource32 v n k3 (i,t))=
      outside v n k3 t*dotProduct a (firstSource8 v n) := by
  simp only [actual_lower_source32,dotProduct,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms actual_qbinomial_seed
#print axioms actual_lower_summand
#print axioms actual_lower_volume
#print axioms actual_lower_child
#print axioms actual_lower_source32
#print axioms actual_serialized_lower_source32
#print axioms actual_lower_row
end
end JonesRec.Holonomic.LowerFirstState811
