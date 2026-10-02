import JonesRec.Holonomic.ChannelWeights811
import JonesRec.Holonomic.FiniteChannelNetwork

/-!
The actual all-color 8_11 Jones sequence in its three-edge channel network.
This identifies the finite source used by the certificate producer; it does
not assume or assert that the reconstructed operator annihilates the source.
-/
namespace JonesRec.Holonomic.ChannelNetwork811
open Engine QSeries
open TwistedSource811 ChannelWeights811
open scoped Classical
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

noncomputable def vertexSource (v : K) (n : ℕ) : K :=
  scale v n *
    ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
      ∑ k3 ∈ Finset.range (n+1),
        NewtonSource811.edgeWeight v n k1 * NewtonSource811.edgeWeight v n k2 *
        NewtonSource811.edgeWeight v n k3 *
        vertexOne v 2 n k1 * vertexTwo v (-1) n k1 k2 *
        vertexTwo v 2 n k2 k3 * vertexOne v (-3) n k3

noncomputable def channelSource (v : K) (n : ℕ) : K :=
  scale v n *
    ∑ k1 ∈ Finset.range (n+1), ∑ k2 ∈ Finset.range (n+1),
      ∑ k3 ∈ Finset.range (n+1),
        NewtonSource811.edgeWeight v n k1 * NewtonSource811.edgeWeight v n k2 *
        NewtonSource811.edgeWeight v n k3 *
        TwistedChannel.source true v n k1 * TwoIndexChannel.source false v n k1 k2 *
        TwoIndexChannel.source true v n k2 k3 * TwistedChannel.source false v n k3

/-- Pure finite contraction; valid for arbitrary field parameters. -/
theorem kernel_to_vertex (v : K) (n : ℕ) :
    scale v n *
      (∑ y ∈ Finset.range (n+1), ∑ c ∈ Finset.range (n+1),
        ∑ e ∈ Finset.range (n+1), ∑ f ∈ Finset.range (n+1),
          kernelSummand v n c y e f) = vertexSource v n := by
  let t := Finset.range (n+1)
  let w (alpha : ℤ) (j : ℕ) : K := vertexWeight v alpha j*qn v (2*(j : ℤ)+1)
  have hc := FiniteChannelNetwork.path_three_contract t t
    (NewtonSource811.edgeWeight v n) (NewtonSource811.labelFactor v)
    (w 2) (w (-1)) (w 2) (w (-3))
  have hp :
      (∑ y ∈ t, ∑ c ∈ t, ∑ e ∈ t, ∑ f ∈ t, kernelSummand v n c y e f) =
        ∑ k1 ∈ t, ∑ k2 ∈ t, ∑ k3 ∈ t,
          NewtonSource811.edgeWeight v n k1 * NewtonSource811.edgeWeight v n k2 *
          NewtonSource811.edgeWeight v n k3 *
          vertexOne v (-3) n k3 * vertexTwo v (-1) n k1 k2 *
          vertexOne v 2 n k1 * vertexTwo v 2 n k2 k3 := by
    calc
      _ = ∑ y ∈ t, ∑ c ∈ t, ∑ e ∈ t, ∑ f ∈ t,
          NewtonSource811.kernel v n c e * NewtonSource811.kernel v n c f *
          NewtonSource811.kernel v n y f * w 2 e * w (-1) c * w 2 f * w (-3) y := by
        apply Finset.sum_congr rfl
        intro y hy
        apply Finset.sum_congr rfl
        intro c hc
        apply Finset.sum_congr rfl
        intro e he
        apply Finset.sum_congr rfl
        intro f hf
        simp only [kernelSummand,w]
        ring
      _ = _ := by
        simpa only [NewtonSource811.kernel,vertexOne,vertexTwo,w,t] using hc
  change scale v n * _ = scale v n * _
  rw [hp]
  congr 1
  apply Finset.sum_congr rfl
  intro k1 hk1
  apply Finset.sum_congr rfl
  intro k2 hk2
  apply Finset.sum_congr rfl
  intro k3 hk3
  ring

theorem vertex_to_channel (v : K) (n : ℕ) : vertexSource v n = channelSource v n := by
  unfold vertexSource channelSource
  congr 1
  apply Finset.sum_congr rfl
  intro k1 hk1
  apply Finset.sum_congr rfl
  intro k2 hk2
  apply Finset.sum_congr rfl
  intro k3 hk3
  rw [← vertexOne_eq true v n k1,← vertexTwo_eq false v n k1 k2,
    ← vertexTwo_eq true v n k2 k3,← vertexOne_eq false v n k3]
  simp only [Bool.false_eq_true,↓reduceIte]

/-- Every natural color of the actual braid-defined sequence equals the
source used by the three-edge certificate search. No AnnAll premise occurs. -/
theorem jones_channel_source (n : ℕ) :
    PlatSymbolic.jones Ore.Check.PlatSources.p811 n = channelSource (RatFunc.X^2) n := by
  rw [jones_kernel_source,kernel_to_vertex,vertex_to_channel]

#print axioms kernel_to_vertex
#print axioms vertex_to_channel
#print axioms jones_channel_source
end JonesRec.Holonomic.ChannelNetwork811
