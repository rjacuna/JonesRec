import JonesRec.Holonomic.SecondSourceTwoPrimitiveFinite811

/-! Concrete canonical primitives on the two diagonal genuine-child channels.
Both faces and n=0 are included. Original matrix binding, cancellation and
finite source transport are proved here; no vanishing assumption is supplied. -/
namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveChild811
open ThirdEndpointSource811 SecondSourceOriginalConnection811
open SecondSourceTwoPrimitive811 SecondSourceTwoPrimitiveBindings811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def channel : Fin 2 → Fin 44 := ![42,43]
def diagScalar (v N Y : K) : K :=
  SecondSourceChild811.childScalar v N Y *
    ((v^2*N^2-Y)*(v^4*N^2*Y-1)/(N^2*Y*v*(v^2-1)^2))
def mainNumerator (v N Y : K) : K := (v^2*N^2-Y)^2*(v^4*N^2*Y-1)
def product (kind : Fin 2) (v N Y : K) : K :=
  ![mainNumerator v N Y/(N^2*(v^2*Y-1)^2),
    -mainNumerator v N Y/(v^4*N^4*Y*(v^2*Y-1)^2)] kind
def weight (kind : Fin 2) (v N Y : K) : K := product kind v N Y-primitive kind v N Y
def upper (kind : Fin 2) (v N : K) : K :=
  ![N^2*(v^2-1)^2*(v^2*N^2+1)/(v^2*N^2-1),
    -(v^2-1)^2*(v^2*N^2+1)/(v^4*N^2*(v^2*N^2-1))] kind

theorem original_child_diagonal (v N Y Z : K) (s : Fin 2) :
    originalConnection44 v N Y Z (channel s)=Pi.single (channel s) (diagScalar v N Y) := by
  funext c
  fin_cases s <;> fin_cases c <;>
    simp [channel,originalConnection44,originalChildRow,finProdFinEquiv,Fin.divNat,Fin.modNat,
      SecondSourceChild811.flatChildMatrix,Boundary13State811.tailBits,
      ThirdSourceIndex811.nodeFlat,ChannelState811.upper,diagScalar,Pi.single_apply]

theorem product_identity (kind : Fin 2) (v N Y : K)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    product kind v N Y=primitive kind v N (v^2*Y)*diagScalar v N Y := by
  fin_cases kind <;> simp [product,primitive,diagScalar,mainNumerator,SecondSourceChild811.childScalar]
  all_goals field_simp [h.v_ne,h.N_ne,h.x3_ne,h.quantum,h.self,h.interior]
  all_goals ring

theorem product_endpoint (kind : Fin 2) (v N : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^2*N^2-1 ≠ 0) : product kind v N (N^2)=upper kind v N := by
  fin_cases kind <;> simp [product,upper,mainNumerator]
  all_goals field_simp [hv,hN,hs]
  all_goals ring

theorem literal_diagonal (kind : Fin 2) (v N Y Z : K) (s : Fin 2)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    literalWeight kind v N Y Z (channel s)=Pi.single (channel s) (weight kind v N Y) := by
  rw [literalWeight,original_child_diagonal]
  have hp := product_identity kind v N Y h
  funext c
  by_cases hc : c=channel s
  · subst c
    simpa [weight,Pi.single_apply] using
      congrArg (fun t => t-primitive kind v N Y) hp.symm
  · simp [Pi.single_apply,hc]

theorem actual_finite (kind : Fin 2) (v : K) [Ore.QGeneric v] (n k3 : ℕ) (s : Fin 2) :
    (∑ k2 ∈ Finset.range (n+1), weight kind v (v^n) ((v^k2)^2)*
      serializedSource44 v n k2 k3 (channel s)) =
      upper kind v (v^n)*serializedSource44 v n n k3 (channel s)-
        primitive kind v (v^n) 1*serializedSource44 v n 0 k3 (channel s) := by
  let W : ℕ → Fin 44 → K := fun k2 => Pi.single (channel s) (weight kind v (v^n) ((v^k2)^2))
  let U : Fin 44 → K := Pi.single (channel s) (upper kind v (v^n))
  have hl (k2 : ℕ) (hk : k2<n) : W k2=weightRow kind v n k2 k3 (channel s) := by
    rw [← actual_weight_at kind v n k2 k3 hk (channel s)]
    have h : ThirdSourceIndex811.Regular v (v^n) 1 ((v^k2)^2) := by
      simpa only [pow_zero,one_pow] using ThirdSourceIndex811.regular_at v n 0 k2 hk
    exact (literal_diagonal kind v (v^n) ((v^k2)^2) ((v^k3)^2) s h).symm
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have he := product_endpoint kind v (v^n) hv (pow_ne_zero _ hv)
    (original_shape_denominators v n n).2
  have ht : W n=U-Pi.single (channel s) (actualPrimitive kind v n n) := by
    funext c
    by_cases hc : c=channel s
    · subst c
      simp [W,U,weight,actualPrimitive,he,Pi.single_apply]
    · simp [W,U,Pi.single_apply,hc]
  have hh := SecondSourceTwoPrimitiveFinite811.actual_contracted_finite kind v n k3 (channel s) W U hl ht
  simpa only [W,U,single_dotProduct,actualFlux,actualPrimitive,pow_zero,one_pow] using hh

#print axioms original_child_diagonal
#print axioms product_identity
#print axioms product_endpoint
#print axioms actual_finite
end
end JonesRec.Holonomic.SecondSourceTwoPrimitiveChild811
