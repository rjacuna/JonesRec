import JonesRec.Holonomic.SecondSourceTwoPrimitiveChild811
import JonesRec.Holonomic.SecondSourceTwoPrimitiveZeroSupport811

/-! Concrete canonical primitives on twelve diagonal source channels.
Both faces and n=0 are included. Original matrix binding, cancellation and
finite source transport are proved here; no vanishing assumption is supplied. -/
namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveDiagonal811
open ThirdEndpointSource811 SecondSourceOriginalConnection811
open SecondSourceTwoPrimitive811 SecondSourceTwoPrimitiveBindings811
open SecondSourceTwoPrimitiveChild811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false

def channel : Fin 12 → Fin 44 := ![10,11,14,15,30,31,34,35,38,39,42,43]

theorem original_diagonal (v N Y Z : K) (s : Fin 12)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    originalConnection44 v N Y Z (channel s)=Pi.single (channel s) (diagScalar v N Y) := by
  have hcoef : SecondSourceDirectBinding811.literalCoefficient v N Y 4=
      SecondSourceChild811.childScalar v N Y := by
    calc
      _ = SecondSourceDirectBinding811.compactCoefficient v N Y 4 :=
        SecondSourceDirectBinding811.literal_coefficient_binding v N Y h 4
      _ = _ := by
        simpa [SecondSourceDirectBinding811.compactCoefficient] using
          SecondSourceChild811.child_scalar_binding v N Y h
  funext c
  by_cases hc : c=channel s
  · subst c
    fin_cases s <;>
      simp [channel,originalConnection44,originalDirectRow,originalChildRow,
        finProdFinEquiv,Fin.divNat,Fin.modNat,
        SecondSourceDirectBinding811.originalIncidentMatrix,hcoef,
        SecondSourceDirectVolume811.tailNodeMatrix,
        SecondSourceChild811.flatChildMatrix,Boundary13State811.tailBits,
        ThirdSourceIndex811.nodeFlat,ChannelState811.upper,diagScalar,Pi.single_apply]
  · have hz : c.val ∉ SecondSourceTwoPrimitiveZeroSupport811.rowSupport (channel s) := by
      fin_cases s <;> simp [channel,SecondSourceTwoPrimitiveZeroSupport811.rowSupport,Fin.ext_iff] at hc ⊢
      all_goals exact hc
    rw [SecondSourceTwoPrimitiveZeroSupport811.original_zero_outside v N Y Z (channel s) c hz]
    simp [Pi.single_apply,hc]

theorem literal_diagonal (kind : Fin 2) (v N Y Z : K) (s : Fin 12)
    (h : ThirdSourceIndex811.Regular v N 1 Y) :
    literalWeight kind v N Y Z (channel s)=Pi.single (channel s) (weight kind v N Y) := by
  rw [literalWeight,original_diagonal v N Y Z s h]
  have hp := product_identity kind v N Y h
  funext c
  by_cases hc : c=channel s
  · subst c
    simpa [weight,Pi.single_apply] using
      congrArg (fun t => t-primitive kind v N Y) hp.symm
  · simp [Pi.single_apply,hc]

theorem actual_finite (kind : Fin 2) (v : K) [Ore.QGeneric v] (n k3 : ℕ) (s : Fin 12) :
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

#print axioms original_diagonal
#print axioms actual_finite
end
end JonesRec.Holonomic.SecondSourceTwoPrimitiveDiagonal811
