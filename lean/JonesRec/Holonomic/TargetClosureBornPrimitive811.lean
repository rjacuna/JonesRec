import JonesRec.Holonomic.Born3SecondActualBinding811
import JonesRec.Holonomic.SelectedMomentAssembly

/-! Finite born-axis primitive assembly on the actual eleven-state source.
The source transport is derived from the knot presentation, not supplied as
an assumption. Only literal coefficient identities remain for an exporter.
The terminal row is contracted before evaluation and both faces survive. -/
namespace JonesRec.Holonomic.TargetClosureBornPrimitive811
open ThirdEndpointSource811 Born3SecondBinding811 Born3SecondActualBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

private theorem row_mulVec (a : Fin 11 → K) (M : Matrix (Fin 11) (Fin 11) K)
    (s : Fin 11 → K) : dotProduct a (M *ᵥ s) = dotProduct (a ᵥ* M) s := by
  exact Matrix.dotProduct_mulVec a M s

/-- A certificate contains a primitive, a moment row and its canceled upper
row. Checking these coefficient equalities proves a relation on the actual
finite source, including color zero. No source-zero or Ann premise occurs. -/
theorem actual_primitive_relation (v : K) [Ore.QGeneric v] (n : ℕ)
    (primitive moment : ℕ → Fin 11 → K) (upper : Fin 11 → K)
    (hlocal : ∀ k < n,
      moment k = primitive (k+1) ᵥ* originalMomentK11 v (v^n) ((v^k)^2) - primitive k)
    (hterminal : moment n = upper - primitive n) :
    (∑ k ∈ Finset.range (n+1), dotProduct (moment k) (born3Source v n k)) +
      dotProduct (primitive 0) (born3Source v n 0) -
      dotProduct upper (born3Source v n n) = 0 := by
  let flux : ℕ → K := fun k => dotProduct (primitive k) (born3Source v n k)
  have hi (k : ℕ) (hk : k<n) :
      dotProduct (moment k) (born3Source v n k)=flux (k+1)-flux k := by
    rw [hlocal k hk, sub_dotProduct, ← row_mulVec,
      ← actual_original_moment_born3_k2 v n k hk]
  have ht : dotProduct (moment n) (born3Source v n n)=
      dotProduct upper (born3Source v n n)-flux n := by
    rw [hterminal,sub_dotProduct]
  have hs := SelectedMomentAssembly.contracted_terminal (0 : K →+ K)
    (fun _ => 0) (fun k => dotProduct (moment k) (born3Source v n k)) flux
    (dotProduct upper (born3Source v n n)) n
    (fun k hk => by simpa using hi k hk) (by simpa using ht)
  simp only [AddMonoidHom.zero_apply,zero_add] at hs
  rw [hs]
  dsimp [flux]
  ring

/-- An unconditional semantic check for any primitive and canceled upper
row. Exported moment coefficients must be bound to this expression. -/
def contractedMoment (v : K) (n : ℕ) (primitive : ℕ → Fin 11 → K)
    (upper : Fin 11 → K) (k : ℕ) : Fin 11 → K :=
  if k<n then primitive (k+1) ᵥ* originalMomentK11 v (v^n) ((v^k)^2)-primitive k
  else upper-primitive k

theorem actual_contracted_moment (v : K) [Ore.QGeneric v] (n : ℕ)
    (primitive : ℕ → Fin 11 → K) (upper : Fin 11 → K) :
    (∑ k ∈ Finset.range (n+1),
      dotProduct (contractedMoment v n primitive upper k) (born3Source v n k)) +
      dotProduct (primitive 0) (born3Source v n 0) -
      dotProduct upper (born3Source v n n) = 0 := by
  apply actual_primitive_relation
  · intro k hk
    simp [contractedMoment,hk]
  · simp [contractedMoment]

#print axioms actual_primitive_relation
#print axioms actual_contracted_moment
end
end JonesRec.Holonomic.TargetClosureBornPrimitive811
