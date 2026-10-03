import JonesRec.Holonomic.SecondSourceTwoPrimitiveBindings811

/-! Finite assembly for canonical common primitive weights. The supplied
identities are coefficient equalities, including the already canceled upper
row. Actual source transport is proved internally. This helper alone does not
bind the canonical coefficient export. -/
namespace JonesRec.Holonomic.SecondSourceTwoPrimitiveFinite811
open ThirdEndpointSource811 SecondSourceTwoPrimitive811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]

theorem actual_contracted_finite (kind : Fin 2) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (r : Fin 44) (W : ℕ → Fin 44 → K) (upper : Fin 44 → K)
    (hstrict : ∀ k2<n, W k2=weightRow kind v n k2 k3 r)
    (hterminal : W n=upper-Pi.single r (actualPrimitive kind v n n)) :
    (∑ k2 ∈ Finset.range (n+1), dotProduct (W k2) (serializedSource44 v n k2 k3))=
      dotProduct upper (serializedSource44 v n n k3)-actualFlux kind v n 0 k3 r := by
  have hs : (∑ k2 ∈ Finset.range n, dotProduct (W k2) (serializedSource44 v n k2 k3))=
      actualFlux kind v n n k3 r-actualFlux kind v n 0 k3 r := by
    calc
      _ = ∑ k2 ∈ Finset.range n, dotProduct (weightRow kind v n k2 k3 r)
          (serializedSource44 v n k2 k3) := by
        apply Finset.sum_congr rfl
        intro k2 hk
        rw [hstrict k2 (Finset.mem_range.mp hk)]
      _ = _ := actual_strict_finite kind v n k3 r
  rw [Finset.sum_range_succ,hs,hterminal,sub_dotProduct,single_dotProduct]
  simp only [actualFlux]
  ring

#print axioms actual_contracted_finite
end
end JonesRec.Holonomic.SecondSourceTwoPrimitiveFinite811
