import JonesRec.Skein.K811E0BornLiteralAliases811
namespace JonesRec.Skein.K811E0BornLiteralAllNat811
open K811E0WholeLiteral811 K811ActualBornMoments811 K811E0BornLiteralAliases811
noncomputable section
variable {K : Type*} [Field K]
theorem actual_born55_alias (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 55) :
    Recon.RationalCircuit.eval ![v,v^n,1] (bornExpr r) = row55 v (v^n) r := by
  have h0 := Holonomic.ThirdEndpointRational811.regular_at v n 0
  have h1 := Holonomic.ThirdEndpointRational811.regular_at v (n+1) 0
  have hT : v^4*(v^n)^2-1≠0 := by
    convert h1.color using 1 <;> rw [pow_succ'] <;> ring
  exact born55_alias v (v^n) Ore.QGeneric.ne_zero h0.N_ne hT h0.color3 r
#print axioms actual_born55_alias
end
end JonesRec.Skein.K811E0BornLiteralAllNat811
