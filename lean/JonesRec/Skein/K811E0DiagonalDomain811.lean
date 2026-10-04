import JonesRec.Skein.K811E0WholeLiteral811
namespace JonesRec.Skein.K811E0DiagonalDomain811
noncomputable section
variable {K : Type*} [Field K]
structure Domain (v N : K) : Prop where
  v_ne : v≠0
  N_ne : N≠0
  A : v*N-1≠0
  B : v*N+1≠0
  C : v^2*N-1≠0
  D : v^2*N+1≠0
  E : v^3*N^2-1≠0
  F : v^3*N^2+1≠0
  tail : Holonomic.ThirdEndpointRational811.Regular v (v*N) ((v*N)^2)
theorem actual_domain (v : K) [Ore.QGeneric v] (n : ℕ) : Domain v (v^n) := by
  have h0 := Holonomic.ThirdEndpointRational811.regular_at v n 0
  have h1 := Holonomic.ThirdEndpointRational811.regular_at v (n+1) 0
  have hAB : (v*(v^n)-1)*(v*(v^n)+1)≠0 := by
    convert h0.color using 1 <;> ring
  have hCD : (v^2*(v^n)-1)*(v^2*(v^n)+1)≠0 := by
    convert h1.color using 1 <;> rw [pow_succ'] <;> ring
  have hEF : (v^3*(v^n)^2-1)*(v^3*(v^n)^2+1)≠0 := by
    convert h0.color3 using 1 <;> ring
  refine ⟨Ore.QGeneric.ne_zero,h0.N_ne,(mul_ne_zero_iff.mp hAB).1,
    (mul_ne_zero_iff.mp hAB).2,(mul_ne_zero_iff.mp hCD).1,
    (mul_ne_zero_iff.mp hCD).2,(mul_ne_zero_iff.mp hEF).1,
    (mul_ne_zero_iff.mp hEF).2,?_⟩
  simpa only [pow_succ'] using Holonomic.ThirdEndpointRational811.regular_at v (n+1) (n+1)
#print axioms actual_domain
end
end JonesRec.Skein.K811E0DiagonalDomain811
