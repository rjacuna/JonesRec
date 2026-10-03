import JonesRec.Holonomic.ThirdSourceTensorPhi1Finite811

namespace JonesRec.Holonomic.ThirdSourceTensorPhi1Actual811
open ThirdSourceTensorPhi1Transport811 ThirdSourceTensorPhi1Finite811
open ThirdSourceTensorOriginalBinding811 ThirdSourceTensorCoreFinite811
open ThirdSourceTensorR2C5Actual811 ThirdSourceTensorTopFamilyFiniteAll811
open ThirdCoupledSource811 ThirdSourceMoments811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxHeartbeats 2000000

theorem actual_source_slice_shift (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (hk3 : k3<n) (j : Fin 11) (e : Fin 2) :
    sourceSlice v n k2 (k3+1) e (finProdFinEquiv (j,(0 : Fin 2))) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0 *
        dotProduct (coreThird v (v^n) ((v^k2)^2) ((v^k3)^2) (finProdFinEquiv (j,(0 : Fin 2))))
          (sourceSlice v n k2 k3 0)+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1 *
        dotProduct (coreThird v (v^n) ((v^k2)^2) ((v^k3)^2) (finProdFinEquiv (j,(0 : Fin 2))))
          (sourceSlice v n k2 k3 1) := by
  unfold sourceSlice
  rw [ThirdSourceOriginalConnection811.actual_original_source_k3 v n k2 k3 hk3]
  unfold Matrix.mulVec dotProduct
  rw [← Equiv.sum_comp (finProdFinEquiv : Fin 22 × Fin 2 ≃ Fin 44)]
  simp only [Fintype.sum_prod_type,
    actual_third_pair _ _ _ _ (ThirdSourceIndex811.regular_at v n k2 k3 hk3)
      (actual_leaf_diagonal_ne v n k2 k3 hk3)]
  change (∑ s : Fin 22, ∑ f : Fin 2,
    coreThird v (v^n) ((v^k2)^2) ((v^k3)^2) (finProdFinEquiv (j,(0 : Fin 2))) s *
      normalizedLeaf v (v^n) ((v^k3)^2) e f *
      ThirdEndpointSource811.serializedSource44 v n k2 k3 (finProdFinEquiv (s,f))) = _
  rw [Finset.sum_comm]
  simp only [Fin.sum_univ_two]
  simp only [Finset.mul_sum]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro s hs <;> ring

 theorem family_even_pair (family : Fin 6) :
    evenColumn family = finProdFinEquiv (ThirdSourceTensorTopDiagonalReuse811.diagonalNode family,(0 : Fin 2)) := by
  fin_cases family <;> rfl

 theorem actual_future_first (family : Fin 6) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    actualQuotient130 v n (k3+1) (finProdFinEquiv (firstEven family,e)) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0 * transportedFirst family v n k3 0+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1 * transportedFirst family v n k3 1 := by
  rw [← actual_selected_moment,actual_first_even_moment]
  simp_rw [family_even_pair,actual_source_slice_shift v n _ k3 hk3,
    core_even_contraction _ _ _ _ _ _ (ThirdSourceIndex811.regular_at v n _ k3 hk3)]
  simp_rw [← family_even_pair]
  have hodd : finProdFinEquiv (ThirdSourceTensorTopDiagonalReuse811.diagonalNode family,(1 : Fin 2)) = oddColumn family := by
    fin_cases family <;> rfl
  simp_rw [hodd]
  simp only [transportedFirst,mul_add,Finset.sum_add_distrib]
  simp_rw [mul_left_comm (literalShape v (v^n) _ 1)]
  simp only [← Finset.mul_sum]

/-- Actual future first-moment source rows: both normalized tensor leaves,
all selected actual source coordinates, and both original primitive faces. -/
theorem actual_future_first_certificate (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    actualQuotient130 v n (k3+1) (finProdFinEquiv (firstEven family,e)) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0 *
       ((ThirdSourceTensorNodeAffine811.a0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*ThirdSourceTensorNodeAffine811.a1 v (v^n) ((v^k3)^2))*
        actualQuotient130 v n k3 (finProdFinEquiv (firstEven family,(0 : Fin 2)))+
        (ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*ThirdSourceTensorNodeAffine811.b1 v (v^n) ((v^k3)^2))*
        actualQuotient130 v n k3 (finProdFinEquiv (firstOdd family,(0 : Fin 2)))-
        v^4*(v^n)^2*residueCertificate family v n k3 0)+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1 *
       ((ThirdSourceTensorNodeAffine811.a0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*ThirdSourceTensorNodeAffine811.a1 v (v^n) ((v^k3)^2))*
        actualQuotient130 v n k3 (finProdFinEquiv (firstEven family,(1 : Fin 2)))+
        (ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*ThirdSourceTensorNodeAffine811.b1 v (v^n) ((v^k3)^2))*
        actualQuotient130 v n k3 (finProdFinEquiv (firstOdd family,(1 : Fin 2)))-
        v^4*(v^n)^2*residueCertificate family v n k3 1) := by
  rw [actual_future_first family v n k3 hk3 e,
    actual_first_finite family v hv n k3 hk3 0,
    actual_first_finite family v hv n k3 hk3 1]

/-- Original coupled174 row ordering, with both original tensor leaves. -/
def firstCoupled (family : Fin 6) (e : Fin 2) : Fin 174 :=
  (![![18,19],![22,23],![38,39],![42,43],![46,47],![50,51]] : Fin 6 → Fin 2 → Fin 174) family e

theorem first_coupled_index (family : Fin 6) (e : Fin 2) :
    firstCoupled family e = (finProdFinEquiv (firstEven family,e)).castAdd 44 := by
  fin_cases family <;> fin_cases e <;> rfl

theorem actual_future_coupled_first (family : Fin 6) (v : K) [Ore.QGeneric v]
    (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) (firstCoupled family e) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0 * transportedFirst family v n k3 0+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1 * transportedFirst family v n k3 1 := by
  rw [first_coupled_index]
  simpa [actualCoupled174] using actual_future_first family v n k3 hk3 e

/-- Factored certificate row defined from actual source moments and the
checked original finite primitive boundaries; no legacy matrix alias is used. -/
def firstRowCertificate (family : Fin 6) (v : K) (n k3 : ℕ) (e : Fin 2) : K :=
  (ThirdSourceTensorNodeAffine811.a0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*ThirdSourceTensorNodeAffine811.a1 v (v^n) ((v^k3)^2))*
    actualQuotient130 v n k3 (finProdFinEquiv (firstEven family,e))+
  (ThirdSourceTensorNodeAffine811.b0 v (v^n) ((v^k3)^2)+v^4*(v^n)^2*ThirdSourceTensorNodeAffine811.b1 v (v^n) ((v^k3)^2))*
    actualQuotient130 v n k3 (finProdFinEquiv (firstOdd family,e))-
  v^4*(v^n)^2*residueCertificate family v n k3 e

theorem actual_future_coupled_certificate (family : Fin 6) (v : K) [Ore.QGeneric v]
    (hv : Transcendental ℚ v) (n k3 : ℕ) (hk3 : k3<n) (e : Fin 2) :
    actualCoupled174 v n (k3+1) (firstCoupled family e) =
      normalizedLeaf v (v^n) ((v^k3)^2) e 0 * firstRowCertificate family v n k3 0+
      normalizedLeaf v (v^n) ((v^k3)^2) e 1 * firstRowCertificate family v n k3 1 := by
  rw [actual_future_coupled_first family v n k3 hk3 e,
    actual_first_finite family v hv n k3 hk3 0,
    actual_first_finite family v hv n k3 hk3 1]
  rfl

#print axioms actual_future_coupled_certificate
#print axioms actual_future_coupled_first
#print axioms actual_source_slice_shift
#print axioms actual_future_first
#print axioms actual_future_first_certificate
end
end JonesRec.Holonomic.ThirdSourceTensorPhi1Actual811
