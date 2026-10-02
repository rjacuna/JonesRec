import JonesRec.Holonomic.WeightedChannelState811

/-! Actual channel identities and state support used on certificate faces.
These concern the defining finite sources, with no guessed recurrence premise. -/
namespace JonesRec.Holonomic.ChannelBoundary811
open QSeries
open QSeries.RacahNewton
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

theorem factorial_reciprocal (v : K) [Ore.QGeneric v] (j : ℕ) :
    qfac v j * rf v (j : ℤ) = 1 := by
  rw [rf_of_nonneg v (by omega), Int.toNat_natCast]
  exact mul_inv_cancel₀ (qfac_ne_zero (quantum_generic v j) j le_rfl)

theorem positive_term_face (v : K) [Ore.QGeneric v] (k j : ℕ) :
    TwoIndexChannel.term true v k 0 j = TwistedChannel.term true v k j := by
  unfold TwoIndexChannel.term TwistedChannel.term
  simp only [Nat.add_zero, Nat.cast_zero, sub_zero]
  rw [show TwoIndexChannel.weight true v j = TwistedChannel.weight true v j by rfl]
  have h := factorial_reciprocal v j
  calc
    _ = (TwistedChannel.weight true v j*qfac v (j+k)*rf v ((j : ℤ)-k)*
      qn v (2*(j : ℤ)+1))*(qfac v j*rf v (j : ℤ)) := by ring
    _ = _ := by rw [h,mul_one]

theorem positive_source_face (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.source true v n k 0 = TwistedChannel.source true v n k := by
  unfold TwoIndexChannel.source TwistedChannel.source
  simp_rw [positive_term_face]

theorem positive_state_face (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.state true v n k 0 = TwistedChannel.state true v n k := by
  apply Prod.ext
  · exact positive_source_face v n k
  · exact positive_term_face v k (n+1)

def positivePrimitive (v : K) (j : ℕ) : K :=
  v^((2 : ℤ)*(j : ℤ)^2-1)/(v-v⁻¹)

theorem positive_term_zero (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwistedChannel.term true v 0 j = positivePrimitive v (j+1)-positivePrimitive v j := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hfac := factorial_reciprocal v j
  have hterm : TwistedChannel.term true v 0 j =
      TwistedChannel.weight true v j*qn v (2*(j : ℤ)+1) := by
    unfold TwistedChannel.term
    simp only [Nat.add_zero, Nat.cast_zero, sub_zero]
    calc
      _ = (TwistedChannel.weight true v j*qn v (2*(j : ℤ)+1))*
        (qfac v j*rf v (j : ℤ)) := by ring
      _ = _ := by rw [hfac,mul_one]
  rw [hterm]
  unfold TwistedChannel.weight qn positivePrimitive
  simp only [↓reduceIte,Nat.cast_add,Nat.cast_one]
  rw [← mul_div_assoc, ← sub_div, mul_sub, ← zpow_add₀ hv, ← zpow_add₀ hv]
  rw [show (2 : ℤ)*j*(j+1)+(2*j+1)=2*(j+1)^2-1 by ring,
    show (2 : ℤ)*j*(j+1)+(-(2*j+1))=2*j^2-1 by ring]

theorem positive_source_zero (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedChannel.source true v n 0 = positivePrimitive v (n+1)-positivePrimitive v 0 := by
  unfold TwistedChannel.source
  simp_rw [positive_term_zero]
  exact Finset.sum_range_sub (positivePrimitive v) (n+1)

theorem positive_source_zero_formula (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwistedChannel.source true v n 0 =
      (v^((2 : ℤ)*((n : ℤ)+1)^2-1)-v^(-1 : ℤ))/(v-v⁻¹) := by
  rw [positive_source_zero]
  unfold positivePrimitive
  rw [← sub_div]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero]
  norm_num

def negativePrimitive (v : K) (j : ℕ) : K :=
  -((-1)^j*v^((1 : ℤ)-(j : ℤ)^2)*qn v (j : ℤ))

private theorem negative_quantum_step (v : K) (hv : v ≠ 0) (j : ℕ) :
    v^(-((j : ℤ)*(j+1)))*qn v (2*(j : ℤ)+1) =
      v^((1 : ℤ)-((j : ℤ)+1)^2)*qn v ((j : ℤ)+1)+
      v^((1 : ℤ)-(j : ℤ)^2)*qn v (j : ℤ) := by
  unfold qn
  rw [← mul_div_assoc, ← mul_div_assoc, ← mul_div_assoc, ← add_div]
  simp only [mul_sub]
  simp_rw [← zpow_add₀ hv]
  rw [show (1 : ℤ)-((j : ℤ)+1)^2+(-((j : ℤ)+1))=
      -((j : ℤ)*(j+1))+(-(2*(j : ℤ)+1)) by ring,
    show (1 : ℤ)-(j : ℤ)^2+(j : ℤ)=
      -((j : ℤ)*(j+1))+(2*(j : ℤ)+1) by ring,
    show (1 : ℤ)-(j : ℤ)^2+(-(j : ℤ))=
      (1 : ℤ)-((j : ℤ)+1)^2+((j : ℤ)+1) by ring]
  ring

theorem negative_term_zero (v : K) [Ore.QGeneric v] (j : ℕ) :
    TwoIndexChannel.term false v 0 0 j = negativePrimitive v (j+1)-negativePrimitive v j := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hfac := factorial_reciprocal v j
  have hterm : TwoIndexChannel.term false v 0 0 j =
      TwoIndexChannel.weight false v j*qn v (2*(j : ℤ)+1) := by
    unfold TwoIndexChannel.term
    simp only [Nat.add_zero,Nat.cast_zero,sub_zero]
    calc
      _ = (TwoIndexChannel.weight false v j*qn v (2*(j : ℤ)+1))*
        (qfac v j*rf v (j : ℤ))^2 := by ring
      _ = _ := by rw [hfac,one_pow,mul_one]
  rw [hterm]
  unfold TwoIndexChannel.weight
  simp only [Bool.false_eq_true,↓reduceIte,one_mul]
  rw [mul_assoc,negative_quantum_step v hv j]
  unfold negativePrimitive
  rw [pow_succ (-1 : K) j]
  simp only [Nat.cast_add,Nat.cast_one]
  ring

theorem negative_source_zero (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwoIndexChannel.source false v n 0 0 = negativePrimitive v (n+1)-negativePrimitive v 0 := by
  unfold TwoIndexChannel.source
  simp_rw [negative_term_zero]
  exact Finset.sum_range_sub (negativePrimitive v) (n+1)

theorem negative_source_zero_formula (v : K) [Ore.QGeneric v] (n : ℕ) :
    TwoIndexChannel.source false v n 0 0 =
      (-1)^n*v^(-((n : ℤ)*(n+2)))*qn v ((n : ℤ)+1) := by
  rw [negative_source_zero]
  unfold negativePrimitive
  rw [pow_succ (-1 : K) n]
  simp only [Nat.cast_add,Nat.cast_one,Nat.cast_zero,qn_zero,mul_zero,
    neg_zero,sub_zero]
  rw [show (1 : ℤ)-((n : ℤ)+1)^2=-((n : ℤ)*(n+2)) by ring]
  ring

private theorem leaf_state_support (p : Bool) (v : K) (n k : ℕ) (h : n+1 < k) :
    ChannelState811.vec (TwistedChannel.state p v n k) = 0 := by
  funext d
  fin_cases d <;>
    simp [ChannelState811.vec,TwistedChannel.state,
      TwistedChannel.source_support p v n k (by omega),
      TwistedChannel.term_support p v k (n+1) h]

private theorem node_state_support (p : Bool) (v : K) (n k l : ℕ) (h : n+1 < k) :
    ChannelState811.vec (TwoIndexChannel.state p v n k l) = 0 := by
  funext d
  fin_cases d <;>
    simp [ChannelState811.vec,TwoIndexChannel.state,
      TwoIndexChannel.source_support p v n k l (by omega),
      TwoIndexChannel.term_support p v k l (n+1) h]

/-- Every actual weighted state coordinate has support in the next color box.
The top coordinates require n+1, rather than the readout's smaller bound n. -/
theorem state_support (v : K) (n k1 k2 k3 : ℕ)
    (c : WeightedChannelState811.Coordinate)
    (h : n+1 < k1 ∨ n+1 < k2 ∨ n+1 < k3) :
    WeightedChannelState811.state v n k1 k2 k3 c = 0 := by
  unfold WeightedChannelState811.state ChannelState811.tensor ChannelTensorState.tensorState
  apply mul_eq_zero_of_right
  rcases h with h | h | h
  · apply Finset.prod_eq_zero (i := (0 : Fin 4)) (Finset.mem_univ _)
    have hs := congrFun (leaf_state_support true v n k1 h) (c 0)
    simpa [ChannelState811.vertices] using hs
  · apply Finset.prod_eq_zero (i := (2 : Fin 4)) (Finset.mem_univ _)
    have hs := congrFun (node_state_support true v n k2 k3 h) (c 2)
    simpa [ChannelState811.vertices] using hs
  · apply Finset.prod_eq_zero (i := (3 : Fin 4)) (Finset.mem_univ _)
    have hs := congrFun (leaf_state_support false v n k3 h) (c 3)
    simpa [ChannelState811.vertices] using hs

private def stateBox (b : ℕ) : Finset (ℕ × (ℕ × ℕ)) :=
  Finset.range b ×ˢ (Finset.range b ×ˢ Finset.range b)

private theorem supported_finite (n : ℕ) (f : (ℕ × (ℕ × ℕ)) → K)
    (hs : ∀ p, n+1 < p.1 ∨ n+1 < p.2.1 ∨ n+1 < p.2.2 → f p = 0) :
    Function.HasFiniteSupport f := by
  apply (stateBox (n+2)).finite_toSet.subset
  intro p hp
  simp only [stateBox,Finset.mem_product,Finset.mem_range,Finset.mem_coe]
  have h1 : p.1 ≤ n+1 := by
    by_contra h
    exact hp (hs p (Or.inl (by omega)))
  have h2 : p.2.1 ≤ n+1 := by
    by_contra h
    exact hp (hs p (Or.inr (Or.inl (by omega))))
  have h3 : p.2.2 ≤ n+1 := by
    by_contra h
    exact hp (hs p (Or.inr (Or.inr (by omega))))
  exact ⟨by omega,by omega,by omega⟩

theorem state_finiteSupport (v : K) (n : ℕ) (c : WeightedChannelState811.Coordinate) :
    Function.HasFiniteSupport (fun p : ℕ × (ℕ × ℕ) =>
      WeightedChannelState811.state v n p.1 p.2.1 p.2.2 c) :=
  supported_finite n _ (fun _ h => state_support v n _ _ _ c h)

/-- Arbitrary coefficients preserve actual state support. This discharges
finite support of a certified flux, but does not assert its boundary values. -/
theorem flux_finiteSupport (v : K) (n : ℕ)
    (a : (ℕ × (ℕ × ℕ)) → WeightedChannelState811.Coordinate → K) :
    Function.HasFiniteSupport (fun p : ℕ × (ℕ × ℕ) =>
      ∑ c, a p c*WeightedChannelState811.state v n p.1 p.2.1 p.2.2 c) := by
  apply supported_finite n
  intro p h
  apply Finset.sum_eq_zero
  intro c _
  rw [state_support v n _ _ _ c h,mul_zero]

end
#print axioms positive_source_face
#print axioms positive_source_zero
#print axioms positive_source_zero_formula
#print axioms negative_source_zero_formula
#print axioms state_support
#print axioms flux_finiteSupport
end JonesRec.Holonomic.ChannelBoundary811
