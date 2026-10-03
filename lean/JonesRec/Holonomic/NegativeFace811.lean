import JonesRec.Holonomic.ChannelBoundary811

/-! Closed form of the actual negative-middle lower face, proved directly by
its finite defining sum. Reciprocal factorials retain the entire support. -/
namespace JonesRec.Holonomic.NegativeFace811
open QSeries
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K]

def leafTerm (v : K) (k j : ℕ) : K :=
  (-1)^j*v^(-((j : ℤ)*(j+1)))*qfac v (j+k)*rf v ((j : ℤ)-k)*qn v (2*(j : ℤ)+1)

def primitive (v : K) (k j : ℕ) : K :=
  -(-1)^j*v^((k : ℤ)+1-(j : ℤ)^2)*qfac v (j+k)*rf v ((j : ℤ)-k-1)

theorem qn_balance (v : K) (hv : v ≠ 0) (j k : ℤ) :
    v^(-2*j-1)*qn v (j+k+1)+qn v (j-k) =
      v^(-j-k-1)*qn v (2*j+1) := by
  simp only [qn,← mul_div_assoc,← add_div,mul_sub,← zpow_add₀ hv]
  congr 1
  ring_nf

theorem term_face (v : K) [Ore.QGeneric v] (k j : ℕ) :
    TwoIndexChannel.term false v k 0 j = leafTerm v k j := by
  have hf := ChannelBoundary811.factorial_reciprocal v j
  unfold TwoIndexChannel.term TwoIndexChannel.weight leafTerm
  simp only [Bool.false_eq_true,↓reduceIte,Nat.add_zero,Nat.cast_zero,sub_zero,one_mul]
  calc
    _ = ((-1)^j*v^(-((j : ℤ)*(j+1)))*qfac v (j+k)*rf v ((j : ℤ)-k)*
      qn v (2*(j : ℤ)+1))*(qfac v j*rf v (j : ℤ)) := by ring
    _ = _ := by rw [hf,mul_one]

theorem primitive_difference (v : K) [Ore.QGeneric v] (k j : ℕ) :
    primitive v k (j+1)-primitive v k j = leafTerm v k j := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  unfold primitive leafTerm
  simp only [Nat.cast_add,Nat.cast_one]
  rw [pow_succ (-1 : K) j]
  rw [show j+1+k=(j+k)+1 by omega,qfac_succ]
  rw [show (j : ℤ)+1-k-1=(j : ℤ)-k by ring,
    TwistedChannel.rf_prev v ((j : ℤ)-k)]
  rw [show (k : ℤ)+1-((j : ℤ)+1)^2 =
    ((k : ℤ)+1-(j : ℤ)^2)+(-2*(j : ℤ)-1) by ring,zpow_add₀ hv]
  have hq := qn_balance v hv (j : ℤ) (k : ℤ)
  push_cast at *
  calc
    _ = (-1)^j*v^((k : ℤ)+1-(j : ℤ)^2)*qfac v (j+k)*rf v ((j : ℤ)-k)*
      (v^(-2*(j : ℤ)-1)*qn v ((j : ℤ)+k+1)+qn v ((j : ℤ)-k)) := by ring
    _ = _ := by
      rw [hq]
      have he : v^((k : ℤ)+1-(j : ℤ)^2)*v^(-(j : ℤ)-k-1) =
          v^(-((j : ℤ)*(j+1))) := by rw [← zpow_add₀ hv]; congr 1; ring
      calc
        _ = (-1)^j*(v^((k : ℤ)+1-(j : ℤ)^2)*v^(-(j : ℤ)-k-1))*
          qfac v (j+k)*rf v ((j : ℤ)-k)*qn v (2*(j : ℤ)+1) := by ring
        _ = _ := by rw [he]

theorem primitive_zero (v : K) (k : ℕ) : primitive v k 0 = 0 := by
  unfold primitive
  rw [rf_of_neg v (by omega)]
  ring

theorem source_closed (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.source false v n k 0 =
      (-1)^n*v^((k : ℤ)+1-((n : ℤ)+1)^2)*qfac v (n+k+1)*rf v ((n : ℤ)-k) := by
  unfold TwoIndexChannel.source
  simp_rw [term_face,← primitive_difference]
  rw [Finset.sum_range_sub,primitive_zero,sub_zero]
  simp only [primitive,Nat.cast_add,Nat.cast_one]
  rw [pow_succ (-1 : K) n]
  rw [show (n : ℤ)+1-k-1=(n : ℤ)-k by ring,
    show n+1+k=n+k+1 by omega]
  ring

theorem actual_lower_face (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.source false v n 0 k =
      (-1)^n*v^((k : ℤ)+1-((n : ℤ)+1)^2)*qfac v (n+k+1)*rf v ((n : ℤ)-k) := by
  rw [TwoIndexChannel.source_symm,source_closed]

/-- The closed form keeps the actual zero extension beyond the support. -/
theorem actual_lower_face_outside (v : K) [Ore.QGeneric v] (n k : ℕ) (h : n < k) :
    TwoIndexChannel.source false v n 0 k = 0 := by
  rw [actual_lower_face,rf_of_neg v (by omega),mul_zero]

/-- Both coordinates of the actual lower-face channel state are retained. -/
theorem state_lower_face (v : K) [Ore.QGeneric v] (n k : ℕ) :
    TwoIndexChannel.state false v n 0 k =
      ((-1)^n*v^((k : ℤ)+1-((n : ℤ)+1)^2)*qfac v (n+k+1)*rf v ((n : ℤ)-k),
       leafTerm v k (n+1)) := by
  apply Prod.ext
  · exact actual_lower_face v n k
  · change TwoIndexChannel.term false v 0 k (n+1) = _
    rw [TwoIndexChannel.term_symm,term_face]

#print axioms primitive_difference
#print axioms source_closed
#print axioms actual_lower_face
#print axioms state_lower_face
end
end JonesRec.Holonomic.NegativeFace811
