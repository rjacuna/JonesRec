import JonesRec.Holonomic.Born23IncidentIndex811

/-! Actual finite incident flux, with strict interior transport and the
singular terminal child correction. Literal flux factors can be bound here
without assuming sequence annihilation or terminal divided regularity. -/
namespace JonesRec.Holonomic.Born23IncidentTelescope811
open QSeries Born23Incident811 Born23IncidentIndex811 BirthStratumPrimitive811
open scoped BigOperators Matrix
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000

def weightedMatrix (v : K) (n k : ℕ) : Matrix (Fin 2) (Fin 2) K :=
  fun c d => WeightedChannelState811.indexRatio v n k*matrixIndex v n k c d

theorem interior_flux (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k < n)
    (b bs : Fin 2 → K) :
    dotProduct (bs ᵥ* weightedMatrix v n k-b) (weighted v n k)=
      dotProduct bs (weighted v n (k+1))-dotProduct b (weighted v n k) := by
  rw [sub_dotProduct,← Matrix.dotProduct_mulVec]
  congr 1
  exact congrArg (dotProduct bs) (weighted_index v n k hk).symm

private theorem telescope (f : ℕ → K) (n : ℕ) :
    (∑ k ∈ Finset.range n, (f (k+1)-f k))=f n-f 0 := by
  induction n with
  | zero => simp
  | succ n hn => rw [Finset.sum_range_succ,hn]; ring

def pullback (v : K) (n : ℕ) (b : ℕ → Fin 2 → K) (c : Fin 2 → K)
    (k : ℕ) : Fin 2 → K :=
  if k < n then b (k+1) ᵥ* weightedMatrix v n k-b k
  else (-c) ᵥ* matrixIndex v n k-b k

/-- The only premise displays a cancelled terminal scalar factor of the
literal flux. All transport, support, and child evaluation are actual. -/
theorem finite_flux (v : K) [Ore.QGeneric v] (n : ℕ)
    (b : ℕ → Fin 2 → K) (c : Fin 2 → K)
    (hfactor : b (n+1)=fun i => ChannelFluxFace811.indexDenominator v n n*c i) :
    (∑ k ∈ Finset.range (n+1), dotProduct (pullback v n b c k) (weighted v n k))=
      dotProduct (b (n+1)) (weighted v n (n+1))-dotProduct (b 0) (weighted v n 0)-
        (-qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*c 1)*Born23State811.source v n 3 := by
  have hi : (∑ k ∈ Finset.range n, dotProduct (pullback v n b c k) (weighted v n k))=
      dotProduct (b n) (weighted v n n)-dotProduct (b 0) (weighted v n 0) := by
    calc
      _ = ∑ k ∈ Finset.range n,
          (dotProduct (b (k+1)) (weighted v n (k+1))-dotProduct (b k) (weighted v n k)) := by
        apply Finset.sum_congr rfl
        intro k hk
        have hkn := Finset.mem_range.mp hk
        simp only [pullback,if_pos hkn]
        exact interior_flux v n k hkn _ _
      _ = _ := telescope (fun k => dotProduct (b k) (weighted v n k)) n
  have hf := actual_index_face_child v n (b n) (b (n+1)) c hfactor
  rw [Finset.sum_range_succ]
  rw [show pullback v n b c n=(-c) ᵥ* matrixIndex v n n-b n by simp [pullback]]
  linear_combination hi-hf

theorem finite_flux_lower_child (v : K) [Ore.QGeneric v] (n : ℕ)
    (b : ℕ → Fin 2 → K) (c : Fin 2 → K)
    (hfactor : b (n+1)=fun i => ChannelFluxFace811.indexDenominator v n n*c i) :
    (∑ k ∈ Finset.range (n+1), dotProduct (pullback v n b c k) (weighted v n k))=
      -dotProduct (b 0) (weighted v n 0)+
        qn v ((n:ℤ)+1)^2*qn v (2*(n:ℤ)+2)*c 1*Born23State811.source v n 3 := by
  rw [finite_flux v n b c hfactor,hfactor,ChannelFluxFace811.indexDenominator_face]
  simp only [zero_mul,dotProduct,Finset.sum_const_zero,zero_sub]
  ring

theorem lower_flux (v : K) [Ore.QGeneric v] (n : ℕ) (b : Fin 2 → K) (hb : b 0=0) :
    dotProduct b (weighted v n 0)=
      (b 1*v*((v^6*(v^n)^4-1)/(v-v⁻¹)))*forcedLower v (born23Outside v n) n := by
  simp only [dotProduct,Fin.sum_univ_two,hb,zero_mul,zero_add,weighted,
    selected,Matrix.cons_val_one,Matrix.cons_val_zero]
  rw [LowerFaceState811.positive_top,RankFourPrimitiveBinding811.zeta_eq v Ore.QGeneric.ne_zero]
  unfold forcedLower
  ring

#print axioms interior_flux
#print axioms finite_flux
#print axioms finite_flux_lower_child
#print axioms lower_flux
end
end JonesRec.Holonomic.Born23IncidentTelescope811
