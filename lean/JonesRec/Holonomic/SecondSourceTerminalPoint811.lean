import JonesRec.Holonomic.SecondSourceLower811

/-! The actual second-terminal face has a sixteen-coordinate pointwise image.
The negative and positive middle channels are forced single summands. This
image preserves every finite first-index summand and the genuine birth1 child.
The additional finite constraints needed for the twelve-coordinate terminal
image are not assumed here.

Original recipe: actual_integrated_second_face_source_recipe_selected_row3.json,
SHA256 98d53c266e064b65d489c754e1d430cd38f7dab1e0b9271079a75eba2731bd93. -/
namespace JonesRec.Holonomic.SecondSourceTerminalPoint811
open QSeries QSeries.RacahNewton ThirdEndpointSource811 ThirdEndpointTail811
open SecondSourceDirectVolume811 FirstK2Flux811 RankFourPrimitive811 RankFourPrimitiveBinding811
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 3000000

def terminalRatio (p : Bool) (v : K) (n k : ℕ) : K :=
  TwoIndexChannel.shiftWeight p v (v^n)*qn v (2*(n:ℤ)+3)*
    qn v ((n:ℤ)+k+1)/qn v ((n:ℤ)+1-k)

private theorem quantum_ne (v : K) [Ore.QGeneric v] (m : ℕ) (hm : 0 < m) :
    qn v (m:ℤ) ≠ 0 := quantum_generic v m m hm le_rfl

private theorem quantum_one (v : K) [Ore.QGeneric v] : qn v 1=1 := by
  have hd : v-v⁻¹≠0 := by
    intro h
    have hq := quantum_ne v 1 (by omega)
    simp [qn,h] at hq
  simp [qn,hd]

theorem node_terminal (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    ChannelState811.vec (TwoIndexChannel.state p v n k n)=
      fun d => TwoIndexChannel.source p v n k n*
        (![1,terminalRatio p v n k] : Fin 2 → K) d := by
  have hf := TwoIndexChannel.term_j_forward p v k n n hk le_rfl
  have hq1 : qn v (2*(n:ℤ)+1)≠0 := by
    simpa only [Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,Nat.cast_one] using
      quantum_ne v (2*n+1) (by omega)
  have hqd : qn v ((n:ℤ)+1-k)≠0 := by
    convert quantum_ne v (n+1-k) (by omega) using 1 <;> congr 1 <;> omega
  have hr : TwoIndexChannel.upperRatio p v k n n=terminalRatio p v n k := by
    unfold TwoIndexChannel.upperRatio terminalRatio
    rw [show (n:ℤ)+n+1=2*n+1 by ring,show (n:ℤ)+1-n=1 by ring,
      quantum_one,show 2*((n:ℤ)+1)+1=2*n+3 by ring]
    field_simp [hq1,hqd]
  rw [hr,← node_single_term p v n k] at hf
  ext d
  fin_cases d
  · simp [ChannelState811.vec,TwoIndexChannel.state]
  · simpa [ChannelState811.vec,TwoIndexChannel.state,mul_comm] using hf

def negativeRatio (v N X : K) : K :=
  -(v^6*N^4-1)*(v^2*N^2*X-1)/
    (v^4*N^4*(v^2-1)*(v^2*N^2-X))
def positiveRatio (v N Z : K) : K :=
  v^2*N^2*(v^6*N^4-1)*(v^2*N^2*Z-1)/((v^2-1)*(v^2*N^2-Z))

private theorem quantum_den (v : K) (hv : v≠0) (hS : v^2-1≠0) : v-v⁻¹≠0 := by
  intro h
  have hh : v^2-1=(v-v⁻¹)*v := by field_simp [hv] <;> ring
  exact hS (by rw [hh,h,zero_mul])

theorem quantum_ratio (v N V : K) (hv : v≠0) (hN : N≠0) (hV : V≠0)
    (hS : v^2-1≠0) (hA : v^2*N^2-V^2≠0) :
    Q v (v*N*V)/Q v (v*N/V)=(v^2*N^2*V^2-1)/(v^2*N^2-V^2) := by
  have hd := quantum_den v hv hS
  have hb : Q v (v*N/V)=(v^2*N^2-V^2)/(v*N*V*(v-v⁻¹)) := by
    unfold Q
    field_simp [hv,hN,hV,hd] <;> ring
  have ha : Q v (v*N*V)=(v^2*N^2*V^2-1)/(v*N*V*(v-v⁻¹)) := by
    unfold Q
    field_simp [hv,hN,hV,hd] <;> ring
  rw [ha,hb]
  field_simp [hv,hN,hV,hd,hA]

theorem quantum_triple (v N : K) (hv : v≠0) (hN : N≠0) (hS : v^2-1≠0) :
    Q v (v^3*N^2)=(v^6*N^4-1)/(v^2*N^2*(v^2-1)) := by
  have hd := quantum_den v hv hS
  unfold Q
  field_simp [hv,hN,hS,hd] <;> ring

theorem terminal_ratio_at (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    terminalRatio p v n k=
      if p then positiveRatio v (v^n) ((v^k)^2) else negativeRatio v (v^n) ((v^k)^2) := by
  have hv : v≠0 := Ore.QGeneric.ne_zero
  have hN := pow_ne_zero n hv
  have hV := pow_ne_zero k hv
  have hS := power_minus_ne v 2 (by omega)
  have hA := lower_pole_ne v n k hk
  have ht : qn v (2*(n:ℤ)+3)=Q v (v^3*(v^n)^2) := by
    rw [show 2*(n:ℤ)+3=(n:ℤ)+n+3 by ring,TwistedChannel.qn_sum_nat v hv]
    norm_num only [zpow_ofNat]
    congr 1; ring
  have hp := TwistedChannel.qn_sum_nat v hv n k 1
  have hm := TwistedChannel.qn_difference_nat v hv n k 1
  simp only [zpow_one] at hp hm
  rw [show (n:ℤ)-k+1=(n:ℤ)+1-k by ring] at hm
  unfold terminalRatio
  rw [ht,hp,hm,mul_div_assoc,quantum_ratio v (v^n) (v^k) hv hN hV hS hA,
    quantum_triple v (v^n) hv hN hS]
  cases p <;> simp only [Bool.false_eq_true,↓reduceIte,TwoIndexChannel.shiftWeight,
    negativeRatio,positiveRatio,zpow_neg,zpow_ofNat] <;>
    field_simp [hv,hN,hS,hA] <;> ring

theorem actual_negative_terminal (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    ChannelState811.vec (TwoIndexChannel.state false v n k n)=
      fun d => TwoIndexChannel.source false v n k n*
        (![1,negativeRatio v (v^n) ((v^k)^2)] : Fin 2 → K) d := by
  rw [node_terminal false v n k hk,terminal_ratio_at false v n k hk]
  rfl

theorem actual_positive_terminal (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k≤n) :
    ChannelState811.vec (TwoIndexChannel.state true v n n k)=
      fun d => TwoIndexChannel.source true v n n k*
        (![1,positiveRatio v (v^n) ((v^k)^2)] : Fin 2 → K) d := by
  have hs : TwoIndexChannel.state true v n n k=TwoIndexChannel.state true v n k n := by
    unfold TwoIndexChannel.state
    rw [TwoIndexChannel.source_symm true v n n k,TwoIndexChannel.term_symm true v n k]
  rw [hs,node_terminal true v n k hk,terminal_ratio_at true v n k hk]
  rw [TwoIndexChannel.source_symm true v n k n]
  rfl

#print axioms node_terminal
#print axioms quantum_ratio
#print axioms quantum_triple
#print axioms terminal_ratio_at
#print axioms actual_negative_terminal
#print axioms actual_positive_terminal
end
end JonesRec.Holonomic.SecondSourceTerminalPoint811
