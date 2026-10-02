import JonesRec.Holonomic.ChannelState811Rational

/-! Formal rational local matrices for the actual [Z,top] chart. Q is the
rational quantum-number function; N=v^n and V=v^k. No recurrence is assumed. -/
namespace JonesRec.Holonomic.ChannelLocalRational811
open QSeries QSeries.RacahNewton
variable {K : Type*} [Field K]
noncomputable section
set_option maxHeartbeats 2000000

def incidentTop (v N V : K) : K := Q v (v^2*N*V)*Q v (v*N/V)
def leafK (p : Bool) (v N V : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper (-TwistedChannel.b0 p v V/TwistedChannel.b1 p v V)
    ((Q v (v*N/V)*TwistedChannel.firstCoefficient p v V (v*N)/Q v (v^3*N^2))/TwistedChannel.b1 p v V)
    (incidentTop v N V)
def leafN (p : Bool) (v N V : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper 1 1
    (TwistedChannel.shiftWeight p v (v*N)*Q v (v^5*N^2)*Q v (v^2*N*V)/
      (Q v (v^3*N^2)*Q v (v^2*N/V)))
def nodeK (p : Bool) (v N V W : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper (-TwoIndexChannel.b0 p v V W/TwoIndexChannel.b1 p v V W)
    ((Q v (v*N/V)*Q v (v*N/W)*TwoIndexChannel.firstCoefficient p v V W (v*N)/Q v (v^3*N^2))/TwoIndexChannel.b1 p v V W)
    (incidentTop v N V)
def nodeN (p : Bool) (v N V W : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper 1 1
    (TwoIndexChannel.shiftWeight p v (v*N)*Q v (v^5*N^2)*Q v (v^2*N*V)*Q v (v^2*N*W)/
      (Q v (v^3*N^2)*Q v (v^2*N/V)*Q v (v^2*N/W)))
private theorem qsum (v : K) (hv : v ≠ 0) (n k : ℕ) (r : ℤ) :
    qn v ((n : ℤ)+k+r)=Q v (v^r*v^n*v^k) :=
  TwistedChannel.qn_sum_nat v hv n k r
private theorem qdiff (v : K) (hv : v ≠ 0) (n k : ℕ) (r : ℤ) :
    qn v ((n : ℤ)-k+r)=Q v (v^r*v^n/v^k) :=
  TwistedChannel.qn_difference_nat v hv n k r
private theorem qdouble (v : K) (hv : v ≠ 0) (n : ℕ) (r : ℤ) :
    qn v (2*(n : ℤ)+r)=Q v (v^r*(v^n)^2) := by
  rw [show 2*(n : ℤ)+r=(n : ℤ)+n+r by ring,qsum v hv]
  congr 1
  ring

private theorem indices (v : K) (hv : v ≠ 0) (n k : ℕ) :
    qn v ((n : ℤ)+1-k)=Q v (v*v^n/v^k) ∧
    qn v ((n : ℤ)+1+k+1)=Q v (v^2*v^n*v^k) ∧
    qn v (2*((n : ℤ)+1)+1)=Q v (v^3*(v^n)^2) ∧
    qn v ((n : ℤ)+1+1-k)=Q v (v^2*v^n/v^k) ∧
    qn v (2*((n : ℤ)+1+1)+1)=Q v (v^5*(v^n)^2) := by
  constructor
  · rw [show (n : ℤ)+1-k=(n : ℤ)-k+1 by ring,qdiff v hv]
    simp only [zpow_one]
  constructor
  · rw [show (n : ℤ)+1+k+1=(n : ℤ)+k+2 by ring,qsum v hv]
    simp only [zpow_ofNat]
  constructor
  · rw [show 2*((n : ℤ)+1)+1=2*(n : ℤ)+3 by ring,qdouble v hv]
    simp only [zpow_ofNat]
  constructor
  · rw [show (n : ℤ)+1+1-k=(n : ℤ)-k+2 by ring,qdiff v hv]
    simp only [zpow_ofNat]
  · rw [show 2*((n : ℤ)+1+1)+1=2*(n : ℤ)+5 by ring,qdouble v hv]
    simp only [zpow_ofNat]
theorem leafK_eq (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.leafK p v n k = leafK p v (v^n) (v^k) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  obtain ⟨hk1,hk2,hk3,hk4,hk5⟩ := indices v hv n k
  unfold ChannelState811.leafK leafK
  simp only [TwistedChannel.chartTop,Nat.cast_add,Nat.cast_one,
    hk1,hk2,hk3,hk4,hk5]
  rw [show v^(n+1)=v*v^n by rw [pow_succ]; ring]
  rfl
theorem leafN_eq (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) :
    ChannelState811.leafN p v n k = leafN p v (v^n) (v^k) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  obtain ⟨hk1,hk2,hk3,hk4,hk5⟩ := indices v hv n k
  unfold ChannelState811.leafN leafN
  simp only [TwistedChannel.upperRatio,Nat.cast_add,Nat.cast_one,
    hk1,hk2,hk3,hk4,hk5]
  rw [show v^(n+1)=v*v^n by rw [pow_succ]; ring]
theorem nodeK_eq (p : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    ChannelState811.nodeK p v n k l = nodeK p v (v^n) (v^k) (v^l) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  obtain ⟨hk1,hk2,hk3,hk4,hk5⟩ := indices v hv n k
  obtain ⟨hl1,hl2,hl3,hl4,hl5⟩ := indices v hv n l
  unfold ChannelState811.nodeK nodeK
  simp only [TwoIndexChannel.chartTop,Nat.cast_add,Nat.cast_one,
    hk1,hk2,hk3,hk4,hk5,hl1,hl2,hl3,hl4,hl5]
  rw [show v^(n+1)=v*v^n by rw [pow_succ]; ring]
  rfl
theorem nodeN_eq (p : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) :
    ChannelState811.nodeN p v n k l = nodeN p v (v^n) (v^k) (v^l) := by
  have hv := Ore.QGeneric.ne_zero (q := v)
  obtain ⟨hk1,hk2,hk3,hk4,hk5⟩ := indices v hv n k
  obtain ⟨hl1,hl2,hl3,hl4,hl5⟩ := indices v hv n l
  unfold ChannelState811.nodeN nodeN
  simp only [TwoIndexChannel.upperRatio,Nat.cast_add,Nat.cast_one,
    hk1,hk2,hk3,hk4,hk5,hl1,hl2,hl3,hl4,hl5]
  rw [show v^(n+1)=v*v^n by rw [pow_succ]; ring]

/-- Factored leaf chart entries used by the solver. -/
def leafKExpanded (p : Bool) (v N V : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper
    (if p then -v*(v^2*V^2-1)/(v^2-1)^2 else -v/(V^2*(v^2-1)^2))
    (if p then (v^2*N^2-1)*(v^2*N^2-V^2)/
      (N^2*V^2*v*(v^2-1)^2*(v^6*N^4-1))
     else -N^4*v^9*(v^2*N^2-V^2)/((v^2-1)^2*(v^6*N^4-1)))
    ((v^2*N^2-V^2)*(v^4*N^2*V^2-1)/(N^2*V^2*v*(v^2-1)^2))

/-- Factored node chart entries from channel_{alpha}_flat_state_portable.json. -/
def nodeKExpanded (p : Bool) (v N V W : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper
    (if p then -v*(v^2*V^2*W^2-1)/(W^2*(v^2-1)^2)
     else -v*(v^2*V^2-1)*(v^2*V^2*W^2-1)/(V^2*(v^2-1)^2))
    (if p then (v^2*N^2-V^2)*(v^2*N^2-W^2)/
      (N^2*V^2*W^2*v*(v^2-1)^2*(v^6*N^4-1))
     else -v^5*(v^2*N^2-1)*(v^2*N^2-V^2)*(v^2*N^2-W^2)/
      ((v^2-1)^2*(v^6*N^4-1)))
    ((v^2*N^2-V^2)*(v^4*N^2*V^2-1)/(N^2*V^2*v*(v^2-1)^2))

theorem leafK_expanded (p : Bool) (v N V : K) (hv : v ≠ 0)
    (hN : N ≠ 0) (hV : V ≠ 0) (hd : v^2-1 ≠ 0) (hp : v^6*N^4-1 ≠ 0) :
    leafK p v N V = leafKExpanded p v N V := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases p <;>
    simp [leafK,leafKExpanded,ChannelState811.upper,incidentTop,
      TwistedChannel.b0,TwistedChannel.b1,TwistedChannel.firstCoefficient,Q,zpow_neg] <;>
    field_simp [hv,hN,hV,hd,hp] <;> ring_nf

theorem nodeK_expanded (p : Bool) (v N V W : K) (hv : v ≠ 0)
    (hN : N ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0)
    (hd : v^2-1 ≠ 0) (hp : v^6*N^4-1 ≠ 0) :
    nodeK p v N V W = nodeKExpanded p v N V W := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases p <;>
    simp [nodeK,nodeKExpanded,ChannelState811.upper,incidentTop,
      TwoIndexChannel.b0,TwoIndexChannel.b1,TwoIndexChannel.firstCoefficient,Q,zpow_neg] <;>
    field_simp [hv,hN,hV,hW,hd,hp] <;> ring_nf

def leafNExpanded (p : Bool) (v N V : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper 1 1
    (if p then N^4*v^6*(v^10*N^4-1)*(v^4*N^2*V^2-1)/
      ((v^4*N^2-V^2)*(v^6*N^4-1))
     else -(v^10*N^4-1)*(v^4*N^2*V^2-1)/
      (N^6*v^14*(v^4*N^2-V^2)*(v^6*N^4-1)))
theorem leafN_expanded (p : Bool) (v N V : K) (hv : v ≠ 0)
    (hN : N ≠ 0) (hV : V ≠ 0)
    (hd : v^2-1 ≠ 0) (hp : v^6*N^4-1 ≠ 0)
    (hNV : v^4*N^2-V^2 ≠ 0)  :
    leafN p v N V = leafNExpanded p v N V := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases p <;>
    simp [leafN,leafNExpanded,ChannelState811.upper,TwistedChannel.shiftWeight,Q,zpow_neg] <;>
    field_simp [hv,hN,hV,hd,hp,hNV] <;> ring_nf
def nodeNExpanded (p : Bool) (v N V W : K) : Matrix (Fin 2) (Fin 2) K :=
  ChannelState811.upper 1 1
    (if p then N^4*v^6*(v^10*N^4-1)*(v^4*N^2*V^2-1)*(v^4*N^2*W^2-1)/
      ((v^4*N^2-V^2)*(v^4*N^2-W^2)*(v^6*N^4-1))
     else -(v^10*N^4-1)*(v^4*N^2*V^2-1)*(v^4*N^2*W^2-1)/
      (N^2*v^6*(v^4*N^2-V^2)*(v^4*N^2-W^2)*(v^6*N^4-1)))
theorem nodeN_expanded (p : Bool) (v N V W : K) (hv : v ≠ 0)
    (hN : N ≠ 0) (hV : V ≠ 0) (hW : W ≠ 0)
    (hd : v^2-1 ≠ 0) (hp : v^6*N^4-1 ≠ 0)
    (hNV : v^4*N^2-V^2 ≠ 0) (hNW : v^4*N^2-W^2 ≠ 0) :
    nodeN p v N V W = nodeNExpanded p v N V W := by
  ext i j
  fin_cases i <;> fin_cases j <;> cases p <;>
    simp [nodeN,nodeNExpanded,ChannelState811.upper,TwoIndexChannel.shiftWeight,Q,zpow_neg] <;>
    field_simp [hv,hN,hV,hd,hp,hNV,hW,hNW] <;> ring_nf

private theorem odd_den (v : K) [Ore.QGeneric v] (n : ℕ) :
    v^6*(v^n)^4-1 ≠ 0 := by
  rw [← pow_mul,← pow_add]
  exact power_minus_ne v _ (by omega)
private theorem color_den (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    v^4*(v^n)^2-(v^k)^2 ≠ 0 := by
  rw [← pow_mul,← pow_mul,← pow_add]
  exact power_difference_ne v _ _ (by omega)
/-- Actual local matrix equals the factored solver chart in its declared domain. -/
theorem leafK_at (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ)  :
    ChannelState811.leafK p v n k = leafKExpanded p v (v^n) (v^k) := by
  rw [leafK_eq]
  have hv := Ore.QGeneric.ne_zero (q := v)
  apply leafK_expanded
  all_goals first | exact hv | exact pow_ne_zero _ hv | exact power_minus_ne v 2 (by omega) | exact odd_den v n | skip
/-- Actual local matrix equals the factored solver chart in its declared domain. -/
theorem leafN_at (p : Bool) (v : K) [Ore.QGeneric v] (n k : ℕ) (hk : k ≤ n+1) :
    ChannelState811.leafN p v n k = leafNExpanded p v (v^n) (v^k) := by
  rw [leafN_eq]
  have hv := Ore.QGeneric.ne_zero (q := v)
  apply leafN_expanded
  all_goals first | exact hv | exact pow_ne_zero _ hv | exact power_minus_ne v 2 (by omega) | exact odd_den v n | skip
  all_goals apply color_den v n <;> assumption
/-- Actual local matrix equals the factored solver chart in its declared domain. -/
theorem nodeK_at (p : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ)  :
    ChannelState811.nodeK p v n k l = nodeKExpanded p v (v^n) (v^k) (v^l) := by
  rw [nodeK_eq]
  have hv := Ore.QGeneric.ne_zero (q := v)
  apply nodeK_expanded
  all_goals first | exact hv | exact pow_ne_zero _ hv | exact power_minus_ne v 2 (by omega) | exact odd_den v n | skip
/-- Actual local matrix equals the factored solver chart in its declared domain. -/
theorem nodeN_at (p : Bool) (v : K) [Ore.QGeneric v] (n k l : ℕ) (hk : k ≤ n+1) (hl : l ≤ n+1) :
    ChannelState811.nodeN p v n k l = nodeNExpanded p v (v^n) (v^k) (v^l) := by
  rw [nodeN_eq]
  have hv := Ore.QGeneric.ne_zero (q := v)
  apply nodeN_expanded
  all_goals first | exact hv | exact pow_ne_zero _ hv | exact power_minus_ne v 2 (by omega) | exact odd_den v n | skip
  all_goals apply color_den v n <;> assumption

end
end JonesRec.Holonomic.ChannelLocalRational811
