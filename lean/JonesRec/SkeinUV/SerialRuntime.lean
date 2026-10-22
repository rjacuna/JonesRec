import JonesRec.SkeinUV.SerialReadout

/-! Literal integer-specialized serial_step tuple updates. Invalid source
lengths are excluded by the admissible frontier invariant, not repaired by
truncated zips. -/
namespace JonesRec.SkeinUV.Serial
open JonesRec.TLC FuseLocal
noncomputable section
variable {K : Type*} [Field K]

def rows (A : K) (colors state : List ℕ) : Morse.Event → List (List ℕ × K)
  | .crossing k sign =>
    let a := colors.getD (k-1) 0
    let b := colors.getD k 0
    if k=1 then [(state,Engine.twist A a b (state.getD 0 0) sign)] else
    let x := if 3 ≤ k then state.getD (k-3) 0 else colors.headD 0
    let y := state.getD (k-1) 0
    let i := state.getD (k-2) 0
    (integerCandidates x b a y).map fun j =>
      (replace state (k-2) j,exchange A x a b y sign i j)
  | .cup p =>
    if p=0 then (if colors=[] then [([0],1)] else [(0::colors.headD 0::state,1)]) else
    let x := if 1 < p then state.getD (p-2) 0 else colors.headD 0
    (integerCandidates x 1 x 1).map fun i =>
      (state.take (p-1) ++ i::x::state.drop (p-1),Engine.recouple A 1 1 0 x x i)
  | .cap p =>
    let a := colors.getD p 0
    if p=0 then
      if state.getD 0 0=0 then [(state.drop 2,Engine.loop A a)] else []
    else
      let x := if 1 < p then state.getD (p-2) 0 else colors.headD 0
      let i := state.getD (p-1) 0
      let y := state.getD p 0
      if y=x then [(state.take (p-1)++state.drop (p+1),Engine.recouple A x a i a x 0*Engine.loop A a)] else []
  | .block _ _ => []

def kernel (A : K) (colors : List ℕ) (event : Morse.Event) (state : List ℕ) : List ℕ →₀ K :=
  Frontier.collect (rows A colors state event)

def step (A : K) (colors : List ℕ) (event : Morse.Event) : (List ℕ →₀ K) →ₗ[K] (List ℕ →₀ K) :=
  Frontier.step (kernel A colors event)

namespace CrossingLayout

theorem a_index (s : CrossingLayout) : s.colors.getD (s.position-1) 0=s.a := by
  simp [colors,position,List.append_assoc]

theorem b_index (s : CrossingLayout) : s.colors.getD s.position 0=s.b := by
  simp [colors,position,List.append_assoc]

theorem head_color (s : CrossingLayout) : s.colors.headD 0=s.first := by
  simp [colors]

theorem rows_eq (A : K) (s : CrossingLayout) (i : ℕ) (sign : Bool) :
    rows A s.colors (s.state i) (.crossing s.position sign) =
      (integerCandidates s.prefixTree.colour s.b s.a s.terminal).map fun j =>
        (s.state j,exchange A s.prefixTree.colour s.a s.b s.terminal sign i j) := by
  have hp : s.position ≠ 1 := by have h := s.position_valid; omega
  simp only [rows,s.a_index,s.b_index,if_neg hp,s.head_color]
  rw [s.previous_runtime,s.terminal_index,s.old_index]
  simp only [s.replacement]

end CrossingLayout
end
end JonesRec.SkeinUV.Serial
#print axioms JonesRec.SkeinUV.Serial.CrossingLayout.rows_eq
