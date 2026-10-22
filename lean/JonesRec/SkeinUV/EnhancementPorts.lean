import JonesRec.SkeinUV.Enhancement
import Mathlib.Data.List.FinRange

/-! Exhaustive local port correspondence for graph_bracket.py. The boundary
is left open. Comparison is over integer Laurent coefficients, without
numerical specialization. These finite tables cover every local rotation,
not a sample of knot diagrams. -/
namespace JonesRec.SkeinUV.EnhancementPorts
set_option maxRecDepth 100000
set_option maxHeartbeats 0
structure Graph where
  crossings : ℕ
  boundary : ℕ
  edges : List ℕ
  deriving DecidableEq, Repr

def H (v j : ℕ) := 4*v+j%4

def make (n : ℕ) (internal : List (ℕ × ℕ)) (external : List ℕ) : Graph :=
  let pairs := internal ++ external.zipIdx.map (fun (v,i) => (v,4*n+i))
  ⟨n,external.length,(List.range (4*n+external.length)).map fun v =>
    ((pairs.findSome? fun (a,b) => if a=v then some b else if b=v then some a else none).getD v)⟩

def edge (g : Graph) (v : ℕ) := g.edges[v]!

def smooth (bits v : ℕ) : ℕ :=
  let j := v%4
  H (v/4) (if (bits / 2^(v/4))%2=0 then (if j%2=0 then j+1 else j-1) else 3-j)

def walk (g : Graph) (bits : ℕ) : ℕ → ℕ → List ℕ → ℕ × List ℕ
  | 0, v, seen => (v,seen)
  | fuel+1, v, seen =>
    if 4*g.crossings ≤ v ∨ v∈seen then (v,seen)
    else walk g bits fuel (edge g (smooth bits v)) (v::smooth bits v::seen)

def component (g : Graph) (bits start : ℕ) := walk g bits (4*g.crossings+1) start []

def loopCount (g : Graph) (bits : ℕ) : ℕ :=
  ((List.range (4*g.crossings)).foldl (fun (seen,count) v =>
    if v∈seen then (seen,count) else
      let (last,visited) := component g bits v
      (visited++seen,count+if last<4*g.crossings then 1 else 0)) ([],0)).2

def boundaryMatching (g : Graph) (bits : ℕ) : List ℕ :=
  (List.range g.boundary).map fun i =>
    (component g bits (edge g (4*g.crossings+i))).1-4*g.crossings

abbrev Key := List ℕ × ℤ
abbrev Polynomial := List (Key × ℤ)

def delta : ℕ → List (ℤ × ℤ)
  | 0 => [(0,1)]
  | n+1 => (delta n).flatMap fun (power,c) => [(power+2,-c),(power-2,-c)]

def crossingPower (n bits : ℕ) : ℤ :=
  ((List.range n).map fun v => if (bits/2^v)%2=0 then (-1:ℤ) else 1).sum

def bracket (g : Graph) : Polynomial :=
  (List.range (2^g.crossings)).flatMap fun bits =>
    (delta (loopCount g bits)).map fun (power,c) =>
      ((boundaryMatching g bits,crossingPower g.crossings bits+power),c)

def scale (power c : ℤ) (p : Polynomial) : Polynomial :=
  p.map fun ((matching,e),a) => ((matching,e+power),c*a)

def coefficient : Polynomial → Key → ℤ
  | [], _ => 0
  | (key,c)::rest, k => (if key=k then c else 0)+coefficient rest k

def equal (p q : Polynomial) : Bool :=
  (p++q).all fun term => decide (coefficient p term.1=coefficient q term.1)

private theorem coefficient_zero (p : Polynomial) (k : Key)
    (h : ∀ t∈p, t.1≠k) : coefficient p k=0 := by
  induction p with
  | nil => rfl
  | cons t rest ih =>
    simp only [coefficient,if_neg (h t (by simp)),zero_add]
    exact ih (fun t ht => h t (by simp [ht]))

/-- The finite comparison proves equality at every matching and exponent. -/
theorem equal_sound {p q : Polynomial} (h : equal p q=true) :
    ∀ k, coefficient p k=coefficient q k := by
  intro k
  have hall := List.all_eq_true.mp h
  by_cases hk : ∃ t∈p++q, t.1=k
  · obtain ⟨t,ht,rfl⟩ := hk
    exact of_decide_eq_true (hall t ht)
  · have hz : ∀ t∈p++q, t.1≠k := by
      intro t ht he
      exact hk ⟨t,ht,he⟩
    rw [coefficient_zero p k (fun t ht => hz t (List.mem_append_left _ ht)),
        coefficient_zero q k (fun t ht => hz t (List.mem_append_right _ ht))]

def r1 (h : ℕ) : Graph :=
  make 1 [(h,(h+3)%4)] ((List.range 4).filter fun i => i≠h ∧ i≠(h+3)%4)
def straight : Graph := ⟨0,2,[1,0]⟩
def r1Power (h : ℕ) : ℤ := if h%2=1 then -3 else 3

def r2 (h d : ℕ) : Graph :=
  let inside := [(H 0 h,H 1 d),(H 1 (d+1),H 0 (h+3))]
  make 2 inside ((List.range 8).filter fun i => inside.all fun (a,b) => i≠a ∧ i≠b)
def opposite (v : ℕ) := H (v/4) (v%4+2)
def through (g : Graph) : Graph :=
  let follow := fun start => (List.range (4*g.crossings+1)).foldl
    (fun v _ => if 4*g.crossings≤v then v else edge g (opposite v)) start
  ⟨0,g.boundary,(List.range g.boundary).map fun i =>
    follow (edge g (4*g.crossings+i))-4*g.crossings⟩

def r3Before (a b c : ℕ) : Graph :=
  make 3 [(H 0 (a+1),H 1 b),(H 1 (b+1),H 2 c),(H 2 (c+1),H 0 a)]
    [H 2 (c+3),H 2 (c+2),H 0 (a+3),H 0 (a+2),H 1 (b+3),H 1 (b+2)]
def r3After (a b c : ℕ) : Graph :=
  make 3 [(H 0 (a+3),H 1 (b+2)),(H 1 (b+3),H 2 (c+2)),(H 2 (c+3),H 0 (a+2))]
    [H 0 a,H 1 (b+1),H 1 b,H 2 (c+1),H 2 c,H 0 (a+1)]

/-- All four curl rotations, retaining the sign and avoiding double-counting. -/
theorem r1_all : (List.range 4).all (fun h =>
    equal (bracket (r1 h)) (scale (r1Power h) (-1) (bracket straight)))=true := by decide
/-- All eight admissible R2 port choices. -/
theorem r2_all : (List.range 4).all (fun h => (List.range 4).all fun d =>
    if h%2=d%2 then equal (bracket (r2 h d)) (bracket (through (r2 h d))) else true)=true := by decide
/-- Every normalized R3 choice: the second head is even, the third odd. -/
theorem r3_all : (List.range 4).all (fun a => [0,2].all fun b => [1,3].all fun c =>
    equal (bracket (r3Before a b c)) (bracket (r3After a b c)))=true := by decide


/-- Port arities, bounds, nondegeneracy and reciprocal adjacency. -/
def wellTyped (g : Graph) : Bool := decide
  (g.edges.length=4*g.crossings+g.boundary ∧
    ∀ i : Fin g.edges.length, edge g i.val<g.edges.length ∧
      edge g i.val≠i.val ∧ edge g (edge g i.val)=i.val)

def allGraphs : List Graph :=
  [straight] ++ (List.range 4).map r1 ++
  (List.range 4).flatMap (fun h => (List.range 4).flatMap fun d =>
    if h%2=d%2 then [r2 h d,through (r2 h d)] else []) ++
  (List.range 4).flatMap (fun a => [0,2].flatMap fun b => [1,3].flatMap fun c =>
    [r3Before a b c,r3After a b c])

/-- Every source and destination template is a well-typed open graph. -/
theorem all_wellTyped : allGraphs.all wellTyped=true := by decide

/-- Each complete smoothing has a reciprocal, fixed-point-free matching
on exactly the external boundary, with no invalid boundary index. -/
def smoothingTyped (g : Graph) (bits : ℕ) : Bool :=
  let m := boundaryMatching g bits
  decide (m.length=g.boundary ∧ ∀ i : Fin m.length,
    m[i.val]! < m.length ∧ m[i.val]! ≠ i.val ∧ m[m[i.val]!]! = i.val)

theorem all_smoothings_typed : allGraphs.all (fun g =>
    (List.range (2^g.crossings)).all (smoothingTyped g))=true := by decide

theorem r1_correspondence (h : ℕ) (hh : h<4) : ∀ k,
    coefficient (bracket (r1 h)) k =
      coefficient (scale (r1Power h) (-1) (bracket straight)) k :=
  equal_sound (List.all_eq_true.mp r1_all h (List.mem_range.mpr hh))

theorem r2_correspondence (h d : ℕ) (hh : h<4) (hd : d<4)
    (hp : h%2=d%2) : ∀ k,
    coefficient (bracket (r2 h d)) k=coefficient (bracket (through (r2 h d))) k := by
  have h₁ := List.all_eq_true.mp r2_all h (List.mem_range.mpr hh)
  have h₂ := List.all_eq_true.mp h₁ d (List.mem_range.mpr hd)
  exact equal_sound (by simpa [hp] using h₂)

theorem r3_correspondence (a b c : ℕ) (ha : a<4)
    (hb : b∈[0,2]) (hc : c∈[1,3]) : ∀ k,
    coefficient (bracket (r3Before a b c)) k=coefficient (bracket (r3After a b c)) k :=
  equal_sound (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp r3_all a (List.mem_range.mpr ha)) b hb) c hc)

/-- Apply any exterior linear observation to the finite coefficient identity.
Choose the union of both supports for the complete local contraction. -/
theorem exterior_equal {M : Type*} [AddCommGroup M] {p q : Polynomial}
    (h : equal p q=true) (keys : Finset Key) (exterior : Key → M) :
    (∑ k∈keys, coefficient p k • exterior k)=
      ∑ k∈keys, coefficient q k • exterior k := by
  apply Finset.sum_congr rfl
  intro k hk
  rw [equal_sound h k]

section Winding
variable {W V : Type*} [AddCommGroup W]

/-- Exactly w + pot[source] - pot[destination] in graph_bracket.r3. -/
def transport (p q w : W) := w+p-q

theorem transport_comp (p q r u v : W) :
    transport p q u+transport q r v=transport p r (u+v) := by
  unfold transport
  abel

def pathWeight (steps : List (V × W)) : W := (steps.map Prod.snd).sum

def endpoint (start : V) : List (V × W) → V
  | [] => start
  | (next,_)::steps => endpoint next steps

def transportedPath (pot : V → W) (start : V) : List (V × W) → W
  | [] => 0
  | (next,w)::steps => transport (pot start) (pot next) w+transportedPath pot next steps

/-- Complete path labels telescope; no bound on path length is assumed. -/
theorem transport_path (pot : V → W) (start : V) (steps : List (V × W)) :
    transportedPath pot start steps=
      pathWeight steps+pot start-pot (endpoint start steps) := by
  induction steps generalizing start with
  | nil => simp [transportedPath,pathWeight,endpoint]
  | cons step steps ih =>
    simp only [transportedPath,endpoint,pathWeight,List.map_cons,List.sum_cons]
    rw [ih]
    simp only [pathWeight]
    unfold transport
    abel

theorem transport_cycle (pot : V → W) (start : V) (steps : List (V × W))
    (closed : endpoint start steps=start) :
    transportedPath pot start steps=pathWeight steps := by
  rw [transport_path,closed]
  abel
end Winding

end JonesRec.SkeinUV.EnhancementPorts
#print axioms JonesRec.SkeinUV.EnhancementPorts.r1_all
#print axioms JonesRec.SkeinUV.EnhancementPorts.r2_all
#print axioms JonesRec.SkeinUV.EnhancementPorts.r3_all
#print axioms JonesRec.SkeinUV.EnhancementPorts.equal_sound

#print axioms JonesRec.SkeinUV.EnhancementPorts.all_wellTyped
#print axioms JonesRec.SkeinUV.EnhancementPorts.transport_path
#print axioms JonesRec.SkeinUV.EnhancementPorts.exterior_equal

#print axioms JonesRec.SkeinUV.EnhancementPorts.all_smoothings_typed
