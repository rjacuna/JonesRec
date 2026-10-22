import JonesRec.SkeinUV.SerialCorrectness
import JonesRec.SkeinUV.ProductionUV
import JonesRec.SkeinUV.EncirclingProduction
import Mathlib.Algebra.MvPolynomial.Eval

/-! The complete coefficient-polymorphic producer kernel. Lists retain every
path; `Frontier.collect` is the proved additive dictionary accumulation. Thus
normalization, collisions and deletion of zero coefficients cannot change its
meaning. No local scalar equality is an input to this algorithm. -/
namespace JonesRec.SkeinUV.Producer
open FusionSequence FuseLocal
noncomputable section

structure Scalars (C R : Type*) where
  recouple : C → C → C → C → C → C → R
  twist : C → C → C → Bool → R
  delta : C → R
  norm : List C → List C → ℕ → ℕ → R
  eigen : C → R
  frame : ℤ → R

structure Geometry (C : Type*) where
  zero : C
  one : C
  candidates : C → C → C → C → List C

variable {C R S : Type*} [DecidableEq C] [CommRing R] [CommRing S]

abbrev Paths (C R : Type*) := List (List C × R)

def nextColors (g : Geometry C) (colors : List C) : Morse.Event → List C
  | .crossing k _ => colors.take (k-1) ++ [colors.getD k g.zero,colors.getD (k-1) g.zero] ++ colors.drop (k+1)
  | .cup p => colors.take p ++ [g.one,g.one] ++ colors.drop p
  | .cap p => colors.take p ++ colors.drop (p+2)
  | .block _ _ => colors

def serialRows (g : Geometry C) (s : Scalars C R) (colors state : List C) : Morse.Event → Paths C R
  | .crossing k sign =>
    let a := colors.getD (k-1) g.zero
    let b := colors.getD k g.zero
    if k=1 then [(state,s.twist a b (state.getD 0 g.zero) sign)] else
      let x := if 3≤k then state.getD (k-3) g.zero else colors.headD g.zero
      let y := state.getD (k-1) g.zero
      let i := state.getD (k-2) g.zero
      (g.candidates x b a y).map fun j =>
        (replace state (k-2) j,
          ((g.candidates a b x y).map fun e =>
            s.recouple x a i b y e * s.twist a b e sign * s.recouple b a e y x j).sum)
  | .cup p =>
    if p=0 then
      if colors=[] then [([g.zero],1)] else [(g.zero::colors.headD g.zero::state,1)]
    else
      let x := if 1<p then state.getD (p-2) g.zero else colors.headD g.zero
      (g.candidates x g.one x g.one).map fun i =>
        (state.take (p-1) ++ i::x::state.drop (p-1),s.recouple g.one g.one g.zero x x i)
  | .cap p =>
    let a := colors.getD p g.zero
    if p=0 then
      if state.getD 0 g.zero=g.zero then [(state.drop 2,s.delta a)] else []
    else
      let x := if 1<p then state.getD (p-2) g.zero else colors.headD g.zero
      let i := state.getD (p-1) g.zero
      if state.getD p g.zero=x then
        [(state.take (p-1)++state.drop (p+1),s.recouple x a i a x g.zero*s.delta a)]
      else []
  | .block _ _ => []


def expand (kernel : List C → Paths C R) (paths : Paths C R) : Paths C R :=
  paths.flatMap fun row => (kernel row.1).map fun dest => (dest.1,row.2*dest.2)

def serial (g : Geometry C) (s : Scalars C R) : List C → List Morse.Event → Paths C R → List C × Paths C R
  | colors, [], paths => (colors,paths)
  | colors, event::events, paths =>
    serial g s (nextColors g colors event) events (expand (fun state => serialRows g s colors state event) paths)

def fusionRow (g : Geometry C) (s : Scalars C R) (fallback : C) (block : List C)
    (outside : Key C) (stage : ℕ) (inner : List C) : Paths C R :=
  let q := parameters fallback block outside stage inner
  (g.candidates q.previous q.following q.u q.terminal).map fun e =>
    (replace inner stage e,s.recouple q.u q.previous q.old q.following q.terminal e)

def fusionStages (g : Geometry C) (s : Scalars C R) (fallback : C) (block : List C)
    (outside : Key C) : List ℕ → Paths C R → Paths C R
  | [], paths => paths
  | stage::stages, paths => fusionStages g s fallback block outside stages
      (expand (fusionRow g s fallback block outside stage) paths)

/-- Direct expansion of each source path. `grouped_eq_direct` identifies this
with the runtime's group/process/ungroup schedule. -/
def fuse (g : Geometry C) (s : Scalars C R) (colors : List C) (p n : ℕ) (paths : Paths C R) : Paths C R :=
  paths.flatMap fun row =>
    let packed := split (p-1) (n-1) row.1
    (fusionStages g s (colors.headD g.zero) ((colors.drop p).take n) packed.1
      (List.range (n-1)) [(packed.2,row.2)]).map fun dest => (join (packed.1,dest.1),dest.2)

def blockChannel (g : Geometry C) (colors state : List C) (p n : ℕ) : C :=
  if n=1 then colors.getD p g.zero else state.getD (p+n-3) g.zero

/-- The double path sum is exactly dictionary intersection after duplicate
keys have been added. It includes the complete norm and framing factors. -/
def moment (g : Geometry C) (s : Scalars C R) (colors : List C) (p n : ℕ)
    (left right : Paths C R) (framing : ℤ) (power : ℕ) : R :=
  (left.flatMap fun l => right.map fun r =>
    if l.1=r.1 then l.2*r.2*s.norm colors l.1 p n *
      s.eigen (blockChannel g colors l.1 p n)^power * s.frame framing else 0).sum

/-- A marked diagram is evaluated by its two independently contracted halves,
then complete block fusion, intersection, norm and every requested moment. -/
def columns (g : Geometry C) (s : Scalars C R) (initial : List C)
    (left right : List Morse.Event) (root : C) (p n : ℕ) (framing : ℤ) (count : ℕ) : List R :=
  let l := serial g s initial left [([root],1)]
  let r := serial g s initial right [([root],1)]
  (List.range count).map fun power =>
    moment g s l.1 p n (fuse g s l.1 p n l.2) (fuse g s r.1 p n r.2) framing power

def mapPaths (φ : R →+* S) (xs : Paths C R) : Paths C S := xs.map fun x => (x.1,φ x.2)

def Scalars.map (φ : R →+* S) (s : Scalars C R) : Scalars C S where
  recouple a b i c d j := φ (s.recouple a b i c d j)
  twist a b c pos := φ (s.twist a b c pos)
  delta a := φ (s.delta a)
  norm colors state p n := φ (s.norm colors state p n)
  eigen a := φ (s.eigen a)
  frame n := φ (s.frame n)

theorem serialRows_map (φ : R →+* S) (g : Geometry C) (s : Scalars C R)
    (colors state : List C) (event : Morse.Event) :
    mapPaths φ (serialRows g s colors state event)=serialRows g (s.map φ) colors state event := by
  cases event with
  | crossing k sign =>
    simp only [serialRows]
    split_ifs <;> simp [mapPaths,Scalars.map,List.map_map,Function.comp_def,map_list_sum,map_mul]
  | cup p =>
    simp only [serialRows]
    split_ifs <;> simp [mapPaths,Scalars.map,List.map_map,Function.comp_def]
  | cap p =>
    simp only [serialRows]
    split_ifs <;> simp [mapPaths,Scalars.map,List.map_map,Function.comp_def,map_mul]
  | block p n => rfl

theorem expand_map (φ : R →+* S) (kernel : List C → Paths C R) (paths : Paths C R) :
    mapPaths φ (expand kernel paths)=
      expand (fun state => mapPaths φ (kernel state)) (mapPaths φ paths) := by
  simp [mapPaths,expand,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,map_mul]

theorem serial_map (φ : R →+* S) (g : Geometry C) (s : Scalars C R)
    (colors : List C) (events : List Morse.Event) (paths : Paths C R) :
    (serial g (s.map φ) colors events (mapPaths φ paths)).1=(serial g s colors events paths).1 ∧
    (serial g (s.map φ) colors events (mapPaths φ paths)).2=mapPaths φ (serial g s colors events paths).2 := by
  induction events generalizing colors paths with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    simp only [serial]
    rw [← show mapPaths φ (expand (fun state => serialRows g s colors state e) paths)=
      expand (fun state => serialRows g (s.map φ) colors state e) (mapPaths φ paths) from by
        rw [expand_map]; simp only [serialRows_map]]
    exact ih _ _

theorem fusionRow_map (φ : R →+* S) (g : Geometry C) (s : Scalars C R)
    (fallback : C) (block : List C) (outside : Key C) (stage : ℕ) (inner : List C) :
    mapPaths φ (fusionRow g s fallback block outside stage inner)=
      fusionRow g (s.map φ) fallback block outside stage inner := by
  simp [fusionRow,mapPaths,Scalars.map,List.map_map,Function.comp_def]

theorem fusionStages_map (φ : R →+* S) (g : Geometry C) (s : Scalars C R)
    (fallback : C) (block : List C) (outside : Key C) (stages : List ℕ) (paths : Paths C R) :
    fusionStages g (s.map φ) fallback block outside stages (mapPaths φ paths)=
      mapPaths φ (fusionStages g s fallback block outside stages paths) := by
  induction stages generalizing paths with
  | nil => rfl
  | cons stage stages ih =>
    simp only [fusionStages]
    rw [← show mapPaths φ (expand (fusionRow g s fallback block outside stage) paths)=
      expand (fusionRow g (s.map φ) fallback block outside stage) (mapPaths φ paths) from by
        rw [expand_map]; simp only [fusionRow_map]]
    exact ih _

theorem fuse_map (φ : R →+* S) (g : Geometry C) (s : Scalars C R)
    (colors : List C) (p n : ℕ) (paths : Paths C R) :
    fuse g (s.map φ) colors p n (mapPaths φ paths)=mapPaths φ (fuse g s colors p n paths) := by
  simp only [fuse,mapPaths,List.flatMap_map,List.map_flatMap,Function.comp_def]
  congr 1
  funext row
  have h := fusionStages_map φ g s (colors.headD g.zero) ((colors.drop p).take n)
    (split (p-1) (n-1) row.1).1 (List.range (n-1)) [((split (p-1) (n-1) row.1).2,row.2)]
  simpa [mapPaths,List.map_map,Function.comp_def] using congrArg
    (fun xs => xs.map fun dest => (join ((split (p-1) (n-1) row.1).1,dest.1),dest.2)) h

theorem moment_map (φ : R →+* S) (g : Geometry C) (s : Scalars C R)
    (colors : List C) (p n : ℕ) (left right : Paths C R) (framing : ℤ) (power : ℕ) :
    moment g (s.map φ) colors p n (mapPaths φ left) (mapPaths φ right) framing power=
      φ (moment g s colors p n left right framing power) := by
  simp [moment,mapPaths,Scalars.map,List.flatMap_map,List.map_flatMap,List.map_map,
    Function.comp_def,map_list_sum,map_mul,map_pow,apply_ite]

theorem columns_map (φ : R →+* S) (g : Geometry C) (s : Scalars C R)
    (initial : List C) (left right : List Morse.Event) (root : C) (p n : ℕ)
    (framing : ℤ) (count : ℕ) :
    columns g (s.map φ) initial left right root p n framing count=
      (columns g s initial left right root p n framing count).map φ := by
  have hl := serial_map φ g s initial left [([root],1)]
  have hr := serial_map φ g s initial right [([root],1)]
  have hinit : mapPaths φ [([root],(1:R))]=[([root],(1:S))] := by simp [mapPaths]
  rw [hinit] at hl hr
  simp only [columns,hl.1,hr.1,hl.2,hr.2,fuse_map,moment_map,List.map_map,Function.comp_def]

end
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.columns_map
