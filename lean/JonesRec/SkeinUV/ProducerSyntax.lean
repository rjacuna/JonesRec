import JonesRec.SkeinUV.ProducerNative
import JonesRec.SkeinUV.AffineExport

/-! A field-free, inspectable circuit for the complete producer. Tags retain
all scalar arguments, so a checker can verify both control flow and scalar
bindings before interpreting any field values. -/
namespace JonesRec.SkeinUV.Producer
namespace Syntax
open FusionSequence FuseLocal

inductive Query (C : Type*) where
  | recouple (a b i c d j : C)
  | twist (a b c : C) (positive : Bool)
  | delta (a : C)
  | norm (colors state : List C) (p n : ℕ)
  | eigen (a : C)
  | frame (f : ℤ)
  deriving DecidableEq

inductive Expr (C : Type*) where
  | constant (q : ℚ)
  | atom (q : Query C)
  | add (x y : Expr C)
  | mul (x y : Expr C)
  | pow (x : Expr C) (n : ℕ)
  deriving DecidableEq

instance {C : Type*} : OfNat (Expr C) 0 := ⟨.constant 0⟩
instance {C : Type*} : OfNat (Expr C) 1 := ⟨.constant 1⟩
instance {C : Type*} : Mul (Expr C) := ⟨.mul⟩
instance {C : Type*} : Add (Expr C) := ⟨.add⟩
instance {C : Type*} : Pow (Expr C) ℕ := ⟨.pow⟩

def sum {C : Type*} (xs : List (Expr C)) : Expr C := xs.foldr (.add) 0

def scalars (C : Type*) : Scalars C (Expr C) where
  recouple a b i c d j := .atom (.recouple a b i c d j)
  twist a b c p := .atom (.twist a b c p)
  delta a := .atom (.delta a)
  norm colors state p n := .atom (.norm colors state p n)
  eigen a := .atom (.eigen a)
  frame f := .atom (.frame f)

variable {C : Type*} [DecidableEq C]

def serialRows (g : Geometry C) (s : Scalars C (Expr C)) (colors state : List C) : Morse.Event → Paths C (Expr C)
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
            s.recouple x a i b y e * s.twist a b e sign * s.recouple b a e y x j) |> sum)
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


def expand (kernel : List C → Paths C (Expr C)) (paths : Paths C (Expr C)) : Paths C (Expr C) :=
  paths.flatMap fun row => (kernel row.1).map fun dest => (dest.1,row.2*dest.2)

def serial (g : Geometry C) (s : Scalars C (Expr C)) : List C → List Morse.Event → Paths C (Expr C) → List C × Paths C (Expr C)
  | colors, [], paths => (colors,paths)
  | colors, event::events, paths =>
    serial g s (nextColors g colors event) events (expand (fun state => serialRows g s colors state event) paths)

def fusionRow (g : Geometry C) (s : Scalars C (Expr C)) (fallback : C) (block : List C)
    (outside : Key C) (stage : ℕ) (inner : List C) : Paths C (Expr C) :=
  let q := parameters fallback block outside stage inner
  (g.candidates q.previous q.following q.u q.terminal).map fun e =>
    (replace inner stage e,s.recouple q.u q.previous q.old q.following q.terminal e)

def fusionStages (g : Geometry C) (s : Scalars C (Expr C)) (fallback : C) (block : List C)
    (outside : Key C) : List ℕ → Paths C (Expr C) → Paths C (Expr C)
  | [], paths => paths
  | stage::stages, paths => fusionStages g s fallback block outside stages
      (expand (fusionRow g s fallback block outside stage) paths)

/-- Direct expansion of each source path. `grouped_eq_direct` identifies this
with the runtime's group/process/ungroup schedule. -/
def fuse (g : Geometry C) (s : Scalars C (Expr C)) (colors : List C) (p n : ℕ) (paths : Paths C (Expr C)) : Paths C (Expr C) :=
  paths.flatMap fun row =>
    let packed := split (p-1) (n-1) row.1
    (fusionStages g s (colors.headD g.zero) ((colors.drop p).take n) packed.1
      (List.range (n-1)) [(packed.2,row.2)]).map fun dest => (join (packed.1,dest.1),dest.2)

def blockChannel (g : Geometry C) (colors state : List C) (p n : ℕ) : C :=
  if n=1 then colors.getD p g.zero else state.getD (p+n-3) g.zero

/-- The double path sum is exactly dictionary intersection after duplicate
keys have been added. It includes the complete norm and framing factors. -/
def moment (g : Geometry C) (s : Scalars C (Expr C)) (colors : List C) (p n : ℕ)
    (left right : Paths C (Expr C)) (framing : ℤ) (power : ℕ) : Expr C :=
  (left.flatMap fun l => right.map fun r =>
    if l.1=r.1 then l.2*r.2*s.norm colors l.1 p n *
      s.eigen (blockChannel g colors l.1 p n)^power * s.frame framing else 0) |> sum

/-- A marked diagram is evaluated by its two independently contracted halves,
then complete block fusion, intersection, norm and every requested moment. -/
def columns (g : Geometry C) (s : Scalars C (Expr C)) (initial : List C)
    (left right : List Morse.Event) (root : C) (p n : ℕ) (framing : ℤ) (count : ℕ) : List (Expr C) :=
  let l := serial g s initial left [([root],1)]
  let r := serial g s initial right [([root],1)]
  (List.range count).map fun power =>
    moment g s l.1 p n (fuse g s l.1 p n l.2) (fuse g s r.1 p n r.2) framing power


variable {K : Type*} [Field K]

def Query.value (s : Scalars C K) : Query C → K
  | .recouple a b i c d j => s.recouple a b i c d j
  | .twist a b c sign => s.twist a b c sign
  | .delta a => s.delta a
  | .norm colors state p n => s.norm colors state p n
  | .eigen a => s.eigen a
  | .frame f => s.frame f

def Expr.eval (f : ℚ →+* K) (values : Query C → K) : Expr C → K
  | .constant q => f q
  | .atom q => values q
  | .add x y => x.eval f values+y.eval f values
  | .mul x y => x.eval f values*y.eval f values
  | .pow x n => (x.eval f values)^n

@[simp] theorem Expr.eval_pow (f : ℚ →+* K) (values : Query C → K) (x : Expr C) (n : ℕ) :
    (x^n).eval f values=(x.eval f values)^n := rfl


def evalScalars (f : ℚ →+* K) (values : Query C → K) (s : Scalars C (Expr C)) : Scalars C K where
  recouple a b i c d j := (s.recouple a b i c d j).eval f values
  twist a b c sign := (s.twist a b c sign).eval f values
  delta a := (s.delta a).eval f values
  norm colors state p n := (s.norm colors state p n).eval f values
  eigen a := (s.eigen a).eval f values
  frame n := (s.frame n).eval f values

def evalPaths (f : ℚ →+* K) (values : Query C → K) (xs : Paths C (Expr C)) : Paths C K :=
  xs.map fun row => (row.1,row.2.eval f values)

theorem eval_sum (f : ℚ →+* K) (values : Query C → K) (xs : List (Expr C)) :
    (sum xs).eval f values=(xs.map (Expr.eval f values)).sum := by
  induction xs with
  | nil => exact map_zero f
  | cons x xs ih => simpa only [sum,List.foldr_cons,Expr.eval,List.map_cons,List.sum_cons] using congrArg (x.eval f values+·) ih

theorem serialRows_eval (f : ℚ →+* K) (values : Query C → K)
    (g : Geometry C) (s : Scalars C (Expr C)) (colors state : List C) (event : Morse.Event) :
    evalPaths f values (serialRows g s colors state event)=
      Producer.serialRows g (evalScalars f values s) colors state event := by
  cases event with
  | crossing k sign =>
    simp only [serialRows,Producer.serialRows]
    split_ifs <;> simp [evalPaths,evalScalars,Expr.eval,eval_sum,List.map_map,Function.comp_def]
  | cup p =>
    simp only [serialRows,Producer.serialRows]
    split_ifs <;> simp [evalPaths,evalScalars,Expr.eval,List.map_map,Function.comp_def]
  | cap p =>
    simp only [serialRows,Producer.serialRows]
    split_ifs <;> simp [evalPaths,evalScalars,Expr.eval,List.map_map,Function.comp_def]
  | block p n => rfl

theorem expand_eval (f : ℚ →+* K) (values : Query C → K)
    (kernel : List C → Paths C (Expr C)) (paths : Paths C (Expr C)) :
    evalPaths f values (expand kernel paths)=
      Producer.expand (fun state => evalPaths f values (kernel state)) (evalPaths f values paths) := by
  simp [evalPaths,expand,Producer.expand,List.map_flatMap,List.flatMap_map,List.map_map,Expr.eval,Function.comp_def]

theorem serial_eval (f : ℚ →+* K) (values : Query C → K)
    (g : Geometry C) (s : Scalars C (Expr C)) (colors : List C)
    (events : List Morse.Event) (paths : Paths C (Expr C)) :
    (Producer.serial g (evalScalars f values s) colors events (evalPaths f values paths)).1=
      (serial g s colors events paths).1 ∧
    (Producer.serial g (evalScalars f values s) colors events (evalPaths f values paths)).2=
      evalPaths f values (serial g s colors events paths).2 := by
  induction events generalizing colors paths with
  | nil => exact ⟨rfl,rfl⟩
  | cons event events ih =>
    simp only [Producer.serial,serial]
    rw [← show evalPaths f values (expand (fun state => serialRows g s colors state event) paths)=
      Producer.expand (fun state => Producer.serialRows g (evalScalars f values s) colors state event)
        (evalPaths f values paths) from by rw [expand_eval]; simp only [serialRows_eval]]
    exact ih _ _

theorem fusionRow_eval (f : ℚ →+* K) (values : Query C → K)
    (g : Geometry C) (s : Scalars C (Expr C)) (fallback : C) (block : List C)
    (outside : Key C) (stage : ℕ) (inner : List C) :
    evalPaths f values (fusionRow g s fallback block outside stage inner)=
      Producer.fusionRow g (evalScalars f values s) fallback block outside stage inner := by
  simp [fusionRow,Producer.fusionRow,evalPaths,evalScalars,List.map_map,Function.comp_def]

theorem fusionStages_eval (f : ℚ →+* K) (values : Query C → K)
    (g : Geometry C) (s : Scalars C (Expr C)) (fallback : C) (block : List C)
    (outside : Key C) (stages : List ℕ) (paths : Paths C (Expr C)) :
    Producer.fusionStages g (evalScalars f values s) fallback block outside stages (evalPaths f values paths)=
      evalPaths f values (fusionStages g s fallback block outside stages paths) := by
  induction stages generalizing paths with
  | nil => rfl
  | cons stage stages ih =>
    simp only [fusionStages,Producer.fusionStages]
    rw [← show evalPaths f values (expand (fusionRow g s fallback block outside stage) paths)=
      Producer.expand (Producer.fusionRow g (evalScalars f values s) fallback block outside stage)
        (evalPaths f values paths) from by rw [expand_eval]; simp only [fusionRow_eval]]
    exact ih _

theorem fuse_eval (f : ℚ →+* K) (values : Query C → K)
    (g : Geometry C) (s : Scalars C (Expr C)) (colors : List C) (p n : ℕ) (paths : Paths C (Expr C)) :
    Producer.fuse g (evalScalars f values s) colors p n (evalPaths f values paths)=
      evalPaths f values (fuse g s colors p n paths) := by
  simp only [Producer.fuse,fuse,evalPaths,List.flatMap_map,List.map_flatMap,Function.comp_def]
  congr 1
  funext row
  have h := fusionStages_eval f values g s (colors.headD g.zero) ((colors.drop p).take n)
    (split (p-1) (n-1) row.1).1 (List.range (n-1)) [((split (p-1) (n-1) row.1).2,row.2)]
  simpa [evalPaths,List.map_map,Function.comp_def] using congrArg
    (fun xs => xs.map fun dest => (join ((split (p-1) (n-1) row.1).1,dest.1),dest.2)) h

theorem moment_eval (f : ℚ →+* K) (values : Query C → K)
    (g : Geometry C) (s : Scalars C (Expr C)) (colors : List C) (p n : ℕ)
    (left right : Paths C (Expr C)) (framing : ℤ) (power : ℕ) :
    (moment g s colors p n left right framing power).eval f values=
      Producer.moment g (evalScalars f values s) colors p n (evalPaths f values left)
        (evalPaths f values right) framing power := by
  simp [moment,Producer.moment,evalPaths,evalScalars,eval_sum,Expr.eval,blockChannel,
    Producer.blockChannel,List.map_flatMap,List.flatMap_map,List.map_map,Function.comp_def,apply_ite]

theorem columns_eval (f : ℚ →+* K) (values : Query C → K)
    (g : Geometry C) (s : Scalars C (Expr C)) (initial : List C)
    (left right : List Morse.Event) (root : C) (p n : ℕ) (framing : ℤ) (count : ℕ) :
    (columns g s initial left right root p n framing count).map (Expr.eval f values)=
      Producer.columns g (evalScalars f values s) initial left right root p n framing count := by
  have hl := serial_eval f values g s initial left [([root],1)]
  have hr := serial_eval f values g s initial right [([root],1)]
  have hinit : evalPaths f values [([root],(1:Expr C))]=[([root],(1:K))] := by simp [evalPaths,Expr.eval]
  rw [hinit] at hl hr
  simp only [columns,Producer.columns,hl.1,hr.1,hl.2,hr.2,List.map_map,Function.comp_def,fuse_eval, moment_eval]

end Syntax
end JonesRec.SkeinUV.Producer
#print axioms JonesRec.SkeinUV.Producer.Syntax.columns_eval
