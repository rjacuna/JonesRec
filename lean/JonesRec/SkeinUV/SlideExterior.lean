import JonesRec.SkeinUV.SlideClosure
import JonesRec.SkeinUV.SlideClearance
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Defs

/-! Concrete connector/basis exteriors and the induced linear gluing maps.
The maps are constructed on generators and descend through local skein
relations by their closure under admissible exterior insertion. No linear
`close j` map is an input to the construction. -/
namespace JonesRec.SkeinUV.SlideExterior
open SlideBasis SlideClosure
noncomputable section

/-- One complete polygonal component, with its signed framing correction. -/
structure Loop where
  count : ℕ
  vertex : Fin count → Point
  framing : ℤ := 0

def Loop.next (l : Loop) (i : Fin l.count) : Fin l.count :=
  ⟨(i.val+1)%l.count,Nat.mod_lt _ (Nat.zero_lt_of_lt i.isLt)⟩

def blend (a b : Point) (t : ℝ) : Point :=
  ((1-t)*a.1+t*b.1,(1-t)*a.2.1+t*b.2.1,(1-t)*a.2.2+t*b.2.2)

def Loop.trace (l : Loop) : Set Point :=
  {p | ∃ i : Fin l.count, ∃ t : ℝ, 0≤t ∧ t≤1 ∧
    blend (l.vertex i) (l.vertex (l.next i)) t=p}

def Loop.ofList (v : List Point) (framing : ℤ) : Loop :=
  ⟨v.length,fun i => v[i.val],framing⟩

abbrev Link := List Loop

def linkTrace (l : Link) : Set Point := {p | ∃ c∈l, p∈c.trace}

/-- Horizontal displacement is parameterized so the same theorem covers
the coordinate-dependent runtime perturbations as well as zero displacement.
The bound is already proved sufficient by `SlideBasis`. -/
structure BasisPerturbation where
  dx : ℕ → Fin 4 → ℝ
  dy : ℕ → Fin 4 → ℝ
  dx_bound : ∀ i k, |dx i k|≤1/32
  dy_bound : ∀ i k, |dy i k|≤1/32

def BasisPerturbation.zero : BasisPerturbation :=
  ⟨fun _ _ => 0,fun _ _ => 0,by intros; norm_num,by intros; norm_num⟩

def BasisPerturbation.vertex (δ : BasisPerturbation) (i : ℕ) (k : Fin 4) : Point :=
  ((SlideBasis.vertex i k).1+δ.dx i k,
   (SlideBasis.vertex i k).2.1+δ.dy i k,(SlideBasis.vertex i k).2.2)

def BasisPerturbation.loop (δ : BasisPerturbation) (i : ℕ) : Loop :=
  ⟨4,δ.vertex i,0⟩

/-- This is a list of j SEPARATE polygons, not a product in a skein quotient. -/
def BasisPerturbation.family (δ : BasisPerturbation) (j : ℕ) : Link :=
  List.ofFn (fun i : Fin j => δ.loop i.val)

@[simp] theorem BasisPerturbation.family_length (δ : BasisPerturbation) (j : ℕ) :
    (δ.family j).length=j := by simp [BasisPerturbation.family]

@[simp] theorem BasisPerturbation.family_get (δ : BasisPerturbation) (j : ℕ) (i : Fin j) :
    (δ.family j)[i.val]=δ.loop i.val := by simp [BasisPerturbation.family]

theorem BasisPerturbation.loop_fixed (δ : BasisPerturbation) (i : ℕ) :
    (δ.loop i).trace⊆fixed := by
  rintro p ⟨k,t,h0,h1,rfl⟩
  have hx := convex_bounds (-(1/32:ℝ)) (1/32) (δ.dx i k) (δ.dx i (SlideBasis.next k)) t
    (abs_le.mp (δ.dx_bound i k)) (abs_le.mp (δ.dx_bound i (SlideBasis.next k))) ⟨h0,h1⟩
  have hy := convex_bounds (-(1/32:ℝ)) (1/32) (δ.dy i k) (δ.dy i (SlideBasis.next k)) t
    (abs_le.mp (δ.dy_bound i k)) (abs_le.mp (δ.dy_bound i (SlideBasis.next k))) ⟨h0,h1⟩
  have hf := perturbed_point_fixed i k t
    ((1-t)*δ.dx i k+t*δ.dx i (SlideBasis.next k))
    ((1-t)*δ.dy i k+t*δ.dy i (SlideBasis.next k)) ⟨h0,h1⟩
    (abs_le.mpr hx) (abs_le.mpr hy)
  have he : blend (δ.vertex i k) (δ.vertex i (SlideBasis.next k)) t =
      ((point i k t).1+((1-t)*δ.dx i k+t*δ.dx i (SlideBasis.next k)),
       (point i k t).2.1+((1-t)*δ.dy i k+t*δ.dy i (SlideBasis.next k)),
       (point i k t).2.2) := by
    apply Prod.ext
    · dsimp [blend,BasisPerturbation.vertex,point]
      ring
    · apply Prod.ext
      · dsimp [blend,BasisPerturbation.vertex,point]
        ring
      · rfl
  change blend (δ.vertex i k) (δ.vertex i (SlideBasis.next k)) t ∈ fixed
  rw [he]
  exact hf

theorem BasisPerturbation.family_fixed (δ : BasisPerturbation) (j : ℕ) :
    linkTrace (δ.family j)⊆fixed := by
  rintro p ⟨c,hc,hp⟩
  obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hc
  exact δ.loop_fixed i.val hp

theorem BasisPerturbation.family_disjoint_support (δ : BasisPerturbation) (j : ℕ) :
    Disjoint SlideClearance.support (linkTrace (δ.family j)) :=
  SlideClearance.support_disjoint_fixed.mono_right (δ.family_fixed j)

/-- The actual runtime perturbation sizes, uniformly for all indices. The
integer/hash output is represented only by its already-required bound. -/
def basisEpsilon (i : ℕ) : ℝ := 1/(10^11*((i:ℝ)+1)*((i:ℝ)+2))

theorem basisEpsilon_bound (i : ℕ) : 0≤basisEpsilon i ∧ basisEpsilon i≤1/(10^11:ℝ) := by
  have hi : 0≤(i:ℝ) := Nat.cast_nonneg i
  unfold basisEpsilon
  constructor
  · positivity
  · apply (div_le_div_iff₀ (by positivity) (by norm_num)).mpr
    nlinarith

def BasisPerturbation.ofBoundedCoefficients (x y : ℕ → Fin 4 → ℝ)
    (hx : ∀ i k, |x i k|≤102) (hy : ∀ i k, |y i k|≤102) : BasisPerturbation where
  dx i k := basisEpsilon i*x i k
  dy i k := basisEpsilon i*y i k
  dx_bound i k := by
    have he := basisEpsilon_bound i
    rw [abs_mul,abs_of_nonneg he.1]
    calc
      _ ≤ basisEpsilon i*102 := mul_le_mul_of_nonneg_left (hx i k) he.1
      _ ≤ (1/(10^11:ℝ))*102 := mul_le_mul_of_nonneg_right he.2 (by norm_num)
      _ ≤ 1/32 := by norm_num
  dy_bound i k := by
    have he := basisEpsilon_bound i
    rw [abs_mul,abs_of_nonneg he.1]
    calc
      _ ≤ basisEpsilon i*102 := mul_le_mul_of_nonneg_left (hy i k) he.1
      _ ≤ (1/(10^11:ℝ))*102 := mul_le_mul_of_nonneg_right he.2 (by norm_num)
      _ ≤ 1/32 := by norm_num

/-- A relative arc can be listed in either direction. This is why the right
closure uses the same connector vertices in reverse order. -/
structure Arc (p q : Point) where
  vertices : List Point
  backward : Bool
  framing : ℤ := 0
  starts : vertices.head?=some (if backward then q else p)
  ends : vertices.getLast?=some (if backward then p else q)

def leftArc (c : Cut Point) : Arc c.p c.q where
  vertices := c.a
  backward := false
  starts := rfl
  ends := by
    change ((c.p::c.between)++[c.q]).getLast?=some c.q
    exact List.getLast?_concat

def rightArc (c : Cut Point) : Arc c.p c.q where
  vertices := c.b
  backward := true
  starts := rfl
  ends := by
    change ((c.q::c.outside)++[c.p]).getLast?=some c.p
    exact List.getLast?_concat

/-- Scalar extension of the runtime's rational connector coordinates. -/
def realPoint (p : SlideClosure.Runtime.Point) : Point := (p.1,p.2.1,p.2.2)

/-- An exterior consists of one shared connector and an independently placed
finite link outside the slide support. No skein-valued map is stored here. -/
structure Exterior (p q : Point) where
  connector : List Point
  basis : Link
  basis_outside : Disjoint SlideClearance.support (linkTrace basis)

/-- Literal connector formula from `close_pair`, now in real coordinates. -/
def connector (p q : Point) : List Point :=
  [(q.1+1/1000000,q.2.1,3/4),(p.1+2/1000000,p.2.1,3/4)]

theorem connector_cast (p q : SlideClosure.Runtime.Point) :
    (SlideClosure.Runtime.connector p q).map realPoint=connector (realPoint p) (realPoint q) := by
  norm_num [SlideClosure.Runtime.connector,connector,realPoint]

def productionExterior (δ : BasisPerturbation) (p q : Point) (j : ℕ) : Exterior p q :=
  ⟨connector p q,δ.family j,δ.family_disjoint_support j⟩

/-- Trace of an open polygonal path, with all of its endpoint edges. -/
def pathTrace (start : Point) (tail : List Point) : Set Point :=
  {x | ∃ a b, (a,b)∈SlideClosure.walk start tail ∧
    ∃ t : ℝ, 0≤t ∧ t≤1 ∧ blend a b t=x}

private theorem walk_vertices {α : Type*} (start : α) (tail : List α) (a b : α)
    (h : (a,b)∈SlideClosure.walk start tail) : a∈start::tail ∧ b∈start::tail := by
  induction tail generalizing start with
  | nil => simp [SlideClosure.walk] at h
  | cons q qs ih =>
    simp only [SlideClosure.walk,List.mem_cons] at h
    rcases h with he|ht
    · cases he
      simp
    · obtain ⟨ha,hb⟩ := ih q ht
      exact ⟨List.mem_cons_of_mem _ ha,List.mem_cons_of_mem _ hb⟩

theorem pathTrace_height (start : Point) (tail : List Point) (lower : ℝ)
    (h : ∀ v∈start::tail, lower≤v.2.2) :
    ∀ x∈pathTrace start tail, lower≤x.2.2 := by
  rintro x ⟨a,b,hab,t,h0,h1,rfl⟩
  obtain ⟨ha,hb⟩ := walk_vertices start tail a b hab
  have ha' := h a ha
  have hb' := h b hb
  have hmul0 := mul_nonneg (show 0≤1-t by linarith) (sub_nonneg.mpr ha')
  have hmul1 := mul_nonneg h0 (sub_nonneg.mpr hb')
  dsimp [blend]
  nlinarith

/-- The complete shared connector, including its two joining edges, is in
one upper region. This is independent of the number of basis copies. -/
theorem production_connector_support (δ : BasisPerturbation) (p q : Point)
    (hp : 3/4≤p.2.2) (hq : 3/4≤q.2.2) (j : ℕ) :
    pathTrace q ((productionExterior δ p q j).connector++[p])⊆SlideClearance.support := by
  have hall : ∀ v∈q::(connector p q++[p]), (3/4:ℝ)≤v.2.2 := by
    intro v hv
    simp [connector] at hv
    rcases hv with rfl|rfl|rfl|rfl
    · exact hq
    · norm_num
    · norm_num
    · exact hp
  intro x hx
  have hz := pathTrace_height q (connector p q++[p]) (3/4) hall x hx
  exact Or.inr (by linarith)

theorem production_connector_disjoint_basis (δ : BasisPerturbation) (p q : Point)
    (hp : 3/4≤p.2.2) (hq : 3/4≤q.2.2) (j : ℕ) :
    Disjoint (pathTrace q (connector p q++[p])) (linkTrace (δ.family j)) :=
  (δ.family_disjoint_support j).mono_left
    (production_connector_support δ p q hp hq j)

/-- Close the arc and adjoin each independently placed component. -/
def Exterior.glue {p q : Point} (e : Exterior p q) (a : Arc p q) : Link :=
  Loop.ofList (a.vertices++if a.backward then e.connector.reverse else e.connector) a.framing
    :: e.basis

@[simp] theorem production_glue_left (δ : BasisPerturbation) (c : Cut Point) (j : ℕ) :
    (productionExterior δ c.p c.q j).glue (leftArc c)=
      Loop.ofList (c.left (connector c.p c.q)) 0 :: δ.family j := rfl

@[simp] theorem production_glue_right (δ : BasisPerturbation) (c : Cut Point) (j : ℕ) :
    (productionExterior δ c.p c.q j).glue (rightArc c)=
      Loop.ofList (c.right (connector c.p c.q)) 0 :: δ.family j := rfl

end
end JonesRec.SkeinUV.SlideExterior
#print axioms JonesRec.SkeinUV.SlideExterior.BasisPerturbation.family_disjoint_support
#print axioms JonesRec.SkeinUV.SlideExterior.production_glue_right

#print axioms JonesRec.SkeinUV.SlideExterior.production_connector_disjoint_basis
#print axioms JonesRec.SkeinUV.SlideExterior.BasisPerturbation.ofBoundedCoefficients
