import JonesRec.SkeinUV.AffineNorm

/-! Complete finite affine Racah sums. Bounds are selected from the actual
face lists; their comparison certificate must hold in the specialization
chamber. Both the theorem and runtime allow every finite constant span.
Each summand is one Counter, including the prefactor and normalization. -/
namespace JonesRec.SkeinUV.AffineRacah
open AffineNorm AffineNorm.Program
noncomputable section

structure Input where
  a : Label
  b : Label
  i : Label
  c : Label
  d : Label
  j : Label

def Input.low (s : Input) : List Label :=
  [((s.a.add s.b).add s.i).half, ((s.d.add s.c).add s.i).half,
   ((s.a.add s.d).add s.j).half, ((s.c.add s.b).add s.j).half]
def Input.high (s : Input) : List Label :=
  [(((s.d.add s.b).add s.i).add s.j).half,
   (((s.a.add s.c).add s.i).add s.j).half,
   (((s.a.add s.d).add s.c).add s.b).half]
def Input.colors (s : Input) : List Label := [s.a,s.d,s.i,s.c,s.b,s.j]

def sub (x y : Label) : Label := x.add y.neg
@[simp] theorem eval_sub (x y : Label) (a b : ℤ) :
    (sub x y).evaluate a b = x.evaluate a b - y.evaluate a b := by
  simp [sub, sub_eq_add_neg]

/-- Certificate for Python's max(low), min(high). Ties do not affect the sum.
The nonconstant coefficients of hi-lo must vanish before taking its constant. -/
structure Bounds (s : Input) where
  lo : Label
  hi : Label
  lo_mem : lo ∈ s.low
  hi_mem : hi ∈ s.high
  lower : ∀ l ∈ s.low, (sub lo l).LexNonnegative
  upper : ∀ h ∈ s.high, (sub h hi).LexNonnegative
  count : ℕ
  span : hi = lo.add (Label.constant count)

/-- Comparisons are checked at the chosen integer colors, rather than assumed
valid at every small integer specialization. -/
def Bounds.Chamber {s : Input} (r : Bounds s) (a b : ℤ) : Prop :=
  (∀ l ∈ s.low, l.evaluate a b ≤ r.lo.evaluate a b) ∧
  (∀ h ∈ s.high, r.hi.evaluate a b ≤ h.evaluate a b)

theorem Bounds.eventually_chamber {s : Input} (r : Bounds s) :
    ∃ B : ℤ, ∀ b ≥ B, ∃ A : ℤ, ∀ a ≥ A, r.Chamber a b := by
  classical
  let labels := (s.low.map (sub r.lo)) ++ (s.high.map (fun h => sub h r.hi))
  have hp : ∀ l ∈ labels.toFinset, l.LexNonnegative := by
    intro l hl
    simp only [List.mem_toFinset, labels, List.mem_append, List.mem_map] at hl
    rcases hl with ⟨x,hx,rfl⟩ | ⟨x,hx,rfl⟩
    · exact r.lower x hx
    · exact r.upper x hx
  obtain ⟨B,hB⟩ := Label.finite_nonnegative_in_chamber labels.toFinset id hp
  refine ⟨B, fun b hb => ?_⟩
  obtain ⟨A,hA⟩ := hB b hb
  refine ⟨A, fun a ha => ⟨?_,?_⟩⟩
  · intro l hl
    have := hA a ha (sub r.lo l) (by simp only [List.mem_toFinset, labels, List.mem_append, List.mem_map]; exact Or.inl ⟨l,hl,rfl⟩)
    simpa using this
  · intro h hh
    have := hA a ha (sub h r.hi) (by simp only [List.mem_toFinset, labels, List.mem_append, List.mem_map]; exact Or.inr ⟨h,hh,rfl⟩)
    simpa using this

def product (xs : List Program) : Program := xs.foldr Program.mul Program.one

theorem eval_product {K : Type*} [Field K] (xs : List Program) (A : Kˣ) (a b : ℤ)
    (hq : ∀ n, quantumFactorial A n ≠ 0) :
    (product xs).eval A a b = (xs.map (fun p => p.eval A a b)).prod := by
  induction xs with
  | nil => simp [product]
  | cons x xs ih =>
    simp only [product, List.foldr_cons, Program.eval_mul _ _ A a b hq,
      List.map_cons, List.prod_cons]
    exact congrArg (fun v => x.eval A a b * v) ih

/-- Exactly one execution of the body of generic.recouple's offset loop. -/
def summand (s : Input) (k : Label) : Program := product
  ([Program.sign k] ++
   (s.high.flatMap fun h => s.low.map fun l => Program.fact (sub h l)) ++
   (s.colors.map fun v => (Program.fact v).inv) ++
   [Program.fact (k.add (Label.constant 1))] ++
   (s.low.map fun l => (Program.fact (sub k l)).inv) ++
   (s.high.map fun h => (Program.fact (sub h k)).inv) ++
   [Program.delta s.j, (Program.theta s.a s.d s.j).inv,
    (Program.theta s.b s.c s.j).inv])

def programs (s : Input) (r : Bounds s) : List Program :=
  (List.range (r.count+1)).map fun (o : ℕ) => summand s (r.lo.add (Label.constant (o : ℤ)))

def value {K : Type*} [Field K] (s : Input) (r : Bounds s) (A u v : Kˣ) : K :=
  ((programs s r).map fun p => p.generic A u v).sum

/-- All parity/divisibility checks performed when building the face lists. -/
def Input.EvenFaces (s : Input) : Prop :=
  ((s.a.add s.b).add s.i).AllEven ∧ ((s.d.add s.c).add s.i).AllEven ∧
  ((s.a.add s.d).add s.j).AllEven ∧ ((s.c.add s.b).add s.j).AllEven ∧
  (((s.d.add s.b).add s.i).add s.j).AllEven ∧
  (((s.a.add s.c).add s.i).add s.j).AllEven ∧
  (((s.a.add s.d).add s.c).add s.b).AllEven

abbrev natAt (l : Label) (a b : ℤ) := (l.evaluate a b).toNat

theorem half_nat (l : Label) (a b : ℤ) (h : l.AllEven) :
    natAt l.half a b = natAt l a b / 2 := by
  simp only [natAt, Label.half_evaluate l h]
  omega

theorem Input.faces_at (s : Input) (a b : ℤ) (he : s.EvenFaces)
    (hn : ∀ l ∈ s.colors, 0 ≤ l.evaluate a b) :
    s.low.map (fun l => natAt l a b) = IntegerRecoupling.lowerFaces
      (natAt s.a a b) (natAt s.b a b) (natAt s.i a b)
      (natAt s.c a b) (natAt s.d a b) (natAt s.j a b) ∧
    s.high.map (fun l => natAt l a b) = IntegerRecoupling.upperFaces
      (natAt s.a a b) (natAt s.b a b) (natAt s.i a b)
      (natAt s.c a b) (natAt s.d a b) (natAt s.j a b) := by
  rcases he with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  have ha := hn s.a (by simp [Input.colors])
  have hb := hn s.b (by simp [Input.colors])
  have hi := hn s.i (by simp [Input.colors])
  have hc := hn s.c (by simp [Input.colors])
  have hd := hn s.d (by simp [Input.colors])
  have hj := hn s.j (by simp [Input.colors])
  simp only [Input.low, Input.high, List.map_cons, List.map_nil,
    half_nat _ _ _ h1, half_nat _ _ _ h2, half_nat _ _ _ h3,
    half_nat _ _ _ h4, half_nat _ _ _ h5, half_nat _ _ _ h6, half_nat _ _ _ h7,
    IntegerRecoupling.lowerFaces, IntegerRecoupling.upperFaces,
    natAt, Label.evaluate_add]
  simp (disch := omega) only [Int.toNat_add]
  trivial


variable {K : Type*} [Field K]

theorem theta_eval (x y z : Label) (a b : ℤ) (A : Kˣ)
    (he : ((x.add y).add z).AllEven)
    (hm : 0 ≤ (((x.add y).add z.neg).half).evaluate a b)
    (hn : 0 ≤ (((y.add z).add x.neg).half).evaluate a b)
    (hp : 0 ≤ (((x.add z).add y.neg).half).evaluate a b)
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0) :
    (Program.theta x y z).eval A a b =
      Engine.theta (A:K) (natAt x a b) (natAt y a b) (natAt z a b) := by
  classical
  let m := ((x.add y).add z.neg).half
  let n := ((y.add z).add x.neg).half
  let p := ((x.add z).add y.neg).half
  obtain ⟨hx,hy,hz⟩ := Program.half_arm_decomposition x y z he
  have hx' : natAt x a b = natAt m a b + natAt p a b := by
    conv_lhs => rw [hx]
    simpa only [natAt, Label.evaluate_add] using Int.toNat_add hm hp
  have hy' : natAt y a b = natAt m a b + natAt n a b := by
    conv_lhs => rw [hy]
    simpa only [natAt, Label.evaluate_add] using Int.toNat_add hm hn
  have hz' : natAt z a b = natAt n a b + natAt p a b := by
    conv_lhs => rw [hz]
    simpa only [natAt, Label.evaluate_add] using Int.toNat_add hn hp
  rw [Program.theta, Program.thetaArms_eval _ _ _ A a b
    (natAt m a b) (natAt n a b) (natAt p a b)
    (Int.toNat_of_nonneg hm).symm (Int.toNat_of_nonneg hn).symm
    (Int.toNat_of_nonneg hp).symm hq,
    IntegerRecoupling.thetaArms_eq A _ _ _ hden, hx',hy',hz']

/-- A specialization of a coefficientwise-even admissible triangle, stated
in the same half-arms that occur in the factorial program. -/
def TriangleAt (x y z : Label) (a b : ℤ) : Prop :=
  ((x.add y).add z).AllEven ∧
  0 ≤ (((x.add y).add z.neg).half).evaluate a b ∧
  0 ≤ (((y.add z).add x.neg).half).evaluate a b ∧
  0 ≤ (((x.add z).add y.neg).half).evaluate a b

theorem triangle_adm (x y z : Label) (a b : ℤ) (h : TriangleAt x y z a b) :
    Engine.adm (natAt x a b) (natAt y a b) (natAt z a b) = true := by
  rcases h with ⟨he,hm,hn,hp⟩
  obtain ⟨hx,hy,hz⟩ := Program.half_arm_decomposition x y z he
  have hx' : natAt x a b =
      natAt ((x.add y).add z.neg).half a b + natAt ((x.add z).add y.neg).half a b := by
    conv_lhs => rw [hx]
    simpa only [natAt, Label.evaluate_add] using Int.toNat_add hm hp
  have hy' : natAt y a b =
      natAt ((x.add y).add z.neg).half a b + natAt ((y.add z).add x.neg).half a b := by
    conv_lhs => rw [hy]
    simpa only [natAt, Label.evaluate_add] using Int.toNat_add hm hn
  have hz' : natAt z a b =
      natAt ((y.add z).add x.neg).half a b + natAt ((x.add z).add y.neg).half a b := by
    conv_lhs => rw [hz]
    simpa only [natAt, Label.evaluate_add] using Int.toNat_add hn hp
  simp only [Engine.adm, hx',hy',hz', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq]
  omega

theorem Input.faces_nonnegative (s : Input) (a b : ℤ) (he : s.EvenFaces)
    (hn : ∀ l ∈ s.colors, 0 ≤ l.evaluate a b) :
    (∀ l ∈ s.low, 0 ≤ l.evaluate a b) ∧ (∀ h ∈ s.high, 0 ≤ h.evaluate a b) := by
  rcases he with ⟨h1,h2,h3,h4,h5,h6,h7⟩
  have ha := hn s.a (by simp [Input.colors])
  have hb := hn s.b (by simp [Input.colors])
  have hi := hn s.i (by simp [Input.colors])
  have hc := hn s.c (by simp [Input.colors])
  have hd := hn s.d (by simp [Input.colors])
  have hj := hn s.j (by simp [Input.colors])
  constructor
  · intro l hl
    simp only [Input.low, List.mem_cons, List.not_mem_nil, or_false] at hl
    rcases hl with rfl | rfl | rfl | rfl <;>
      simp only [Label.half_evaluate _ h1, Label.half_evaluate _ h2,
        Label.half_evaluate _ h3, Label.half_evaluate _ h4, Label.evaluate_add] <;> omega
  · intro h hh
    simp only [Input.high, List.mem_cons, List.not_mem_nil, or_false] at hh
    rcases hh with rfl | rfl | rfl <;>
      simp only [Label.half_evaluate _ h5, Label.half_evaluate _ h6,
        Label.half_evaluate _ h7, Label.evaluate_add] <;> omega

theorem nat_sub (x y : Label) (a b : ℤ) (hy : 0 ≤ y.evaluate a b) :
    natAt (sub x y) a b = natAt x a b - natAt y a b := by
  simp only [natAt, eval_sub]
  omega

/-- Evaluating the complete Counter gives the complete integer summand,
including all twelve prefactor factorials and both theta denominators. -/
theorem summand_eval (s : Input) (k : Label) (a b : ℤ) (A : Kˣ)
    (he : s.EvenFaces) (hn : ∀ l ∈ s.colors, 0 ≤ l.evaluate a b)
    (hk : 0 ≤ k.evaluate a b)
    (ht1 : TriangleAt s.a s.d s.j a b) (ht2 : TriangleAt s.b s.c s.j a b)
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0) :
    (summand s k).eval A a b =
      (s.high.map fun h => (s.low.map fun l =>
        Engine.qfact (A:K) (natAt h a b - natAt l a b)).prod).prod *
      (s.colors.map fun v => (Engine.qfact (A:K) (natAt v a b))⁻¹).prod *
      ((-1:K)^(natAt k a b) * Engine.qfact (A:K) (natAt k a b+1) *
       (s.low.map fun l => (Engine.qfact (A:K) (natAt k a b - natAt l a b))⁻¹).prod *
       (s.high.map fun h => (Engine.qfact (A:K) (natAt h a b - natAt k a b))⁻¹).prod) *
      Engine.loop (A:K) (natAt s.j a b) *
      (Engine.theta (A:K) (natAt s.a a b) (natAt s.d a b) (natAt s.j a b))⁻¹ *
      (Engine.theta (A:K) (natAt s.b a b) (natAt s.c a b) (natAt s.j a b))⁻¹ := by
  classical
  have hf := s.faces_nonnegative a b he hn
  have hj := hn s.j (by simp [Input.colors])
  have hsign : (-1:K)^k.evaluate a b = (-1:K)^natAt k a b := by
    rw [← Int.toNat_of_nonneg hk, zpow_natCast]
  have hsucc : natAt (k.add (Label.constant 1)) a b = natAt k a b+1 := by
    simp only [natAt, Label.evaluate_add, Label.evaluate_constant]; omega
  have htheta1 := theta_eval s.a s.d s.j a b A ht1.1 ht1.2.1 ht1.2.2.1 ht1.2.2.2 hq hden
  have htheta2 := theta_eval s.b s.c s.j a b A ht2.1 ht2.2.1 ht2.2.2.1 ht2.2.2.2 hq hden
  have hd := Program.delta_eval s.j A a b (natAt s.j a b)
    (Int.toNat_of_nonneg hj).symm hq hden
  simp only [summand, eval_product _ A a b hq, List.map_append, List.prod_append,
    List.map_cons, List.map_nil, List.prod_cons, List.prod_nil,
    List.flatMap_def, List.map_flatten, List.prod_flatten, List.map_map,
    Function.comp_def, Program.eval_fact, Program.eval_inv, Program.eval_sign,
    hd, htheta1, htheta2, hsign, hsucc, quantumFactorial_eq_engine A _ hden]
  have hlower : ∀ l ∈ s.low,
      natAt (sub k l) a b = natAt k a b - natAt l a b :=
    fun l hl => nat_sub k l a b (hf.1 l hl)
  have hupper : ∀ h ∈ s.high,
      natAt (sub h k) a b = natAt h a b - natAt k a b :=
    fun h _ => nat_sub h k a b hk
  have hpref : ∀ h ∈ s.high, ∀ l ∈ s.low,
      natAt (sub h l) a b = natAt h a b - natAt l a b :=
    fun h _ l hl => nat_sub h l a b (hf.1 l hl)
  have hlower' : (s.low.map fun l => (Engine.qfact (A:K) (natAt (sub k l) a b))⁻¹) =
      (s.low.map fun l => (Engine.qfact (A:K) (natAt k a b - natAt l a b))⁻¹) := by
    apply List.map_congr_left
    intro l hl
    rw [hlower l hl]
  have hupper' : (s.high.map fun h => (Engine.qfact (A:K) (natAt (sub h k) a b))⁻¹) =
      (s.high.map fun h => (Engine.qfact (A:K) (natAt h a b - natAt k a b))⁻¹) := by
    apply List.map_congr_left
    intro h hh
    rw [hupper h hh]
  rw [hlower', hupper']
  have hpref' : (s.high.map fun h => (s.low.map fun l =>
        Engine.qfact (A:K) (natAt (sub h l) a b)).prod).prod =
      (s.high.map fun h => (s.low.map fun l =>
        Engine.qfact (A:K) (natAt h a b - natAt l a b)).prod).prod := by
    congr 1
    apply List.map_congr_left
    intro h hh
    congr 1
    apply List.map_congr_left
    intro l hl
    rw [hpref h hh l hl]
  rw [hpref']
  ring

private theorem fold_max_bounds (xs : List ℕ) (seed : ℕ) :
    seed ≤ xs.foldl max seed ∧ (∀ x ∈ xs, x ≤ xs.foldl max seed) ∧
    (∀ m, seed ≤ m → (∀ x ∈ xs, x ≤ m) → xs.foldl max seed ≤ m) := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hseed,hmem,hbound⟩ := ih (max seed x)
    simp only [List.foldl_cons]
    refine ⟨(le_max_left _ _).trans hseed, ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact (le_max_right _ _).trans hseed
      · exact hmem y hy
    · intro m hm hxs
      exact hbound m (max_le hm (hxs x (by simp)))
        (fun y hy => hxs y (by simp [hy]))

private theorem fold_min_bounds (xs : List ℕ) (seed : ℕ) :
    xs.foldl min seed ≤ seed ∧ (∀ x ∈ xs, xs.foldl min seed ≤ x) ∧
    (∀ m, m ≤ seed → (∀ x ∈ xs, m ≤ x) → m ≤ xs.foldl min seed) := by
  induction xs generalizing seed with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hseed,hmem,hbound⟩ := ih (min seed x)
    simp only [List.foldl_cons]
    refine ⟨hseed.trans (min_le_left _ _), ?_, ?_⟩
    · intro y hy
      rcases List.mem_cons.mp hy with rfl | hy
      · exact hseed.trans (min_le_right _ _)
      · exact hmem y hy
    · intro m hm hxs
      exact hbound m (le_min hm (hxs x (by simp)))
        (fun y hy => hxs y (by simp [hy]))

theorem Bounds.interval_at {s : Input} (r : Bounds s) (a b : ℤ)
    (hch : r.Chamber a b) (he : s.EvenFaces)
    (hn : ∀ l ∈ s.colors, 0 ≤ l.evaluate a b) :
    (s.low.map (fun l => natAt l a b)).foldl max 0 = natAt r.lo a b ∧
    (s.high.map (fun l => natAt l a b)).foldl min
      (natAt ((((s.a.add s.d).add s.c).add s.b).half) a b) = natAt r.hi a b ∧
    natAt r.hi a b + 1 - natAt r.lo a b = r.count+1 := by
  have hf := s.faces_nonnegative a b he hn
  have hlo := hf.1 r.lo r.lo_mem
  have hhi : natAt r.hi a b = natAt r.lo a b + r.count := by
    rw [r.span]
    simp only [natAt, Label.evaluate_add, Label.evaluate_constant]
    omega
  refine ⟨?_,?_,by omega⟩
  · apply Nat.le_antisymm
    · apply (fold_max_bounds _ _).2.2 _ (Nat.zero_le _)
      intro n hn'
      obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hn'
      exact Int.toNat_le_toNat (hch.1 l hl)
    · exact (fold_max_bounds _ _).2.1 _ (List.mem_map.mpr ⟨r.lo,r.lo_mem,rfl⟩)
  · apply Nat.le_antisymm
    · exact (fold_min_bounds _ _).2.1 _ (List.mem_map.mpr ⟨r.hi,r.hi_mem,rfl⟩)
    · apply (fold_min_bounds _ _).2.2
      · exact Int.toNat_le_toNat (hch.2 _ (by simp [Input.high]))
      · intro n hn'
        obtain ⟨l,hl,rfl⟩ := List.mem_map.mp hn'
        exact Int.toNat_le_toNat (hch.2 l hl)

/-- Regular specialization of the entire finite sum to the Engine recoupling
coefficient. Counter acceptance is required for each completed summand, after
all prefactor and theta cancellations have been accumulated. -/
theorem value_specialize (s : Input) (r : Bounds s) (a b : ℤ) (A : Kˣ)
    (he : s.EvenFaces) (hn : ∀ l ∈ s.colors, 0 ≤ l.evaluate a b)
    (hch : r.Chamber a b)
    (ht1 : TriangleAt s.a s.b s.i a b) (ht2 : TriangleAt s.c s.d s.i a b)
    (ht3 : TriangleAt s.a s.d s.j a b) (ht4 : TriangleAt s.b s.c s.j a b)
    (hq : ∀ n, quantumFactorial A n ≠ 0)
    (hden : (A:K)^2-(A:K)^(-2:ℤ) ≠ 0)
    (hpar : ∀ p ∈ programs s r, p.parity.SignAccepted)
    (hbal : ∀ p ∈ programs s r, AffineRat.Balanced p.facts)
    (horders : ∀ p ∈ programs s r, ∀ l ∈ p.facts.support, 0 ≤ l.evaluate a b)
    (hf : ∀ n : ℕ, 1 ≤ n → balanced A n ≠ 0) :
    value s r A (A^a) (A^b) = Engine.recouple (A:K)
      (natAt s.a a b) (natAt s.b a b) (natAt s.i a b)
      (natAt s.c a b) (natAt s.d a b) (natAt s.j a b) := by
  classical
  have hvalues : ∀ p ∈ programs s r, p.generic A (A^a) (A^b) = p.eval A a b := by
    intro p hp
    exact AffineRat.value_specialize p.facts p.parity A a b
      (AffineRat.orderBound p.facts a b) (hpar p hp) (hbal p hp)
      (AffineRat.orders_bounded p.facts a b (horders p hp))
      (fun n hn _ => hf n hn) hden
  have heval : value s r A (A^a) (A^b) =
      ((programs s r).map fun p => p.eval A a b).sum := by
    unfold value
    congr 1
    exact List.map_congr_left hvalues
  rw [heval, ← IntegerRecoupling.runtimeRecouple_eq]
  have hguard : (Engine.adm (natAt s.a a b) (natAt s.b a b) (natAt s.i a b) &&
      Engine.adm (natAt s.c a b) (natAt s.d a b) (natAt s.i a b) &&
      Engine.adm (natAt s.a a b) (natAt s.d a b) (natAt s.j a b) &&
      Engine.adm (natAt s.b a b) (natAt s.c a b) (natAt s.j a b)) = true := by
    simp only [triangle_adm _ _ _ a b ht1, triangle_adm _ _ _ a b ht2,
      triangle_adm _ _ _ a b ht3, triangle_adm _ _ _ a b ht4, Bool.true_and]
  obtain ⟨hlow,hhigh⟩ := s.faces_at a b he hn
  obtain ⟨hlo,hhi,hcount⟩ := r.interval_at a b hch he hn
  have hseed : natAt ((((s.a.add s.d).add s.c).add s.b).half) a b =
      (natAt s.a a b + natAt s.d a b + natAt s.c a b + natAt s.b a b)/2 := by
    rw [half_nat _ a b he.2.2.2.2.2.2]
    have ha := hn s.a (by simp [Input.colors])
    have hd := hn s.d (by simp [Input.colors])
    have hc := hn s.c (by simp [Input.colors])
    have hb := hn s.b (by simp [Input.colors])
    simp only [natAt, Label.evaluate_add]
    simp (disch := omega) only [Int.toNat_add]
  unfold IntegerRecoupling.runtimeRecouple
  rw [if_pos hguard, ← hlow, ← hhigh, ← hseed]
  dsimp only
  rw [hlo, hhi, hcount]
  simp only [programs, List.map_map]
  congr 1
  apply List.map_congr_left
  intro o ho
  have hfnonneg := (s.faces_nonnegative a b he hn).1 r.lo r.lo_mem
  have hk : 0 ≤ (r.lo.add (Label.constant o)).evaluate a b := by
    simp only [Label.evaluate_add, Label.evaluate_constant]; omega
  have hk' : natAt (r.lo.add (Label.constant o)) a b = natAt r.lo a b + o := by
    simp only [natAt, Label.evaluate_add, Label.evaluate_constant]; omega
  rw [Function.comp_apply, summand_eval s _ a b A he hn hk ht3 ht4 hq hden, hk']
  simp only [Function.comp_def, Input.colors, List.map_cons, List.map_nil]

end
end JonesRec.SkeinUV.AffineRacah

#print axioms JonesRec.SkeinUV.AffineRacah.Bounds.eventually_chamber
#print axioms JonesRec.SkeinUV.AffineRacah.Bounds.interval_at
#print axioms JonesRec.SkeinUV.AffineRacah.summand_eval
#print axioms JonesRec.SkeinUV.AffineRacah.value_specialize
