import JonesRec.Ore.Minimal
import JonesRec.Ore.PolyAction
import JonesRec.Ore.Adj

/-!
# Certified minimization, for arbitrary accepted production runs

The data below are proof-carrying certificates, not assertions that a Python
status flag is trustworthy. The finite order coverage check is executable.
Reduction certificates retain pointwise starting indices, so a germ equation
is never used as permission to test an arbitrary early window.

Garoufalidis--Koutschan, arXiv:1211.6020, §4, supplies the mathematical
organization. Its required factor, specialization and Casoratian theorems
already have proofs in `Ann`, `Reduce`, `Minimal`, `Casoratian`, and `ExtPow`.
No new literature axiom is needed here. Complete backend search results enter
through `FamilyCover`: finite families can have infinitely many parameters.

`run` is the certificate-consuming minimization algorithm. It terminates by
strict decrease of E-order and uses at most initial order + 1 decisions.
This does not assert termination of an external adaptive certificate search.
E is forward shift; Q multiplies by q^n; E Q = q Q E.
-/

namespace JonesRec.Ore.Minimization

open SkewPolynomial

variable {K : Type*} [Field K] {q : K} [QGeneric q]

/-- Monic normalization cannot change the annihilated germ. -/
theorem normalize_iff (P : QWeyl K q) (c : QRat K q) (hc : c ≠ 0) (u : Gm K) :
    (C c * P) • u = 0 ↔ P • u = 0 := by
  rw [mul_smul, C_smul_eq_zero_iff]
  simp [hc]

/-- Removing an initial E-power is legitimate for germs at infinity. -/
theorem remove_shift_iff (P : QWeyl K q) (v : ℕ) (u : Gm K) :
    ((monomial 1 1 : QWeyl K q)^v * P) • u = 0 ↔ P • u = 0 := by
  induction v with
  | zero => simp
  | succ v ih =>
    rw [pow_succ', mul_assoc, mul_smul]
    have hinj := E_smul_injective q
    constructor
    · intro h
      apply ih.mp
      exact hinj (by simpa using h)
    · intro h
      rw [ih.mpr h, smul_zero]

/-- The finite Boolean test used for a residual of recurrence order d. -/
def zeroWindow [DecidableEq K] (u : ℕ → K) (d start : ℕ) : Bool :=
  (List.range d).all fun j => u (start+j) == 0

/-- Both answers of the finite test are exact once the residual recurrence
and its endpoint regularity have been proved. -/
theorem zeroWindow_correct [DecidableEq K] (u : ℕ → K) (d start : ℕ)
    (a : ℕ → ℕ → K)
    (hrec : ∀ N, start ≤ N → ∑ i ∈ Finset.range (d+1), a i N * u (N+i) = 0)
    (hlc : ∀ N, start ≤ N → a d N ≠ 0)
    (htc : ∀ N, start ≤ N → a 0 N ≠ 0) :
    zeroWindow u d start = true ↔ (u : Gm K) = 0 := by
  constructor
  · intro h
    apply germ_eq_zero_of_window u d start a hrec hlc
    intro j hj
    have he := List.all_eq_true.mp h j (List.mem_range.mpr hj)
    simpa using he
  · intro h
    apply List.all_eq_true.mpr
    intro j hj
    have hz : u (start+j) = 0 := by
      by_contra hn
      exact (germ_ne_zero_of_window u d start a hrec htc (start+j) (by omega) hn) h
    simp [hz]

/-- The exact proposition discharged for one possible right-factor order. -/
def Excludes (P : QWeyl K q) (u : Gm K) (s : ℕ) : Prop :=
  ∀ T B : QWeyl K q, ExactOrd B s → P = T * B → B • u ≠ 0

/-- One backend family, possibly with a projective space of parameters. -/
structure Family (q : K) where
  Param : Type
  factor : Param → QWeyl K q

/-- Completeness of the full search, not of its early-positive mode.
This is the precise algorithmic theorem expected from a complete backend. -/
def FamilyCover (P : QWeyl K q) (s : ℕ) (families : List (Family q)) : Prop :=
  ∀ T B : QWeyl K q, ExactOrd B s → P = T * B →
    ∃ F ∈ families, ∃ a : F.Param, ∃ c : QRat K q, c ≠ 0 ∧ B = C c * F.factor a

/-- Testing every family is sufficient, including all parameters within it. -/
theorem excludes_of_families (P : QWeyl K q) (u : Gm K) (s : ℕ)
    (families : List (Family q)) (hcover : FamilyCover P s families)
    (hreject : ∀ F ∈ families, ∀ a, F.factor a • u ≠ 0) : Excludes P u s := by
  intro T B hB hP hBu
  obtain ⟨F, hF, a, c, hc, h⟩ := hcover T B hB hP
  rw [h, mul_smul] at hBu
  exact ((C_smul_eq_zero_iff q c _).1 hBu).elim hc (hreject F hF a)

/-- Direct qHyper class test: a nonzero common-multiple residual excludes
every member of a class, without choosing a single representative. -/
theorem family_reject_of_common_multiple (F : Family q) (u : Gm K)
    (L : QWeyl K q) (hL : L • u ≠ 0)
    (hdiv : ∀ a, ∃ T : QWeyl K q, L = T * F.factor a) :
    ∀ a, F.factor a • u ≠ 0 := by
  intro a h
  obtain ⟨T, rfl⟩ := hdiv a
  exact hL (by rw [mul_smul, h, smul_zero])

/-- A checked exclusion carries its order and its derived mathematical proof.
The constructors below bind existing backend theorems to this common type. -/
structure OrderCheck (P : QWeyl K q) (u : Gm K) where
  order : ℕ
  excluded : Excludes P u order

def OrderCheck.zero (P : QWeyl K q) (u : Gm K) (hu : u ≠ 0) : OrderCheck P u :=
  ⟨0, fun _ _ hB _ h => hB.ne_zero (eq_zero_of_ordLT_one q hB.1 hu h)⟩

def OrderCheck.families (P : QWeyl K q) (u : Gm K) (s : ℕ)
    (families : List (Family q)) (hcover : FamilyCover P s families)
    (hreject : ∀ F ∈ families, ∀ a, F.factor a • u ≠ 0) : OrderCheck P u :=
  ⟨s, excludes_of_families P u s families hcover hreject⟩

/-- Complete adjoint search is a cover of the cofactors of all order-one
left factors. Order arithmetic then supplies the order-(r-1) exclusion. -/
def OrderCheck.adjoint (P : QWeyl K q) (u : Gm K) (r : ℕ)
    (hr : 1 ≤ r) (hP : ExactOrd P r) (families : List (Family q))
    (hcover : ∀ X B : QWeyl K q, ExactOrd X 1 → P = X * B →
      ∃ F ∈ families, ∃ a : F.Param, ∃ c : QRat K q,
        c ≠ 0 ∧ B = C c * F.factor a)
    (hreject : ∀ F ∈ families, ∀ a, F.factor a • u ≠ 0) : OrderCheck P u := by
  apply OrderCheck.families P u (r-1) families _ hreject
  intro X B hB hproduct
  have hX := (ExactOrd.of_mul (hproduct ▸ hP) hB).2
  have hd : r - (r-1) = 1 := by omega
  rw [hd] at hX
  exact hcover X B hX hproduct

/-- Structural exclusions produced by classical, curvature, or system proofs. -/
def OrderCheck.structural (P : QWeyl K q) (u : Gm K) (s : ℕ)
    (h : ∀ T B : QWeyl K q, ExactOrd B s → P ≠ T * B) : OrderCheck P u :=
  ⟨s, fun T B hB hP => (h T B hB hP).elim⟩

/-- `verify_universal`: all minor coordinates, not sampled scalar solutions. -/
structure Universal (P : QWeyl K q) (s : ℕ) where
  operator : QWeyl K q
  nonzero : operator ≠ 0
  inputOrder : ℕ
  terms : ℕ
  input_exact : ExactOrd P inputOrder
  power_le : s ≤ inputOrder
  bounded : OrdLT operator terms
  coordinates : ∀ I : Incr s inputOrder,
    ∑ t ∈ Finset.range terms, operator.coeff t * casVec q P inputOrder s t I = 0

theorem Universal.sound {P : QWeyl K q} {s : ℕ} (c : Universal P s) :
    ExtPowAnn q P c.operator s :=
  extPowAnn_of_vec q P c.operator c.inputOrder s c.terms
    c.input_exact c.power_le c.bounded c.coordinates

def OrderCheck.exterior (P : QWeyl K q) (u : Gm K) (s : ℕ)
    (hs : 1 ≤ s) (htc : P.coeff 0 ≠ 0) (c : Universal P s)
    (hno : ∀ a : QRat K q, ∀ T : QWeyl K q,
      c.operator ≠ T * (monomial 1 1 - C a)) : OrderCheck P u :=
  ⟨s, not_smul_of_extPow q P c.operator s hs htc c.sound hno u⟩

def OrderCheck.cofactor (P X R : QWeyl K q) (u : Gm K) (s : ℕ)
    (hs : 2 ≤ s) (htc : P.coeff 0 ≠ 0) (hX : ExactOrd X 1)
    (hproduct : P = X * R) (hresidual : R • u ≠ 0)
    (hno : ∀ T B : QWeyl K q, ExactOrd B (s-1) → R ≠ T * B) : OrderCheck P u :=
  ⟨s, not_smul_of_leftFactor_noRightFactor q P X R s hs htc hX hproduct u hresidual hno⟩

def OrderCheck.cofactorExterior (P X R : QWeyl K q) (u : Gm K) (s : ℕ)
    (hs : 2 ≤ s) (htc : P.coeff 0 ≠ 0) (hX : ExactOrd X 1)
    (hproduct : P = X * R) (hresidual : R • u ≠ 0) (c : Universal R (s-1))
    (hno : ∀ a : QRat K q, ∀ T : QWeyl K q,
      c.operator ≠ T * (monomial 1 1 - C a)) : OrderCheck P u :=
  ⟨s, not_smul_of_leftFactor_extPow q P X R c.operator s hs htc hX hproduct
    u hresidual c.sound hno⟩

/-- A rational fiber exclusion transfers through the already proved Gauss theorem. -/
def OrderCheck.specialize (f : ℕ → LaurentPolynomial ℤ)
    (P : {P : Dq // IntCoeffs P}) (r s : ℕ) (hr : ExactOrd P.1 r)
    (g : ℚ) [QGeneric g] (hlc : (specAt g P).coeff r ≠ 0)
    (c : OrderCheck (specAt g P) (fAt g f : Gm ℚ)) (hs : c.order = s) :
    OrderCheck P.1 (germQ f) :=
  ⟨s, no_rightFactor_of_spec g f P r s hr hlc (hs ▸ c.excluded)⟩

/-- Classical filtering is derived, not assumed as an exclusion of P's factors. -/
def OrderCheck.classical (P : {P : Dq // IntCoeffs P}) (u : Gm (RatFunc ℚ))
    (r s : ℕ) (hr : ExactOrd P.1 r) (heps : (eps P).natDegree = r)
    (hdegree : ∀ d : Polynomial (RatFunc ℚ), d ∣ eps P → d.natDegree ≠ s) :
    OrderCheck P.1 u := by
  refine ⟨s, fun T B hB hP => ?_⟩
  obtain ⟨d, hd, hds⟩ := rightFactor_order_dvd_eps P r s hr heps T B hB hP
  exact (hdegree d hd hds).elim

/-- The list must cover every proper order. Duplicates cannot cover a missing one. -/
def covers {P : QWeyl K q} {u : Gm K} (r : ℕ) (checks : List (OrderCheck P u)) : Bool :=
  (List.range r).all fun s => checks.any fun c => c.order == s

theorem covers_sound {P : QWeyl K q} {u : Gm K} {r : ℕ}
    {checks : List (OrderCheck P u)} (h : covers r checks = true) :
    ∀ s < r, Excludes P u s := by
  intro s hs
  have ha := List.all_eq_true.mp h s (List.mem_range.mpr hs)
  obtain ⟨c, hc, he⟩ := List.any_eq_true.mp ha
  have heq : c.order = s := by simpa using he
  exact heq ▸ c.excluded

/-- The runtime stores only the orders surviving the classical filter.
Completing that table with the proved filtered-out orders covers all orders. -/
theorem filtered_covers_sound {P : QWeyl K q} {u : Gm K} (r : ℕ)
    (allowed : Finset ℕ) (checks : List (OrderCheck P u))
    (hfilter : ∀ s < r, s ∉ allowed → Excludes P u s)
    (hchecks : ∀ s ∈ allowed, s < r → (checks.any fun c => c.order == s) = true) :
    ∀ s < r, Excludes P u s := by
  intro s hs
  by_cases ha : s ∈ allowed
  · obtain ⟨c, _, he⟩ := List.any_eq_true.mp (hchecks s ha hs)
    have heq : c.order = s := by simpa using he
    exact heq ▸ c.excluded
  · exact hfilter s hs ha

/-- A supported polynomial presentation with its exact E-order. Rational
coefficients may be cleared before constructing this state. -/
structure State (q : K) where
  polynomial : PolyAction.Op K
  order : ℕ
  start : ℕ
  order_exact : ExactOrd (PolyAction.toOre q polynomial) order

noncomputable def State.operator (S : State q) : QWeyl K q := PolyAction.toOre q S.polynomial

def State.Holds (S : State q) (f : ℕ → K) : Prop :=
  ∀ N, S.start ≤ N → PolyAction.act q S.polynomial f N = 0

theorem State.annihilates {S : State q} {f : ℕ → K} (h : S.Holds f) :
    S.operator • (f : Gm K) = 0 := by
  rw [State.operator, PolyAction.toOre_smul, germ_eq_zero_iff, Filter.eventually_atTop]
  exact ⟨S.start, h⟩

/-- The negative branch of `Sequence.test`, including its independently
derived residual recurrence and the trailing-coefficient guard. -/
theorem residual_ne_zero (P T B U : PolyAction.Op K) (f : ℕ → K)
    (d start : ℕ) (hbound : ∀ t ∈ T, t.1 ≤ d)
    (hidentity : ∀ h : ℕ → K, ∀ N, PolyAction.act q (PolyAction.mul q T B) h N =
      PolyAction.act q (PolyAction.mul q U P) h N)
    (hP : ∀ N, start ≤ N → PolyAction.act q P f N = 0)
    (htrailing : ∀ N, start ≤ N → PolyAction.coefficient q T 0 N ≠ 0)
    (n : ℕ) (hn : start ≤ n) (hvalue : PolyAction.act q B f n ≠ 0) :
    PolyAction.toOre q B • (f : Gm K) ≠ 0 := by
  rw [PolyAction.toOre_smul]
  apply germ_ne_zero_of_window (PolyAction.act q B f) d start (PolyAction.coefficient q T)
    _ htrailing n hn hvalue
  intro N hN
  rw [← PolyAction.act_eq_sum q T d hbound, ← PolyAction.act_mul, hidentity,
    PolyAction.act_mul]
  exact PolyAction.act_zero_tail q U (PolyAction.act q P f) start hP N hN

/-- Cleared exact division (or a checked common left multiple) plus its zero
window. There is deliberately no field asserting that B annihilates f. -/
structure Reduction (f : ℕ → K) (S B : State q) where
  quotient : PolyAction.Op K
  multiplier : PolyAction.Op K
  degree : ℕ
  bounded : ∀ t ∈ quotient, t.1 ≤ degree
  identity : ∀ h : ℕ → K, ∀ N,
    PolyAction.act q (PolyAction.mul q quotient B.polynomial) h N =
      PolyAction.act q (PolyAction.mul q multiplier S.polynomial) h N
  later : S.start ≤ B.start
  leading : ∀ N, B.start ≤ N → PolyAction.coefficient q quotient degree N ≠ 0
  window : ∀ j < degree, PolyAction.act q B.polynomial f (B.start + j) = 0
  decreases : B.order < S.order

omit [QGeneric q] in
theorem Reduction.sound {f : ℕ → K} {S B : State q} (c : Reduction f S B)
    (h : S.Holds f) : B.Holds f := by
  apply PolyAction.reduction_zero_tail q c.quotient B.polynomial c.degree B.start c.bounded f
  · intro N hN
    rw [c.identity, PolyAction.act_mul]
    exact PolyAction.act_zero_tail q c.multiplier (PolyAction.act q S.polynomial f)
      S.start h N (le_trans c.later hN)
  · exact c.leading
  · exact c.window

/-- A backend may stop unresolved, provide a coverage table, or a strict reduction. -/
inductive Decision (f : ℕ → K) (S : State q) where
  | unresolved
  | finish (checks : List (OrderCheck S.operator (f : Gm K)))
  | reduce (next : State q) (certificate : Reduction f S next)

inductive Result (q : K) where
  | unresolved (state : State q)
  | minimal (state : State q)

/-- Mathematical certificate consumer. It never retries unresolved searches. -/
noncomputable def run (f : ℕ → K) (next : (S : State q) → Decision f S) (S : State q) : Result q :=
  match next S with
  | .unresolved => .unresolved S
  | .finish checks => if covers S.order checks then .minimal S else .unresolved S
  | .reduce B _ => if _h : B.order < S.order then run f next B else .unresolved S
termination_by S.order
decreasing_by omega

def Result.Sound (f : ℕ → K) : Result q → Prop
  | .unresolved _ => True
  | .minimal S => S.Holds f ∧
      (∀ B : QWeyl K q, OrdLT B S.order → B • (f : Gm K) = 0 → B = 0) ∧
      ann (f : Gm K) = Submodule.span (QWeyl K q) {S.operator}

/-- End-to-end: accepted output is a minimal annihilator and generates the
entire annihilator ideal. The only sequence premises concern the input. -/
theorem run_sound (f : ℕ → K) (hf : (f : Gm K) ≠ 0)
    (next : (S : State q) → Decision f S) (S : State q) (h : S.Holds f) :
    (run f next S).Sound f := by
  cases hnxt : next S with
  | unresolved => rw [run, hnxt]; trivial
  | finish checks =>
    rw [run, hnxt]
    dsimp only
    split
    · rename_i hc
      have hn := covers_sound hc
      exact ⟨h, no_lower_of_no_rightFactor S.operator S.order (State.annihilates h) hn,
        ann_eq_span_of_no_rightFactor S.operator S.order S.order_exact (State.annihilates h) hn⟩
    · trivial
  | reduce B c =>
    rw [run, hnxt]
    dsimp only
    split
    · exact run_sound f hf next B (c.sound h)
    · trivial
termination_by S.order
decreasing_by omega

/-- Number of certificate decisions, including the final decision. -/
noncomputable def calls (f : ℕ → K) (next : (S : State q) → Decision f S) (S : State q) : ℕ :=
  match next S with
  | .reduce B _ => if _h : B.order < S.order then 1 + calls f next B else 1
  | _ => 1
termination_by S.order
decreasing_by omega

theorem calls_le (f : ℕ → K) (next : (S : State q) → Decision f S) (S : State q) :
    calls f next S ≤ S.order + 1 := by
  cases hnxt : next S with
  | unresolved => rw [calls, hnxt]; dsimp only; omega
  | finish checks => rw [calls, hnxt]; dsimp only; omega
  | reduce B c =>
    rw [calls, hnxt]
    dsimp only
    rw [dif_pos c.decreases]
    have hi := calls_le f next B
    have hd := c.decreases
    omega
termination_by S.order
decreasing_by exact c.decreases

/-- Explicit endpoint form of the general algorithm theorem. -/
theorem accepted_minimal (f : ℕ → K) (hf : (f : Gm K) ≠ 0)
    (next : (S : State q) → Decision f S) (S B : State q)
    (hinput : S.Holds f) (haccepted : run f next S = .minimal B) :
    B.Holds f ∧
      (∀ R : QWeyl K q, OrdLT R B.order → R • (f : Gm K) = 0 → R = 0) ∧
      ann (f : Gm K) = Submodule.span (QWeyl K q) {B.operator} := by
  have h := run_sound f hf next S hinput
  rw [haccepted] at h
  exact h

/-- A complete order-one terminal table is obtained from nonzeroness alone. -/
theorem order_one_covered (P : QWeyl K q) (u : Gm K) (hu : u ≠ 0) :
    covers 1 [OrderCheck.zero P u hu] = true := by
  rfl

/-- Repetition cannot make an incomplete table look complete. -/
theorem repeated_zero_incomplete (P : QWeyl K q) (u : Gm K) (hu : u ≠ 0) :
    covers 2 [OrderCheck.zero P u hu, OrderCheck.zero P u hu] = false := by
  rfl

#print axioms Universal.sound
#print axioms run_sound
#print axioms calls_le
#print axioms accepted_minimal

end JonesRec.Ore.Minimization
