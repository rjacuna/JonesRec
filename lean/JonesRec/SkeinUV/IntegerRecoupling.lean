import JonesRec.SkeinUV.EngineBridge
import Mathlib.Algebra.BigOperators.Ring.List

/-! Integer-color scalar formulas underlying generic.py. This matches the
runtime's products of factorials and its per-summand normalization to the
existing Engine formulas used by the TL theorems. Affine-label chamber descent
and the nonvanishing conditions for Rat.value cancellation remain separate.
-/
namespace JonesRec.SkeinUV.IntegerRecoupling
variable {K : Type*} [Field K] [DecidableEq K]

/-- Product/inverse form accumulated by Rat for a theta with arms m,n,p. -/
noncomputable def thetaArms (A : Kˣ) (m n p : ℕ) : K :=
  (-1)^(m+n+p) * quantumFactorial A (m+n+p+1) *
    quantumFactorial A m * quantumFactorial A n * quantumFactorial A p *
    (quantumFactorial A (m+n))⁻¹ * (quantumFactorial A (n+p))⁻¹ *
    (quantumFactorial A (m+p))⁻¹

theorem thetaArms_eq (A : Kˣ) (m n p : ℕ)
    (hden : (A : K)^2-(A : K)^(-2 : ℤ) ≠ 0) :
    thetaArms A m n p = Engine.theta (A : K) (m+p) (m+n) (n+p) := by
  have hm : (m+p+(m+n)-(n+p))/2=m := by omega
  have hn : (m+n+(n+p)-(m+p))/2=n := by omega
  have hp : (m+p+(n+p)-(m+n))/2=p := by omega
  simp only [thetaArms, quantumFactorial_eq_engine A _ hden, Engine.theta, hm, hn, hp]
  simp only [div_eq_mul_inv, mul_inv_rev]
  ring

/-- The delta factorial ratio reduces to the Engine loop value when the
cancelled factorial is nonzero, exactly the Rat.value regularity condition. -/
theorem delta_ratio_eq (A : Kˣ) (n : ℕ)
    (hden : (A : K)^2-(A : K)^(-2 : ℤ) ≠ 0)
    (hn : quantumFactorial A n ≠ 0) :
    (-1 : K)^n * quantumFactorial A (n+1) / quantumFactorial A n =
      Engine.loop (A : K) n := by
  rw [quantumFactorial_succ]
  rw [mul_div_assoc, mul_div_right_comm, div_self hn, one_mul]
  rw [balanced_eq_engine A _ hden]
  rfl

/-- The runtime forms each tetrahedron summand with its common prefactor and
6j normalization inside the sum. The Engine factors them outside. -/
theorem sum_normalization (terms : List K) (pref loop thetaLeft thetaRight : K) :
    (terms.map (fun term => pref * term * loop * thetaLeft⁻¹ * thetaRight⁻¹)).sum =
      pref * terms.sum * loop / (thetaLeft*thetaRight) := by
  induction terms with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons]
    rw [ih]
    simp only [div_eq_mul_inv, mul_inv_rev]
    ring

/-- The exact low/high face indexing used by generic.recouple after its
(a,d,i,c,b,j) tetrahedron permutation. -/
def lowerFaces (a b i c d j : ℕ) : List ℕ :=
  [(a+b+i)/2,(d+c+i)/2,(a+d+j)/2,(c+b+j)/2]
def upperFaces (a b i c d j : ℕ) : List ℕ :=
  [(d+b+i+j)/2,(a+c+i+j)/2,(a+d+c+b)/2]

/-- Integer form of the production loop, including its four-face zero guard.
The affine runtime additionally requires that its summation interval is finite
and chamber-valid; these conditions are not silently omitted by this lemma. -/
noncomputable def runtimeRecouple (A : K) (a b i c d j : ℕ) : K :=
  if Engine.adm a b i && Engine.adm c d i && Engine.adm a d j && Engine.adm b c j then
    let low := lowerFaces a b i c d j
    let high := upperFaces a b i c d j
    let lo := low.foldl max 0
    let hi := high.foldl min ((a+d+c+b)/2)
    let pref := (high.map fun h => (low.map fun l => Engine.qfact A (h-l)).prod).prod *
      ([a,d,i,c,b,j].map fun v => (Engine.qfact A v)⁻¹).prod
    let terms := (List.range (hi+1-lo)).map fun offset =>
      let k := lo+offset
      (-1)^k * Engine.qfact A (k+1) *
        (low.map fun l => (Engine.qfact A (k-l))⁻¹).prod *
        (high.map fun h => (Engine.qfact A (h-k))⁻¹).prod
    (terms.map fun term => pref*term*Engine.loop A j *
      (Engine.theta A a d j)⁻¹ * (Engine.theta A b c j)⁻¹).sum
  else 0

theorem runtimeRecouple_eq (A : K) (a b i c d j : ℕ) :
    runtimeRecouple A a b i c d j = Engine.recouple A a b i c d j := by
  unfold runtimeRecouple Engine.recouple
  split
  · rw [sum_normalization]
    simp only [Engine.tet, lowerFaces, upperFaces, List.map_cons, List.map_nil,
      List.prod_cons, List.prod_nil]
    ring
  · rfl

/-- Runtime scalar for a loop around the selected fusion channel. This is a
scalar specialization lemma, not yet the topological encircling identity. -/
noncomputable def loopEigen (A u v : Kˣ) (ch : Label) : K :=
  -((Label.power A u v ((ch.add ch).add (Label.constant 2)) : Kˣ) : K) -
    (((Label.power A u v ((ch.add ch).add (Label.constant 2)) : Kˣ) : K))⁻¹

theorem loopEigen_specialize (A : Kˣ) (a b : ℤ) (ch : Label) (n : ℕ)
    (hch : ch.evaluate a b = (n:ℤ)) :
    loopEigen A (A^a) (A^b) ch = -Engine.casimir (A:K) n := by
  have he : ((ch.add ch).add (Label.constant 2)).evaluate a b = ((2*n+2:ℕ):ℤ) := by
    simp only [Label.evaluate_add, Label.evaluate_constant, hch]
    push_cast
    ring
  simp only [loopEigen, Label.power_specialize, he, Units.val_zpow_eq_zpow_val,
    Engine.casimir, zpow_neg, neg_add_rev]
  ring

end JonesRec.SkeinUV.IntegerRecoupling
#print axioms JonesRec.SkeinUV.IntegerRecoupling.thetaArms_eq
#print axioms JonesRec.SkeinUV.IntegerRecoupling.delta_ratio_eq
#print axioms JonesRec.SkeinUV.IntegerRecoupling.runtimeRecouple_eq

#print axioms JonesRec.SkeinUV.IntegerRecoupling.loopEigen_specialize
