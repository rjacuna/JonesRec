import JonesRec.SkeinUV.ProducerDescent

/-! Checked, normalized evaluation of a full producer circuit. Arithmetic
normalizations are cross-multiplied against the computed operands. A proved
zero product does not request unreachable scalar values. This models the
runtime's sparse zero removal without requiring a nonzero support oracle. -/
namespace JonesRec.SkeinUV.Producer.Replay
open RationalReplay RationalReplay.Wire

variable {C : Type*}

def valid (p : Wire.Fraction) : Bool := !(Wire.equal p.denominator [])
def zero (p : Wire.Fraction) : Bool := Wire.equal p.numerator []

def normalize (suggestion : Option Wire.Fraction) (expected : Wire.Fraction) : Option Wire.Fraction :=
  if valid expected then
    match suggestion with
    | none => some expected
    | some reported => if valid reported && reported.equivalent expected then some reported else none
  else none

def eval (spec : Syntax.Query C → RationalReplay.Expr)
    (scalars : Syntax.Query C → Option Wire.Certificate)
    (arithmetic : Syntax.Expr C → Option Wire.Fraction) : Syntax.Expr C → Option Wire.Fraction
  | .constant q => some (.constant q)
  | .atom q => do
    let c ← scalars q
    if c.checkAgainst (spec q) then some c.report else none
  | e@(.add x y) => do
    let a ← eval spec scalars arithmetic x
    let b ← eval spec scalars arithmetic y
    normalize (arithmetic e) (a.add b)
  | e@(.mul x y) => do
    let a ← eval spec scalars arithmetic x
    if zero a then some (.constant 0) else do
      let b ← eval spec scalars arithmetic y
      normalize (arithmetic e) (a.mul b)
  | e@(.pow x n) =>
    if n=0 then some (.constant 1) else do
      let a ← eval spec scalars arithmetic x
      normalize (arithmetic e) (a.pow n)

noncomputable section
variable {K : Type*} [Field K]

theorem valid_regular (p : Wire.Fraction) (f : Poly →+* K) (hf : Function.Injective f)
    (h : valid p=true) : p.decode.regular f := by
  intro hz
  have hp : Wire.polynomial p.denominator=0 := hf (by simpa only [Wire.Fraction.decode, map_zero] using hz)
  have he : Wire.equal p.denominator []=true := (Wire.equal_iff _ _).mpr (by simpa [Wire.polynomial] using hp)
  simp [valid,he] at h

theorem zero_eval (p : Wire.Fraction) (f : Poly →+* K) (h : zero p=true) :
    p.decode.eval f=0 := by
  have hp := (Wire.equal_iff p.numerator []).mp h
  simp only [Wire.polynomial] at hp
  simp [Wire.Fraction.decode,RationalReplay.Fraction.eval,hp]

theorem normalize_sound (suggestion : Option Wire.Fraction) (expected out : Wire.Fraction)
    (h : normalize suggestion expected=some out) (f : Poly →+* K) (hf : Function.Injective f) :
    out.decode.regular f ∧ expected.decode.regular f ∧ out.decode.eval f=expected.decode.eval f := by
  cases suggestion with
  | none =>
    by_cases hv : valid expected=true
    · simp [normalize,hv] at h
      subst out
      have hr := valid_regular expected f hf hv
      exact ⟨hr,hr,rfl⟩
    · simp [normalize,hv] at h
  | some reported =>
    by_cases hv : valid expected=true
    · by_cases hc : (valid reported && reported.equivalent expected)=true
      · simp [normalize,hv,hc] at h
        subst out
        obtain ⟨hr,heq⟩ := Bool.and_eq_true_iff.mp hc
        have hh := valid_regular reported f hf hr
        have he := valid_regular expected f hf hv
        exact ⟨hh,he,equivalent_eval _ _ f ((Wire.Fraction.equivalent_iff _ _).mp heq) hh he⟩
      · simp [normalize,hv,hc] at h
    · simp [normalize,hv] at h

theorem decode_pow (p : Wire.Fraction) (n : ℕ) :
    (p.pow n).decode=⟨p.decode.numerator^n,p.decode.denominator^n⟩ := by
  induction n with
  | zero => simp [Wire.Fraction.pow,Wire.decode_constant,RationalReplay.Fraction.constant,← AddMonoidAlgebra.one_def]
  | succ n ih =>
    simp only [Wire.Fraction.pow,Wire.decode_mul,ih,RationalReplay.Fraction.mul]
    congr 1 <;> simp [pow_succ,mul_comm]

theorem eval_sound (spec : Syntax.Query C → RationalReplay.Expr)
    (scalars : Syntax.Query C → Option Wire.Certificate)
    (arithmetic : Syntax.Expr C → Option Wire.Fraction) (e : Syntax.Expr C)
    (out : Wire.Fraction) (h : eval spec scalars arithmetic e=some out)
    (f : Poly →+* K) (hf : Function.Injective f) :
    out.decode.regular f ∧ out.decode.eval f=
      e.eval (f.comp (algebraMap ℚ Poly)) (fun q => (spec q).eval f) := by
  induction e generalizing out with
  | constant q =>
    simp only [eval,Option.some.injEq] at h
    subst out
    constructor
    · simp [Wire.decode_constant,RationalReplay.Fraction.constant,RationalReplay.Fraction.regular]
    · simp only [Wire.decode_constant,RationalReplay.Fraction.constant,RationalReplay.Fraction.eval,
        map_one,div_one,Syntax.Expr.eval]
      rfl
  | atom q =>
    cases ht : scalars q with
    | none => simp [eval,ht] at h
    | some c =>
      by_cases hc : c.checkAgainst (spec q)=true
      · simp [eval,ht,hc] at h
        subst out
        have hreg := c.check_regular f hf (Bool.and_eq_true_iff.mp hc).1
        have hh := (Bool.and_eq_true_iff.mp hc).1
        have hlocal : c.localCheck=true := by
          cases c <;> exact (Bool.and_eq_true_iff.mp hh).1
        exact ⟨(c.local_regular f hf hlocal).1,(c.checked_formal (spec q) f hf hc)⟩
      · simp [eval,ht,hc] at h
  | add x y ix iy =>
    cases hx : eval spec scalars arithmetic x with
    | none => simp [eval,hx] at h
    | some a =>
      cases hy : eval spec scalars arithmetic y with
      | none => simp [eval,hx,hy] at h
      | some b =>
        simp only [eval,hx,hy,Option.bind_some] at h
        obtain ⟨hr,_,he⟩ := normalize_sound _ _ _ h f hf
        obtain ⟨ha,ea⟩ := ix a hx
        obtain ⟨hb,eb⟩ := iy b hy
        refine ⟨hr,he.trans ?_⟩
        rw [Wire.decode_add,eval_add _ _ f ha hb,ea,eb]
        rfl
  | mul x y ix iy =>
    cases hx : eval spec scalars arithmetic x with
    | none => simp [eval,hx] at h
    | some a =>
      obtain ⟨ha,ea⟩ := ix a hx
      by_cases hz : zero a=true
      · simp [eval,hx,hz] at h
        subst out
        have hv : x.eval (f.comp (algebraMap ℚ Poly)) (fun q => (spec q).eval f)=0 :=
          ea.symm.trans (zero_eval a f hz)
        simp [Wire.decode_constant,RationalReplay.Fraction.constant,RationalReplay.Fraction.regular,
          RationalReplay.Fraction.eval,Syntax.Expr.eval,hv]
      · cases hy : eval spec scalars arithmetic y with
        | none => simp [eval,hx,hz,hy] at h
        | some b =>
          simp [eval,hx,hy,hz] at h
          obtain ⟨hr,_,he⟩ := normalize_sound _ _ _ h f hf
          obtain ⟨hb,eb⟩ := iy b hy
          refine ⟨hr,he.trans ?_⟩
          rw [Wire.decode_mul,eval_mul _ _ f,ea,eb]
          rfl
  | pow x n ix =>
    by_cases hn : n=0
    · subst n
      simp [eval] at h
      subst out
      simp [Wire.decode_constant,RationalReplay.Fraction.constant,RationalReplay.Fraction.regular,
        RationalReplay.Fraction.eval,Syntax.Expr.eval,← AddMonoidAlgebra.one_def]
    · cases hx : eval spec scalars arithmetic x with
      | none => simp [eval,hn,hx] at h
      | some a =>
        simp [eval,hn,hx] at h
        obtain ⟨hr,_,he⟩ := normalize_sound _ _ _ h f hf
        obtain ⟨ha,ea⟩ := ix a hx
        refine ⟨hr,he.trans ?_⟩
        simp only [decode_pow,RationalReplay.Fraction.eval,map_pow,← div_pow,Syntax.Expr.eval]
        exact congrArg (fun z : K => z^n) ea

variable [DecidableEq C]

/-- Evaluate every column; `mapM` fails on the first missing or corrupt input. -/
def columns (spec : Syntax.Query C → RationalReplay.Expr)
    (scalars : Syntax.Query C → Option Wire.Certificate)
    (arithmetic : Syntax.Expr C → Option Wire.Fraction)
    (D : Certificate.Diagram C) (g : Geometry C) : Option (List Wire.Fraction) :=
  (D.circuit g).mapM (eval spec scalars arithmetic)

def descend (p : Wire.Fraction) : Option (List ProductionPolynomial.Term) :=
  Certificate.descend (.constant 0 p)

def produce (spec : Syntax.Query C → RationalReplay.Expr)
    (scalars : Syntax.Query C → Option Wire.Certificate)
    (arithmetic : Syntax.Expr C → Option Wire.Fraction)
    (D : Certificate.Diagram C) (g : Geometry C) : Option (List (List ProductionPolynomial.Term)) := do
  let values ← columns spec scalars arithmetic D g
  values.mapM descend

theorem produce_correct
    (spec : Syntax.Query C → RationalReplay.Expr)
    (scalars : Syntax.Query C → Option Wire.Certificate)
    (arithmetic : Syntax.Expr C → Option Wire.Fraction)
    (D : Certificate.Diagram C) (g : Geometry C)
    (rows : List (List ProductionPolynomial.Term))
    (h : produce spec scalars arithmetic D g=some rows)
    (f : ℚ →+* K) (A u v x : Kˣ)
    (hf : Function.Injective (evalPoly f A u v))
    (hx : (x:K) = -(((A^(2:ℤ)*u^(2:ℤ):Kˣ):K)+(((A^(2:ℤ)*u^(2:ℤ))⁻¹:Kˣ):K))) :
    rows.map (fun row => (ProductionPolynomial.realize A x row).eval
      (-(((A^(2:ℤ)*v^(4:ℤ):Kˣ):K)+(((A^(2:ℤ)*v^(4:ℤ))⁻¹:Kˣ):K))))=
      D.run g (Syntax.evalScalars ((evalPoly f A u v).comp (algebraMap ℚ Poly))
        (fun q => (spec q).eval (evalPoly f A u v)) (Syntax.scalars C)) := by
  cases hv : columns spec scalars arithmetic D g with
  | none => simp [produce,hv] at h
  | some values =>
    simp only [produce,hv,Option.bind_some] at h
    have hd := Certificate.mapM_values values rows descend h
      (fun row => (ProductionPolynomial.realize A x row).eval
        (-(((A^(2:ℤ)*v^(4:ℤ):Kˣ):K)+(((A^(2:ℤ)*v^(4:ℤ))⁻¹:Kˣ):K))))
      (fun p => p.decode.eval (evalPoly f A u v))
      (fun p row hp => Certificate.descend_correct (.constant 0 p) row hp f A u v x hx)
    have he := Certificate.mapM_values (D.circuit g) values (eval spec scalars arithmetic) hv
      (fun p => p.decode.eval (evalPoly f A u v))
      (Syntax.Expr.eval ((evalPoly f A u v).comp (algebraMap ℚ Poly))
        (fun q => (spec q).eval (evalPoly f A u v)))
      (fun e p hp => (eval_sound spec scalars arithmetic e p hp (evalPoly f A u v) hf).2)
    rw [hd,he]
    exact Syntax.columns_eval _ _ _ _ _ _ _ _ _ _ _ _

end
end JonesRec.SkeinUV.Producer.Replay
#print axioms JonesRec.SkeinUV.Producer.Replay.eval_sound
