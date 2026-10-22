import JonesRec.SkeinUV.ProductionConvention
import JonesRec.SkeinUV.Frontier
import JonesRec.SkeinUV.Semantics

/-! The five-integer monomials serialized by compute_central and consumed by
run.execute. The two meridian exponents b,bp are added before forming K[y]. -/
namespace JonesRec.SkeinUV.ProductionPolynomial
open Polynomial
noncomputable section
variable {K : Type*} [Field K]

structure Term where
  a : ℤ
  b : ℤ
  bp : ℤ
  y : ℕ
  coefficient : ℤ
  deriving DecidableEq, Repr

def Term.value (t x : Kˣ) (m : Term) : K[X] :=
  C ((m.coefficient:K)*(t:K)^m.a*(x:K)^(m.b+m.bp))*X^m.y

def realize (t x : Kˣ) (rows : List Term) : K[X] := (rows.map (Term.value t x)).sum

def Term.mirror (m : Term) : Term := {m with a := -m.a}

def decode : List ℤ → Option Term
  | [a,b,bp,d,c] => if 0≤d then some ⟨a,b,bp,d.toNat,c⟩ else none
  | _ => none

@[simp] theorem decode_term (a b bp c : ℤ) (d : ℕ) :
    decode [a,b,bp,(d:ℤ),c]=some ⟨a,b,bp,d,c⟩ := by simp [decode]

theorem decode_negative (a b bp c d : ℤ) (hd : d<0) : decode [a,b,bp,d,c]=none := by
  simp [decode,show ¬0≤d by omega]

@[simp] theorem mirror_mirror (m : Term) : m.mirror.mirror=m := by cases m; simp [Term.mirror]

theorem mirror_value (t x : Kˣ) (ι : K ≃+* K)
    (ht : ι (t:K)=(t:K)⁻¹) (hx : ι (x:K)=(x:K)) (m : Term) :
    (m.value t x).map ι.toRingHom=m.mirror.value t x := by
  simp [Term.value,Term.mirror,Polynomial.map_mul,Polynomial.map_C,map_zpow₀,ht,hx,zpow_neg]

theorem mirror_realize (t x : Kˣ) (ι : K ≃+* K)
    (ht : ι (t:K)=(t:K)⁻¹) (hx : ι (x:K)=(x:K)) (rows : List Term) :
    (realize t x rows).map ι.toRingHom=realize t x (rows.map Term.mirror) := by
  induction rows with
  | nil => simp [realize]
  | cons m rows ih =>
    simpa only [realize,List.map_cons,List.sum_cons,Polynomial.map_add,List.map_map] using
      congrArg₂ (·+·) (mirror_value t x ι ht hx m) ih

theorem realize_append (t x : Kˣ) (left right : List Term) :
    realize t x (left++right)=realize t x left+realize t x right := by simp [realize,List.sum_append]

/-- Both serialized meridian powers contribute to the coefficient of y^d. -/
theorem value_yp (t x : Kˣ) (a b bp c : ℤ) (d : ℕ) :
    Term.value t x ⟨a,b,bp,d,c⟩ = C ((c:K)*(t:K)^a*(x:K)^b*(x:K)^bp)*X^d := by
  simp only [Term.value,zpow_add₀ (Units.ne_zero x)]
  ring

end
end JonesRec.SkeinUV.ProductionPolynomial
#print axioms JonesRec.SkeinUV.ProductionPolynomial.mirror_realize
#print axioms JonesRec.SkeinUV.ProductionPolynomial.value_yp
