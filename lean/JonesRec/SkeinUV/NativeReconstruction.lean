import JonesRec.SkeinUV.ProducerReconstruction
import JonesRec.SkeinUV.NativeColumnBinding

/-! The reconstruction bridge consumes the existing integer TL/6j evaluation,
not a new scalar evaluator. The base field and observation field are kept
separate so that character reconstruction can be faithful. -/
namespace JonesRec.SkeinUV.Producer.Native
open Polynomial RationalReplay RationalReplay.Wire Certificate
noncomputable section
variable {K L : Type*} [Field K] [Field L] [CharZero L] [Algebra K L]

/-- Producer correctness with the native query formulas substituted, over
an arbitrary admissible observation field. -/
theorem produced_observed (a : ℕ) (D : Certificate.Diagram ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate)
    (arithmetic : Syntax.Expr ℕ → Option Wire.Fraction)
    (P : (job a D table arithmetic).Produced)
    (A x : Kˣ) (u v : Lˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ L) (scalarUnit A) u v))
    (hx : (scalarUnit (L := L) x:L)=
      -(((scalarUnit (L := L) A^(2:ℤ)*u^(2:ℤ):Lˣ):L)+
        (((scalarUnit (L := L) A^(2:ℤ)*u^(2:ℤ))⁻¹:Lˣ):L))) :
    P.rows.map (fun row => (aeval
      (-(((scalarUnit (L := L) A^(2:ℤ)*v^(4:ℤ):Lˣ):L)+
        (((scalarUnit (L := L) A^(2:ℤ)*v^(4:ℤ))⁻¹:Lˣ):L))))
      (ProductionPolynomial.realize A x row))=
      D.run nativeGeometry (nativeScalars (scalarUnit (L := L) A:L) a D.root) := by
  have h := P.observed A x u v hf hx
  have he : (fun q => (NativeExpression.query a D.root q).eval
      (evalPoly (algebraMap ℚ L) (scalarUnit A) u v))=
      (fun q => q.value (nativeScalars (scalarUnit (L := L) A:L) a D.root)) := by
    funext q
    exact NativeExpression.eval_query (algebraMap ℚ L) (scalarUnit A) u v a D.root q
  change _=D.run nativeGeometry
    (Syntax.evalScalars _ (fun q => (NativeExpression.query a D.root q).eval
      (evalPoly (algebraMap ℚ L) (scalarUnit A) u v)) (Syntax.scalars ℕ)) at h
  rw [he] at h
  exact h

/-- The observed reconstructed polynomials are the complete existing native
cable contraction, including fusion, encircling and diagram framing. -/
theorem produced_cable_observed {a : ℕ} {events : List Morse.Event}
    (p : Morse.Cable.Pieces [a,a] events) (root : ℕ) (framing : ℤ) (count : ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate)
    (arithmetic : Syntax.Expr ℕ → Option Wire.Fraction)
    (P : (job a (cableDiagram p root framing count) table arithmetic).Produced)
    (A x : Kˣ) (u v : Lˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ L) (scalarUnit A) u v))
    (hx : (scalarUnit (L := L) x:L)=
      -(((scalarUnit (L := L) A^(2:ℤ)*u^(2:ℤ):Lˣ):L)+
        (((scalarUnit (L := L) A^(2:ℤ)*u^(2:ℤ))⁻¹:Lˣ):L))) :
    P.rows.map (fun row => (aeval
      (-(((scalarUnit (L := L) A^(2:ℤ)*v^(4:ℤ):Lˣ):L)+
        (((scalarUnit (L := L) A^(2:ℤ)*v^(4:ℤ))⁻¹:Lˣ):L))))
      (ProductionPolynomial.realize A x row))=
      cableColumns (scalarUnit (L := L) A:L) a root p.left p.right
        p.split.position p.split.count framing count := by
  rw [produced_observed a (cableDiagram p root framing count) table arithmetic P A x u v hf hx]
  apply columns_cable
  exact FuseLocal.block_length _ _ _ p.block_fits

end
end JonesRec.SkeinUV.Producer.Native
#print axioms JonesRec.SkeinUV.Producer.Native.produced_observed
#print axioms JonesRec.SkeinUV.Producer.Native.produced_cable_observed
