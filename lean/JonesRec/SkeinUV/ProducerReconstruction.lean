import JonesRec.SkeinUV.CharacterReconstruction
import JonesRec.SkeinUV.AttachmentAssembly

/-! Connect the actual checked producer to pre-attachment reconstruction.
The polynomial-evaluation identity is proved from Job.Produced.correct; it is
not supplied as a per-output hypothesis. Coefficient extension is explicit.
-/
namespace JonesRec.SkeinUV.Producer.Certificate
open Polynomial RationalReplay RationalReplay.Wire SkeinReconstruction
noncomputable section
variable {C K L : Type*} [DecidableEq C] [Field K] [Field L] [CharZero L] [Algebra K L]

def scalarUnit (a : Kˣ) : Lˣ := Units.map (algebraMap K L).toMonoidHom a

omit [CharZero L] in
theorem map_realize (A x : Kˣ) (row : List ProductionPolynomial.Term) :
    (ProductionPolynomial.realize A x row).map (algebraMap K L)=
      ProductionPolynomial.realize (scalarUnit (L := L) A) (scalarUnit (L := L) x) row := by
  induction row with
  | nil => simp [ProductionPolynomial.realize]
  | cons m rows ih =>
    simp only [ProductionPolynomial.realize,List.map_cons,List.sum_cons] at *
    rw [Polynomial.map_add,ih]
    congr 1
    simp [ProductionPolynomial.Term.value,scalarUnit,map_zpow₀]

/-- Entire returned row family evaluated over the same coefficient extension
as the geometric observation. Every value comes from the accepted source job. -/
theorem Job.Produced.observed {J : Job C} (P : J.Produced)
    (A x : Kˣ) (u v : Lˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ L) (scalarUnit (L := L) A) u v))
    (hx : (scalarUnit (L := L) x:L) =
      -(((scalarUnit (L := L) A^(2:ℤ)*u^(2:ℤ):Lˣ):L)+
        (((scalarUnit (L := L) A^(2:ℤ)*u^(2:ℤ))⁻¹:Lˣ):L))) :
    P.rows.map (fun row => (aeval
      (-(((scalarUnit (L := L) A^(2:ℤ)*v^(4:ℤ):Lˣ):L)+
        (((scalarUnit (L := L) A^(2:ℤ)*v^(4:ℤ))⁻¹:Lˣ):L))))
      (ProductionPolynomial.realize A x row))=
      J.diagram.run J.geometry
        (Syntax.evalScalars
          ((evalPoly (algebraMap ℚ L) (scalarUnit (L := L) A) u v).comp (algebraMap ℚ Poly))
          (fun q => (J.spec q).eval
            (evalPoly (algebraMap ℚ L) (scalarUnit (L := L) A) u v)) (Syntax.scalars C)) := by
  have h := P.correct (algebraMap ℚ L) (scalarUnit (L := L) A) u v (scalarUnit (L := L) x) hf hx
  convert h using 1
  apply List.map_congr_left
  intro row hrow
  rw [aeval_def,eval₂_eq_eval_map,map_realize]

/-- A geometric native-evaluation law plus the proven producer identity
reconstructs each returned polynomial in the pre-attachment module. -/
theorem Job.Produced.reconstructed {J : Job C} (P : J.Produced)
    {H₀ : Presentation K} (r : Reconstruction H₀ L)
    (A x : Kˣ) (u v : Lˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ L) (scalarUnit (L := L) A) u v))
    (hx : (scalarUnit (L := L) x:L) =
      -(((scalarUnit (L := L) A^(2:ℤ)*u^(2:ℤ):Lˣ):L)+
        (((scalarUnit (L := L) A^(2:ℤ)*u^(2:ℤ))⁻¹:Lˣ):L)))
    (observer : ∀ p : K[X], r.scalar p=
      (aeval (-(((scalarUnit (L := L) A^(2:ℤ)*v^(4:ℤ):Lˣ):L)+
        (((scalarUnit (L := L) A^(2:ℤ)*v^(4:ℤ))⁻¹:Lˣ):L)))) p)
    (diagram : Fin P.rows.length → H₀.Diagram)
    (native_diagrams : (List.ofFn fun j => r.observe (H₀.classOf (diagram j)))=
      J.diagram.run J.geometry
        (Syntax.evalScalars
          ((evalPoly (algebraMap ℚ L) (scalarUnit (L := L) A) u v).comp (algebraMap ℚ Poly))
          (fun q => (J.spec q).eval
            (evalPoly (algebraMap ℚ L) (scalarUnit (L := L) A) u v)) (Syntax.scalars C))) :
    ∀ j : Fin P.rows.length,
      r.realize (ProductionPolynomial.realize A x P.rows[j.val])=
        H₀.classOf (diagram j) := by
  have h := P.observed A x u v hf hx
  rw [←native_diagrams] at h
  intro j
  apply r.faithful
  change r.scalar (ProductionPolynomial.realize A x P.rows[j.val])=_
  rw [observer]
  have hj := congrArg (fun xs : List L => xs[j.val]?) h
  simpa using hj

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.Job.Produced.observed
#print axioms JonesRec.SkeinUV.Producer.Certificate.Job.Produced.reconstructed

namespace JonesRec.SkeinUV.Producer.Certificate
open Polynomial RationalReplay RationalReplay.Wire SkeinReconstruction
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K] [CharZero K]

def characterVariable : (RatFunc K)ˣ := Units.mk0 RatFunc.X RatFunc.X_ne_zero

omit [CharZero K] in
theorem character_scalar (A : Kˣ) :
    -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*characterVariable^(4:ℤ): (RatFunc K)ˣ):RatFunc K)+
      (((scalarUnit (L := RatFunc K) A^(2:ℤ)*characterVariable^(4:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K))=
      CharacterReconstruction.character A := by
  simp [scalarUnit,characterVariable,CharacterReconstruction.character,
    Units.val_zpow_eq_zpow_val]
  rfl

/-- Concrete character reconstruction: faithfulness and observer compatibility
are proved, not additional assumptions. The remaining diagram-evaluation
input is the mathematical TL interpretation of the source diagram. -/
theorem Job.Produced.reconstructed_character {J : Job C} (P : J.Produced)
    (H₀ : Presentation K) (basis : K[X] ≃ₗ[K] H₀.Module)
    (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K)))
    (diagram : Fin P.rows.length → H₀.Diagram)
    (native_diagrams : (List.ofFn fun j =>
      (CharacterReconstruction.reconstruction H₀ basis A).observe (H₀.classOf (diagram j)))=
      J.diagram.run J.geometry
        (Syntax.evalScalars
          ((evalPoly (algebraMap ℚ (RatFunc K)) (scalarUnit A) u characterVariable).comp
            (algebraMap ℚ Poly))
          (fun q => (J.spec q).eval
            (evalPoly (algebraMap ℚ (RatFunc K)) (scalarUnit A) u characterVariable))
          (Syntax.scalars C))) :
    ∀ j : Fin P.rows.length,
      basis (ProductionPolynomial.realize A x P.rows[j.val])=H₀.classOf (diagram j) := by
  apply P.reconstructed (CharacterReconstruction.reconstruction H₀ basis A)
    A x u characterVariable hf hx _ diagram native_diagrams
  intro p
  rw [CharacterReconstruction.reconstruction_scalar,character_scalar]
  rfl

/-- Apply the actual attachment map to the reconstructed source. The
pre-attachment native values are allowed to change under attachment. -/
theorem Job.Produced.attached {J : Job C} (P : J.Produced)
    {H₀ H : Presentation K} (r : Reconstruction H₀ (RatFunc K))
    (attachment : Inclusion H₀ H)
    (A x : Kˣ) (u v : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K)) (scalarUnit A) u v))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K)))
    (observer : ∀ p : K[X], r.scalar p=
      (aeval (-(((scalarUnit (L := RatFunc K) A^(2:ℤ)*v^(4:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*v^(4:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K)))) p)
    (diagram : Fin P.rows.length → H₀.Diagram)
    (native_diagrams : (List.ofFn fun j => r.observe (H₀.classOf (diagram j)))=
      J.diagram.run J.geometry
        (Syntax.evalScalars
          ((evalPoly (algebraMap ℚ (RatFunc K)) (scalarUnit A) u v).comp (algebraMap ℚ Poly))
          (fun q => (J.spec q).eval
            (evalPoly (algebraMap ℚ (RatFunc K)) (scalarUnit A) u v)) (Syntax.scalars C))) :
    ∀ j : Fin P.rows.length,
      r.meaning attachment (ProductionPolynomial.realize A x P.rows[j.val])=
        H.classOf (attachment.diagram (diagram j)) := by
  intro j
  change attachment.map (r.realize _)=_
  rw [P.reconstructed r A x u v hf hx observer diagram native_diagrams j,
    attachment.map_class]

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.Job.Produced.reconstructed_character
#print axioms JonesRec.SkeinUV.Producer.Certificate.Job.Produced.attached

namespace JonesRec.SkeinUV.Producer.Certificate
open Polynomial RationalReplay RationalReplay.Wire
noncomputable section
variable {C K : Type*} [DecidableEq C] [Field K] [CharZero K]

/-- The original source circuit's scalar values. This does not inspect its
exported rows or any assembly result. -/
def Job.characterValues (J : Job C) (A : Kˣ) (u : (RatFunc K)ˣ) : List (RatFunc K) :=
  J.diagram.run J.geometry
    (Syntax.evalScalars
      ((evalPoly (algebraMap ℚ (RatFunc K)) (scalarUnit A) u characterVariable).comp
        (algebraMap ℚ Poly))
      (fun q => (J.spec q).eval
        (evalPoly (algebraMap ℚ (RatFunc K)) (scalarUnit A) u characterVariable))
      (Syntax.scalars C))

/-- Independent mathematical reconstruction of the source's TL values.
The producer is used only in the proof below to establish representability. -/
def Job.reconstructedRows (J : Job C) (A : Kˣ) (u : (RatFunc K)ˣ) : List K[X] :=
  (J.characterValues A u).map (CharacterReconstruction.recover A)

/-- Every returned polynomial is exactly the canonical reconstruction of the
original source calculation. No polynomial-output equality is an assumption. -/
theorem Job.Produced.canonical_reconstruction {J : Job C} (P : J.Produced)
    (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K))) :
    P.rows.map (ProductionPolynomial.realize A x)=J.reconstructedRows A u := by
  have h := P.observed A x u characterVariable hf hx
  rw [character_scalar] at h
  have hr := congrArg (List.map (CharacterReconstruction.recover A)) h
  simpa [Job.reconstructedRows,Job.characterValues,List.map_map,
    Function.comp_def] using hr

/-- Compose that proven reconstruction with any genuine attachment map.
This equality is listwise: it covers every returned column simultaneously. -/
theorem Job.Produced.reconstruction_then_attachment {J : Job C} (P : J.Produced)
    {M : Type*} [AddCommGroup M] [Module K M]
    (meaning : K[X] →ₗ[K] M) (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K))) :
    P.rows.map (fun row => meaning (ProductionPolynomial.realize A x row))=
      (J.reconstructedRows A u).map meaning := by
  simpa only [List.map_map,Function.comp_def] using
    congrArg (List.map meaning) (P.canonical_reconstruction A x u hf hx)

end
end JonesRec.SkeinUV.Producer.Certificate
#print axioms JonesRec.SkeinUV.Producer.Certificate.Job.Produced.canonical_reconstruction
#print axioms JonesRec.SkeinUV.Producer.Certificate.Job.Produced.reconstruction_then_attachment
