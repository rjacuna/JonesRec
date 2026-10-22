import JonesRec.SkeinUV.NativeReconstruction

/-! Interpretation of a typed source in the existing native TL/6j algebra.
The native diagram is obtained before inspecting output rows. Its polynomial
class is faithful character reconstruction of its native contraction. This
proves the diagram-evaluation equality rather than assuming `native_diagrams`.
It is not a claim about execution of the external Python interpreter. -/
namespace JonesRec.SkeinUV.Producer.Native
open Polynomial RationalReplay RationalReplay.Wire Certificate
noncomputable section

/-- Successful source compilation, independent of returned polynomial rows.
The dependent type retains the original events and boundary colours. -/
structure Input.Compiled (I : Input) where
  pieces : Morse.Cable.Pieces [I.a,I.a] I.events
  accepted : Morse.Cable.compilePieces [I.a,I.a] I.events=some pieces

namespace Input.Compiled
variable {I : Input}

/-- Full native contraction, including the marked block and framing. -/
def values {K : Type*} [Field K] (d : I.Compiled) (A : K) : List K :=
  cableColumns A I.a I.root d.pieces.left d.pieces.right
    d.pieces.split.position d.pieces.split.count I.framing I.count

/-- Compilation is deterministic; there are no independent model operands. -/
theorem unique (d e : I.Compiled) : d=e := by
  have h : d.pieces=e.pieces := Option.some.inj (d.accepted.symm.trans e.accepted)
  cases d
  cases e
  cases h
  rfl

/-- Reconstruct the source's class in the meridian-identified TL character
algebra, using its native values and not the producer's output. -/
def classes {K : Type*} [Field K] (d : I.Compiled) (A : Kˣ) : List K[X] :=
  (d.values (scalarUnit (L := RatFunc K) A : RatFunc K)).map
    (CharacterReconstruction.recover A)
end Input.Compiled

private theorem transported_rows {J J' : Certificate.Job ℕ} (h : J=J')
    (P : J.Produced) : (h ▸ P : J'.Produced).rows=P.rows := by
  cases h
  rfl

namespace Input.Produced
variable {I : Input} (P : I.Produced)

def source : I.Compiled := ⟨P.pieces,P.pieces_compiled⟩

/-- Both interpretations compute the same existing TL/6j contraction, for
every row of every accepted source. No diagram-evaluation premise is needed. -/
theorem native_diagrams (d : I.Compiled) :
    P.output.rows.map rowValue=d.values (Formal.A : FormalField) := by
  have hd : d=P.source := d.unique P.source
  subst d
  exact P.rows_native

variable {K : Type*} [Field K] [CharZero K]

/-- Observe the same categorical calculation by an independent character.
The hypotheses only specify a faithful coefficient specialization. -/
theorem character_diagrams (d : I.Compiled) (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K))) :
    P.output.rows.map (fun row => CharacterReconstruction.observe A
      (ProductionPolynomial.realize A x row))=
      d.values (scalarUnit (L := RatFunc K) A : RatFunc K) := by
  have h := produced_cable_observed P.pieces I.root I.framing I.count I.table I.arithmetic
    (P.job_eq ▸ P.output) A x u characterVariable hf hx
  rw [transported_rows,character_scalar] at h
  have hd : d=P.source := d.unique P.source
  subst d
  exact h

/-- Faithful reconstruction closes the diagram/producer square. This is an
identity of polynomial classes, not only agreement at finitely many colours. -/
theorem reconstructed_tl (d : I.Compiled) (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K))) :
    P.output.rows.map (ProductionPolynomial.realize A x)=d.classes A := by
  have h := congrArg (List.map (CharacterReconstruction.recover A))
    (P.character_diagrams d A x u hf hx)
  simpa [Input.Compiled.classes,List.map_map,Function.comp_def] using h

include P in
/-- Each native value is representable: the fallback in `recover` is never
used on an accepted output. -/
theorem classes_character (d : I.Compiled) (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K))) :
    (d.classes A).map (CharacterReconstruction.observe A)=
      d.values (scalarUnit (L := RatFunc K) A : RatFunc K) := by
  rw [←P.reconstructed_tl d A x u hf hx,List.map_map]
  exact P.character_diagrams d A x u hf hx

/-- Apply any fixed linear interpretation (in particular, a supplied
attachment map) after the proved TL reconstruction. -/
theorem interpreted_tl {M : Type*} [AddCommGroup M] [Module K M]
    (d : I.Compiled) (meaning : K[X] →ₗ[K] M)
    (A x : Kˣ) (u : (RatFunc K)ˣ)
    (hf : Function.Injective (evalPoly (algebraMap ℚ (RatFunc K))
      (scalarUnit A) u characterVariable))
    (hx : (scalarUnit (L := RatFunc K) x:RatFunc K)=
      -(((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ):(RatFunc K)ˣ):RatFunc K)+
        (((scalarUnit (L := RatFunc K) A^(2:ℤ)*u^(2:ℤ))⁻¹:(RatFunc K)ˣ):RatFunc K))) :
    P.output.rows.map (fun row => meaning (ProductionPolynomial.realize A x row))=
      (d.classes A).map meaning := by
  simpa only [List.map_map,Function.comp_def] using
    congrArg (List.map meaning) (P.reconstructed_tl d A x u hf hx)

end Input.Produced
end
end JonesRec.SkeinUV.Producer.Native
#print axioms JonesRec.SkeinUV.Producer.Native.Input.Produced.native_diagrams
#print axioms JonesRec.SkeinUV.Producer.Native.Input.Produced.reconstructed_tl
#print axioms JonesRec.SkeinUV.Producer.Native.Input.Produced.classes_character

#print axioms JonesRec.SkeinUV.Producer.Native.Input.Produced.interpreted_tl
