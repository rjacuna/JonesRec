import JonesRec.SkeinUV.ProducerAssembly
import JonesRec.SkeinUV.ColoredCapSupport

/-! The same complete producer has an integer-colored native instance. Its
source diagrams are compiled by the established Morse compiler; every scalar
is checked against the independent native expression, and the complete
coefficient result is the native sparse contraction/fusion pairing. -/
namespace JonesRec.SkeinUV.Producer.Native
open RationalReplay RationalReplay.Wire
noncomputable section

def job (a : ℕ) (D : Certificate.Diagram ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate)
    (arithmetic : Syntax.Expr ℕ → Option Wire.Fraction) : Certificate.Job ℕ where
  diagram := D
  geometry := nativeGeometry
  spec := NativeExpression.query a D.root
  table := table
  arithmetic := arithmetic

def diagram {a : ℕ} {events : List Morse.Event}
    (p : Morse.Pieces [a,a] events) (root : ℕ) (framing : ℤ) (count : ℕ) : Certificate.Diagram ℕ :=
  ⟨[a,a],p.split.left,Morse.reverseEvents p.split.right,root,
    p.split.position,p.split.count,framing,count⟩

structure Input where
  a : ℕ
  root : ℕ
  events : List Morse.Event
  framing : ℤ
  count : ℕ
  table : Syntax.Query ℕ → Option Wire.Certificate
  arithmetic : Syntax.Expr ℕ → Option Wire.Fraction

def cableDiagram {a : ℕ} {events : List Morse.Event}
    (p : Morse.Cable.Pieces [a,a] events) (root : ℕ) (framing : ℤ) (count : ℕ) : Certificate.Diagram ℕ :=
  ⟨[a,a],p.split.left,Morse.reverseEvents p.split.right,root,
    p.split.position,p.split.count,framing,count⟩

def Input.compile (I : Input) : Option (Certificate.Job ℕ) :=
  (Morse.Cable.compilePieces [I.a,I.a] I.events).map fun p =>
    job I.a (cableDiagram p I.root I.framing I.count) I.table I.arithmetic

/-- No scalar value, support trace or intermediate dictionary is assumed.
The evaluated serialized rows are exactly the complete native calculation. -/
theorem produced_native (a : ℕ) (D : Certificate.Diagram ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate)
    (arithmetic : Syntax.Expr ℕ → Option Wire.Fraction)
    (P : (job a D table arithmetic).Produced) :
    P.rows.map (fun row => (ProductionPolynomial.realize Formal.A Formal.x row).eval
      (-(((Formal.A^(2:ℤ)*Formal.v^(4:ℤ):FormalFieldˣ):FormalField)+
        (((Formal.A^(2:ℤ)*Formal.v^(4:ℤ))⁻¹:FormalFieldˣ):FormalField))))=
      D.run nativeGeometry (nativeScalars (Formal.A:FormalField) a D.root) := by
  have h := P.formal
  have he : (fun q => (NativeExpression.query a D.root q).eval formalMap)=
      (fun q => q.value (nativeScalars (Formal.A:FormalField) a D.root)) := by
    funext q
    rw [← Formal.eval_eq]
    exact NativeExpression.eval_query (algebraMap ℚ FormalField) Formal.A Formal.u Formal.v a D.root q
  change _ = D.run nativeGeometry
    (Syntax.evalScalars _ (fun q => (NativeExpression.query a D.root q).eval formalMap) (Syntax.scalars ℕ)) at h
  rw [he] at h
  exact h

/-- Accepted original instructions provide both programs and the block bounds
used here. Dictionary collisions and zero pruning were already proved sound. -/
theorem produced_compiled {a : ℕ} {events : List Morse.Event}
    (p : Morse.Pieces [a,a] events) (root : ℕ) (framing : ℤ) (count : ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate)
    (arithmetic : Syntax.Expr ℕ → Option Wire.Fraction)
    (P : (job a (diagram p root framing count) table arithmetic).Produced) :
    P.rows.map (fun row => (ProductionPolynomial.realize Formal.A Formal.x row).eval
      (-(((Formal.A^(2:ℤ)*Formal.v^(4:ℤ):FormalFieldˣ):FormalField)+
        (((Formal.A^(2:ℤ)*Formal.v^(4:ℤ))⁻¹:FormalFieldˣ):FormalField))))=
      nativeColumns (Formal.A:FormalField) a root p.left p.right
        p.split.position p.split.count framing count := by
  rw [produced_native]
  apply columns_native
  exact FuseLocal.block_length _ _ _ p.block_fits

/-- Production compilation now accepts every equal-color cap, and the
complete checked output uses those exact compiled events and boundaries. -/
theorem produced_compiled_cable {a : ℕ} {events : List Morse.Event}
    (p : Morse.Cable.Pieces [a,a] events) (root : ℕ) (framing : ℤ) (count : ℕ)
    (table : Syntax.Query ℕ → Option Wire.Certificate)
    (arithmetic : Syntax.Expr ℕ → Option Wire.Fraction)
    (P : (job a (cableDiagram p root framing count) table arithmetic).Produced) :
    P.rows.map (fun row => (ProductionPolynomial.realize Formal.A Formal.x row).eval
      (-(((Formal.A^(2:ℤ)*Formal.v^(4:ℤ):FormalFieldˣ):FormalField)+
        (((Formal.A^(2:ℤ)*Formal.v^(4:ℤ))⁻¹:FormalFieldˣ):FormalField))))=
      cableColumns (Formal.A:FormalField) a root p.left p.right
        p.split.position p.split.count framing count := by
  rw [produced_native]
  apply columns_cable
  exact FuseLocal.block_length _ _ _ p.block_fits

/-- A successful public compile is bound to the original whole instruction
list; a separately supplied or truncated native program cannot be substituted. -/
theorem Input.compile_source (I : Input) (J : Certificate.Job ℕ) (h : I.compile=some J) :
    ∃ p : Morse.Cable.Pieces [I.a,I.a] I.events,
      Morse.Cable.compilePieces [I.a,I.a] I.events=some p ∧
      J=job I.a (cableDiagram p I.root I.framing I.count) I.table I.arithmetic := by
  obtain ⟨p,hp,hj⟩ := Option.map_eq_some_iff.mp h
  exact ⟨p,hp,hj.symm⟩

end
end JonesRec.SkeinUV.Producer.Native
#print axioms JonesRec.SkeinUV.Producer.Native.produced_compiled

#print axioms JonesRec.SkeinUV.Producer.Native.produced_compiled_cable
