import JonesRec.SkeinUV.ProducerNativeUV
import JonesRec.SkeinUV.Framing

/-! Source-bound columns in the native TL/6j algebra.

The semantic endpoint is the existing native contraction: compiled serial
maps, complete local fusion, and the norm/encircling pairing. It is not an
arbitrary interpretation of a new skein quotient. The producer's original
instruction list and framing are retained by the accepted source object.
-/
namespace JonesRec.SkeinUV.Producer.Native
open RationalReplay RationalReplay.Wire
noncomputable section
set_option maxHeartbeats 800000

variable {K : Type*} [Field K]

/-- One native TL/6j column: the jth power of the marked encircling operator
between the two compiled/fused halves, with the recorded framing. -/
def column (A : K) (a root : ℕ) {initial colors : List ℕ}
    {left right : List Morse.Event}
    (lp : Morse.Cable.Program initial left colors)
    (rp : Morse.Cable.Program initial right colors)
    (position size : ℕ) (framing : ℤ) (j : ℕ) : K :=
  diagonal (fun state => (nativeScalars A a root).norm colors state position size *
      (nativeScalars A a root).eigen (blockChannel nativeGeometry colors state position size)^j *
      (nativeScalars A a root).frame framing)
    (FuseLocal.fuseLocal 0 colors position size FuseLocal.integerCandidates (Engine.recouple A)
      (Morse.Cable.run A lp (Finsupp.single [root] 1)))
    (FuseLocal.fuseLocal 0 colors position size FuseLocal.integerCandidates (Engine.recouple A)
      (Morse.Cable.run A rp (Finsupp.single [root] 1)))

theorem cableColumns_eq (A : K) (a root : ℕ) {initial colors : List ℕ}
    {left right : List Morse.Event}
    (lp : Morse.Cable.Program initial left colors)
    (rp : Morse.Cable.Program initial right colors)
    (position size : ℕ) (framing : ℤ) (count : ℕ) :
    cableColumns A a root lp rp position size framing count=
      (List.range count).map (column A a root lp rp position size framing) := rfl

/-- Scaling the contraction weight scales the native bilinear pairing. -/
theorem diagonal_weight_scale (w : List ℕ → K) (scalar : K)
    (l r : List ℕ →₀ K) :
    diagonal (fun state => w state*scalar) l r=scalar*diagonal w l r := by
  have he : diagonal (fun state => w state*scalar)=scalar • diagonal w := by
    apply Finsupp.lhom_ext
    intro x a
    apply Finsupp.lhom_ext
    intro y b
    simp only [diagonal_single,LinearMap.smul_apply,smul_eq_mul]
    split <;> ring
  simpa only [LinearMap.smul_apply,smul_eq_mul] using
    congrArg (fun f => f l r) he

/-- The recorded integer is an ordinary full-twist factor on the native
blackboard evaluation. It is independent of the encircling power. -/
theorem column_framing (A : Kˣ) (a root : ℕ) {initial colors : List ℕ}
    {left right : List Morse.Event}
    (lp : Morse.Cable.Program initial left colors)
    (rp : Morse.Cable.Program initial right colors)
    (position size : ℕ) (framing : ℤ) (j : ℕ) :
    column (A:K) a root lp rp position size framing j=
      Framing.factor A framing * column (A:K) a root lp rp position size 0 j := by
  unfold column
  have h := diagonal_weight_scale
    (fun state => (nativeScalars (A:K) a root).norm colors state position size *
      (nativeScalars (A:K) a root).eigen
        (blockChannel nativeGeometry colors state position size)^j)
    (Framing.factor A framing)
    (FuseLocal.fuseLocal 0 colors position size FuseLocal.integerCandidates (Engine.recouple (A:K))
      (Morse.Cable.run (A:K) lp (Finsupp.single [root] 1)))
    (FuseLocal.fuseLocal 0 colors position size FuseLocal.integerCandidates (Engine.recouple (A:K))
      (Morse.Cable.run (A:K) rp (Finsupp.single [root] 1)))
  simpa only [nativeScalars,Framing.factor,zpow_zero,mul_one] using h

/-- Accepted checked output retains the exact public input that produced it. -/
structure Input.Produced (I : Input) where
  compiledJob : Certificate.Job ℕ
  compiled : I.compile=some compiledJob
  output : compiledJob.Produced

def Input.produce (I : Input) : Option I.Produced :=
  match h : I.compile with
  | none => none
  | some J =>
    match J.run with
    | none => none
    | some P => some ⟨J,h,P⟩

private theorem transported_rows {J J' : Certificate.Job ℕ} (h : J=J')
    (P : J.Produced) : (h ▸ P : J'.Produced).rows=P.rows := by
  cases h
  rfl

namespace Input.Produced
variable {I : Input} (P : I.Produced)

/-- The pieces are recovered from the SAME accepted source compilation. -/
def pieces : Morse.Cable.Pieces [I.a,I.a] I.events :=
  (I.compile_source P.compiledJob P.compiled).choose

theorem pieces_compiled :
    Morse.Cable.compilePieces [I.a,I.a] I.events=some P.pieces :=
  (I.compile_source P.compiledJob P.compiled).choose_spec.1

theorem job_eq : P.compiledJob=
    job I.a (cableDiagram P.pieces I.root I.framing I.count) I.table I.arithmetic :=
  (I.compile_source P.compiledJob P.compiled).choose_spec.2

/-- Interpret the literal descended polynomial row in the formal coefficient
field used by the native proof. -/
def rowValue (row : List ProductionPolynomial.Term) : FormalField :=
  (ProductionPolynomial.realize Formal.A Formal.x row).eval
    (-(((Formal.A^(2:ℤ)*Formal.v^(4:ℤ):FormalFieldˣ):FormalField)+
      (((Formal.A^(2:ℤ)*Formal.v^(4:ℤ))⁻¹:FormalFieldˣ):FormalField)))

/-- Entire output family bound to its original compiled diagram, including
its original color, root, marked block, framing and number of columns. -/
theorem rows_native : P.output.rows.map rowValue=
    (List.range I.count).map (column (Formal.A:FormalField) I.a I.root
      P.pieces.left P.pieces.right P.pieces.split.position P.pieces.split.count I.framing) := by
  have h := produced_compiled_cable P.pieces I.root I.framing I.count I.table I.arithmetic
    (P.job_eq ▸ P.output)
  rw [transported_rows] at h
  exact h

theorem rows_length : P.output.rows.length=I.count := by
  have h := congrArg List.length P.rows_native
  simpa using h

/-- No default row or truncated list is used: the requested column exists. -/
def row (j : Fin I.count) : List ProductionPolynomial.Term :=
  P.output.rows[j.val]'(by rw [P.rows_length]; exact j.isLt)

/-- Every original output row is its jth native TL/6j encircling column.
No per-column equality, trace, or support certificate is an input. -/
theorem row_native (j : Fin I.count) :
    rowValue (P.row j)=column (Formal.A:FormalField) I.a I.root
      P.pieces.left P.pieces.right P.pieces.split.position P.pieces.split.count I.framing j.val := by
  have h := congrArg (fun xs : List FormalField => xs[j.val]?) P.rows_native
  have hj : j.val<P.output.rows.length := by rw [P.rows_length]; exact j.isLt
  simpa [List.getElem?_eq_getElem,hj,j.isLt,row] using h

/-- Full row binding with the source framing factor exposed. -/
theorem row_blackboard (j : Fin I.count) :
    rowValue (P.row j)=Framing.factor Formal.A I.framing *
      column (Formal.A:FormalField) I.a I.root P.pieces.left P.pieces.right
        P.pieces.split.position P.pieces.split.count 0 j.val := by
  rw [P.row_native,column_framing]

/-- With the runtime's reference-minus-projection integer, the accepted
row is the reference-framed native diagram column. -/
theorem row_reference (j : Fin I.count) (projected reference : ℤ)
    (h : I.framing=reference-projected) :
    rowValue (P.row j)=Framing.factor Formal.A (reference-projected) *
      column (Formal.A:FormalField) I.a I.root P.pieces.left P.pieces.right
        P.pieces.split.position P.pieces.split.count 0 j.val := by
  rw [P.row_blackboard,h]

end Input.Produced
end
end JonesRec.SkeinUV.Producer.Native
#print axioms JonesRec.SkeinUV.Producer.Native.Input.Produced.rows_native
#print axioms JonesRec.SkeinUV.Producer.Native.Input.Produced.row_native

#print axioms JonesRec.SkeinUV.Producer.Native.Input.Produced.row_reference
