import JonesRec.Ore.Check.Ann.A811StoredSourceAction
import JonesRec.Holonomic.ActualMomentSource811
import JonesRec.Holonomic.LowerSelectedFormalRelations811
import JonesRec.Holonomic.VerifiedSourceRelations811
import JonesRec.Holonomic.ProjectedCertificate811

/-!
# UNVERIFIED draft: unchanged raw Ahat annihilates the actual 8_11 Jones sequence

This file is deliberately outside the `JonesRec` library and its verified
umbrella. The user requested a final theorem with named `sorry` leaves so that
Lean can check the assembly before the remaining certificates are available.
It is not an annihilation proof or a release checkpoint.

The target is exactly `A811StoredOperator.action formalQ braidSequence n = 0`
for every natural source index n, where braidSequence n is J(n+1). The stored
order-thirteen operator and all its original coefficients remain unchanged;
Q acts by q^n and E sends n to n+1. No content polynomial is divided out.

The state is the actual five-block source [1068,174,55,11,11], not a freely
chosen solution of a recurrence. All finite ranges and genuine endpoint and
born3 sources are kept in its definition. The 1068 block uses the solver's
six scalar moment weights followed by twelve frame and twelve future-pole
moments. The two row profiles are still parameters until the retained literal
tables are exported. This defines the planned actual source presentation; it
is not yet a completed characteristic-zero source certificate.

Eight named holes remain in the primary projected interface: coefficient
data, actual functional pullbacks, independent source relations, exact
invariant-row closure, the literal raw readout, target inclusion, initial
invariants, and the finite prefix. The full transport interface below is
legacy compatibility, not a required 1319-by-1319 construction. In particular, no hole directly asserts the final all-index target,
and no separately guessed recurrence for Ahat J is assumed. The source
relations must come from actual local primitives and finite-sum faces; using
the desired Ahat J = 0 as a source relation would be circular.

The finite invariant rank and the safe starting index are not yet known.
Typing this interface does not establish that a certificate of this form has
been found. The matrix induction and final theorem assembly below contain no
`sorry`; the concrete final theorem still depends on `sorryAx` through those
eight unresolved leaves. The conditional assembly is audited separately.
-/

namespace JonesRec.ProofDrafts.A811Final

open JonesRec.Holonomic JonesRec.Ore.Check.Ann
open scoped BigOperators Matrix

noncomputable section

abbrev Scalar := RatFunc ℚ
abbrev SourceIndex := Fin 1319

abbrev v : Scalar := A811StoredBraidAction.formalV

/-- Coefficient data only: no vanishing or annihilation proposition is stored
in this structure. The two source profiles must be the retained original
frame/future profiles. `relations` must encode independently proved local
finite-source identities, rather than the target being certified. -/
structure CertificateData where
  frameRows : ℕ → Matrix (Fin 12) (Fin 174) Scalar
  futureRows : ℕ → Matrix (Fin 12) (Fin 174) Scalar
  firstIndex : ℕ
  invariantCount : ℕ
  targetInvariant : Fin invariantCount
  relationCount : ℕ
  sourceStep : ℕ → Matrix SourceIndex SourceIndex Scalar
  invariantRows : ℕ → Matrix (Fin invariantCount) SourceIndex Scalar
  relations : ℕ → Matrix (Fin relationCount) SourceIndex Scalar
  invariantStep : ℕ → Matrix (Fin invariantCount) (Fin invariantCount) Scalar
  relationCombination : ℕ → Matrix (Fin invariantCount) (Fin relationCount) Scalar

/-- The 1044 scalar moments are six blocks of 174 in original order:
1, (Z-p)^-1, (Z-s)^-1, (Z-s)^-2, (Z-u)^-1, Z^-1. -/
def mainShape (n k3 : ℕ) : Fin 6 → Scalar :=
  let N := v^n
  let Z := (v^k3)^2
  let p := 1/(v^4*N^2)
  let s := 1/v^2
  let u : Scalar := 1/2
  ![1,1/(Z-p),1/(Z-s),1/(Z-s)^2,1/(Z-u),1/Z]

def mainScalarMoments1044 (n : ℕ) (r : Fin 1044) : Scalar :=
  let ij : Fin 6 × Fin 174 := finProdFinEquiv.symm r
  ∑ k3 ∈ Finset.range (n+1),
    mainShape n k3 ij.1 * ThirdCoupledSource811.actualCoupled174 v n k3 ij.2

def mainFrameMoments12 (c : CertificateData) (n : ℕ) (r : Fin 12) : Scalar :=
  ∑ k3 ∈ Finset.range (n+1),
    dotProduct (c.frameRows n r) (ThirdCoupledSource811.actualCoupled174 v n k3) /
      ((v^k3)^2-(1/2 : Scalar))^2

def mainFutureMoments12 (c : CertificateData) (n : ℕ) (r : Fin 12) : Scalar :=
  ∑ k3 ∈ Finset.range (n+1),
    dotProduct (c.futureRows n r) (ThirdCoupledSource811.actualCoupled174 v n k3) /
      ((v^k3)^2-v^2*(v^n)^2)

def actualMain1068 (c : CertificateData) (n : ℕ) : Fin 1068 → Scalar :=
  Fin.append (mainScalarMoments1044 n)
    (Fin.append (mainFrameMoments12 c n) (mainFutureMoments12 c n))

/-- The retained born3 moments use the real finite k2 box, including the
created affine15 child in its eleven-state source. -/
def bornShape (n k2 : ℕ) : Fin 5 → Scalar :=
  let N := v^n
  let Y := (v^k2)^2
  let p := 1/(v^4*N^2)
  let s := 1/v^2
  ![1,Y,1/(Y-p),1/(Y-s),1/(Y-s)^2]

def actualBornMoments55 (n : ℕ) (r : Fin 55) : Scalar :=
  let ij : Fin 5 × Fin 11 := finProdFinEquiv.symm r
  ∑ k2 ∈ Finset.range (n+1),
    bornShape n k2 ij.1 * ThirdEndpointSource811.born3Source v n k2 ij.2

/-- Genuine source blocks in the exact original augmented order. -/
def actualSource1319 (c : CertificateData) (n : ℕ) : SourceIndex → Scalar :=
  Fin.append (actualMain1068 c n)
    (Fin.append (ThirdCoupledSource811.actualCoupled174 v n 0)
      (Fin.append (actualBornMoments55 n)
        (Fin.append (ThirdEndpointSource811.born3Source v n 0)
          (ThirdEndpointSource811.born3Source v n n))))

/-- The draft source is definitionally the independently checked actual
moment-source layout; no certificate proof or admitted data is used here. -/
theorem actual_source_layout (c : CertificateData) (n : ℕ) :
    actualSource1319 c n =
      ActualMomentSource811.source1319 c.frameRows c.futureRows n := rfl

/-- Twenty-eight concrete independent source relations already discharged.
This proves a subset of the eventual certificate's source relations; the
complete relation matrix and its target closure still remain open. -/
theorem actual_lower_source_relations (c : CertificateData) (n : ℕ) :
    ActualMomentSource811.lowerRelations28 n *ᵥ actualSource1319 c n = 0 := by
  rw [actual_source_layout]
  exact ActualMomentSource811.actual_lower_relations c.frameRows c.futureRows n

/-- Fourteen further concrete lower-source rows follow from the equal
finite-box swap, independently of transport or the proposed raw target. -/
theorem actual_lower_symmetry_relations (c : CertificateData) (n : ℕ) :
    (LowerSelectedFormalRelations811.symmetryRow : Matrix (Fin 14) SourceIndex Scalar)
      *ᵥ actualSource1319 c n=0 := by
  rw [actual_source_layout]
  exact LowerSelectedFormalRelations811.actual_symmetry_relations c.frameRows c.futureRows n

/-- The current independently proved45-row source matrix, retaining both
genuine born endpoints, is available without admitted dependencies. -/
theorem actual_verified_source_relations (c : CertificateData) (n : ℕ) :
    VerifiedSourceRelations811.relations45 n *ᵥ actualSource1319 c n=0 := by
  rw [actual_source_layout]
  exact VerifiedSourceRelations811.actual_source_relations45 c.frameRows c.futureRows n

/-- The physical readout is fixed by construction, independent of any
unfinished coefficient table, recurrence or zero assertion. -/
theorem actual_source_physical (c : CertificateData) (n : ℕ) :
    actualSource1319 c n 0 =
      ∑ k3 ∈ Finset.range (n+1),
        ThirdCoupledSource811.actualCoupled174 v n k3 0 := by
  change mainScalarMoments1044 n 0 = _
  change (∑ k3 ∈ Finset.range (n+1),
    (1 : Scalar) * ThirdCoupledSource811.actualCoupled174 v n k3 0) = _
  simp only [one_mul]

/-- Ordered products of the actual source color matrices. This is computed
from certificate data and never reconstructed from sampled target zeros. -/
def shiftProduct (c : CertificateData) (n : ℕ) :
    ℕ → Matrix SourceIndex SourceIndex Scalar
  | 0 => 1
  | d+1 => c.sourceStep (n+d) * shiftProduct c n d

/-- The literal unchanged raw target row expressed in one color's source.
Each of the fourteen original coefficients multiplies the corresponding
physical row of the ordered source transport product. -/
def rawTargetRow (c : CertificateData) (n : ℕ) (j : SourceIndex) : Scalar :=
  ∑ i : Fin 14,
    A811StoredOperator.clearedCoefficient (v^2) ((v^n)^2) i *
      shiftProduct c n i.val 0 j

def SourceTransport (c : CertificateData) : Prop :=
  ∀ n, c.firstIndex ≤ n →
    actualSource1319 c (n+1) = c.sourceStep n *ᵥ actualSource1319 c n

def SourceRelations (c : CertificateData) : Prop :=
  ∀ n, c.firstIndex ≤ n → c.relations n *ᵥ actualSource1319 c n = 0

def RowClosure (c : CertificateData) : Prop :=
  ∀ n, c.firstIndex ≤ n →
    c.invariantRows (n+1) * c.sourceStep n =
      c.invariantStep n * c.invariantRows n + c.relationCombination n * c.relations n

def TargetInclusion (c : CertificateData) : Prop :=
  ∀ n, c.firstIndex ≤ n →
    c.invariantRows n c.targetInvariant = rawTargetRow c n

def InitialInvariants (c : CertificateData) : Prop :=
  c.invariantRows c.firstIndex *ᵥ actualSource1319 c c.firstIndex = 0

def PrefixChecks (c : CertificateData) : Prop :=
  ∀ n, n < c.firstIndex → A811StoredSourceAction.finiteClearedAction v n = 0

/-! The following assembly lemmas are proved with no admitted leaves. -/

theorem source_shift_product (c : CertificateData) (hstep : SourceTransport c)
    (n : ℕ) (hn : c.firstIndex ≤ n) (d : ℕ) :
    actualSource1319 c (n+d) = shiftProduct c n d *ᵥ actualSource1319 c n := by
  induction d with
  | zero => simp [shiftProduct]
  | succ d ih =>
      have hd : c.firstIndex ≤ n+d := by omega
      calc
        actualSource1319 c (n+(d+1)) =
            c.sourceStep (n+d) *ᵥ actualSource1319 c (n+d) := by
              simpa only [Nat.add_assoc] using hstep (n+d) hd
        _ = (c.sourceStep (n+d) * shiftProduct c n d) *ᵥ actualSource1319 c n := by
              rw [ih, Matrix.mulVec_mulVec]
        _ = shiftProduct c n (d+1) *ᵥ actualSource1319 c n := rfl

theorem finite_action_raw_row (c : CertificateData) (hstep : SourceTransport c)
    (n : ℕ) (hn : c.firstIndex ≤ n) :
    A811StoredSourceAction.finiteClearedAction v n =
      dotProduct (rawTargetRow c n) (actualSource1319 c n) := by
  classical
  unfold A811StoredSourceAction.finiteClearedAction
  simp_rw [← actual_source_physical c,
    source_shift_product c hstep n hn, Matrix.mulVec_apply_eq_sum]
  unfold rawTargetRow dotProduct
  simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
  exact Finset.sum_comm

/-- Ordinary simultaneous induction transports the whole invariant vector.
The actual finite-source relations cancel the extra rows in the exact
coefficient closure. Strong induction is unnecessary for this certificate
format. -/
theorem invariant_zero (c : CertificateData)
    (hstep : SourceTransport c) (hrelations : SourceRelations c)
    (hclosure : RowClosure c) (hinitial : InitialInvariants c)
    (n : ℕ) (hn : c.firstIndex ≤ n) :
    c.invariantRows n *ᵥ actualSource1319 c n = 0 := by
  have htail : ∀ t : ℕ,
      c.invariantRows (c.firstIndex+t) *ᵥ actualSource1319 c (c.firstIndex+t) = 0 := by
    intro t
    induction t with
    | zero => simpa only [InitialInvariants, Nat.add_zero] using hinitial
    | succ t ih =>
        have ht : c.firstIndex ≤ c.firstIndex+t := by omega
        calc
          c.invariantRows (c.firstIndex+(t+1)) *ᵥ
              actualSource1319 c (c.firstIndex+(t+1)) =
              (c.invariantRows (c.firstIndex+t+1) * c.sourceStep (c.firstIndex+t)) *ᵥ
                actualSource1319 c (c.firstIndex+t) := by
                  rw [show c.firstIndex+(t+1) = c.firstIndex+t+1 by omega,
                    hstep (c.firstIndex+t) ht, Matrix.mulVec_mulVec]
          _ = (c.invariantStep (c.firstIndex+t) * c.invariantRows (c.firstIndex+t) +
                c.relationCombination (c.firstIndex+t) * c.relations (c.firstIndex+t)) *ᵥ
                  actualSource1319 c (c.firstIndex+t) := by
                    rw [hclosure (c.firstIndex+t) ht]
          _ = 0 := by
                rw [Matrix.add_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
                  ih, hrelations (c.firstIndex+t) ht]
                simp only [Matrix.mulVec_zero, add_zero]
  have heq : c.firstIndex+(n-c.firstIndex) = n := by omega
  simpa only [heq] using htail (n-c.firstIndex)

/-- Fully proved conditional assembly. Every hypothesis concerns independent
source geometry, literal coefficient identities or explicitly finite checks.
There is no all-index Ann hypothesis and no target residual recurrence. -/
theorem assemble_ann_all (c : CertificateData)
    (hstep : SourceTransport c) (hrelations : SourceRelations c)
    (hclosure : RowClosure c) (htarget : TargetInclusion c)
    (hinitial : InitialInvariants c) (hprefix : PrefixChecks c) :
    ∀ n : ℕ, A811StoredOperator.action A811StoredBraidAction.formalQ
      A811StoredBraidAction.braidSequence n = 0 := by
  intro n
  apply (A811StoredSourceAction.braid_action_zero_iff n).mpr
  by_cases hn : c.firstIndex ≤ n
  · rw [finite_action_raw_row c hstep n hn, ← htarget n hn]
    exact congrFun (invariant_zero c hstep hrelations hclosure hinitial n hn) c.targetInvariant
  · exact hprefix n (by omega)

/-- The full reference certificate embeds in the smaller projected interface.
Future certificates can instead supply selected pullbacks directly, without
constructing `sourceStep`. This definition contains coefficient data only. -/
def projectedData (c : CertificateData) : ProjectedCertificate811.Data where
  frameRows := c.frameRows
  futureRows := c.futureRows
  firstIndex := c.firstIndex
  invariantCount := c.invariantCount
  relationCount := c.relationCount
  targetInvariant := c.targetInvariant
  invariantRows := c.invariantRows
  pullbackRows := fun n => c.invariantRows (n+1) * c.sourceStep n
  relations := c.relations
  invariantStep := c.invariantStep
  relationCombination := c.relationCombination
  targetRow := rawTargetRow c

/-- Compatibility check: the projected assembly proves exactly the same raw
all-index conclusion from the reference certificate's independent obligations.
No extra assumption or admitted leaf is introduced. -/
theorem projected_assemble_ann_all (c : CertificateData)
    (hstep : SourceTransport c) (hrelations : SourceRelations c)
    (hclosure : RowClosure c) (htarget : TargetInclusion c)
    (hinitial : InitialInvariants c) (hprefix : PrefixChecks c) :
    ∀ n : ℕ, A811StoredOperator.action A811StoredBraidAction.formalQ
      A811StoredBraidAction.braidSequence n = 0 := by
  apply ProjectedCertificate811.assemble_ann_all (projectedData c)
  · intro n hn
    change c.invariantRows (n+1) *ᵥ actualSource1319 c (n+1) =
      (c.invariantRows (n+1) * c.sourceStep n) *ᵥ actualSource1319 c n
    rw [hstep n hn, Matrix.mulVec_mulVec]
  · exact hclosure
  · exact hrelations
  · exact finite_action_raw_row c hstep
  · exact htarget
  · exact hinitial
  · exact hprefix

/-! Primary unfinished projected certificate. Eight named holes expose all
remaining obligations. The legacy full transport above is optional; it is
not required to construct this certificate. None of these leaves may be
discharged by assuming the target annihilation assertion. -/

/-- MISSING DATA: retained literal profiles, selected pullback and invariant
rows, independent relation rows, and the unchanged raw target row. -/
def draftCertificate : ProjectedCertificate811.Data := by
  sorry

/-- MISSING SOURCE PROOF: derive the selected functional pullbacks from
actual channels and finite sums, retaining every genuine boundary and guard. -/
theorem missing_actual_pullback :
    ProjectedCertificate811.ActualPullback draftCertificate := by
  sorry

/-- MISSING SOURCE PROOF: derive each selected relation independently from
actual local primitives, finite faces and pointwise source constraints. -/
theorem missing_source_relations :
    ProjectedCertificate811.ActualRelations draftCertificate := by
  sorry

/-- MISSING COEFFICIENT PROOF: exact generic closure modulo independently
proved relations; diagnostic modular ranks do not discharge this obligation. -/
theorem missing_row_closure :
    ProjectedCertificate811.CoefficientClosure draftCertificate := by
  sorry

/-- MISSING READOUT PROOF: bind all fourteen original coefficients and their
actual shifted physical sums. ProjectedHorner811 supplies a proved assembly
route, but its concrete selected pullbacks still need to be supplied. -/
theorem missing_raw_readout :
    ProjectedCertificate811.RawReadout draftCertificate := by
  sorry

/-- MISSING COEFFICIENT PROOF: the invariant family contains precisely the
unchanged raw target; no divided content or replacement operator is allowed. -/
theorem missing_target_inclusion :
    ProjectedCertificate811.TargetInclusion draftCertificate := by
  sorry

/-- MISSING FINITE CHECK: evaluate the actual starting source and every
invariant row exactly; sampled modular zeros are insufficient. -/
theorem missing_initial_invariants :
    ProjectedCertificate811.InitialInvariants draftCertificate := by
  sorry

/-- MISSING FINITE CHECK: every natural index below the chosen starting
index, including zero and indices excluded by a coefficient chart. -/
theorem missing_prefix_checks :
    ProjectedCertificate811.PrefixChecks draftCertificate := by
  sorry

/-- UNVERIFIED final theorem. The proof body assembles the projected
certificate, but all eight admitted dependencies above remain explicit.
This draft must not be imported by the verified umbrella. -/
theorem raw_ahat_ann_all :
    ∀ n : ℕ, A811StoredOperator.action A811StoredBraidAction.formalQ
      A811StoredBraidAction.braidSequence n = 0 := by
  exact ProjectedCertificate811.assemble_ann_all draftCertificate
    missing_actual_pullback missing_row_closure missing_source_relations
    missing_raw_readout missing_target_inclusion missing_initial_invariants
    missing_prefix_checks

/-! Audit: the conditional assembly and physical binding must use only
standard axioms. The concrete draft must honestly report `sorryAx`. -/
#print axioms actual_source_physical
#print axioms actual_source_layout
#print axioms actual_lower_source_relations
#print axioms actual_lower_symmetry_relations
#print axioms actual_verified_source_relations
#print axioms source_shift_product
#print axioms finite_action_raw_row
#print axioms invariant_zero
#print axioms assemble_ann_all
#print axioms projected_assemble_ann_all
#print axioms raw_ahat_ann_all

end
end JonesRec.ProofDrafts.A811Final
