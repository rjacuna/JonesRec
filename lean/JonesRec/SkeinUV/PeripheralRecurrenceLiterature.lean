import JonesRec.SkeinUV.PeripheralAnnihilation
import JonesRec.SkeinUV.JonesConvention

/-! Adopted peripheral-to-Jones theorem, previously missing from the interface.

Lê, The Colored Jones Polynomial and the A-Polynomial of Knots,
math/0407521v4, §4.4, Proposition 4.3: P ⊆ O ⊆ A_K.
https://arxiv.org/html/math/0407521v4#S4.SS4
Section 4.5 also transports the inclusion to the localized peripheral ideal.
The proof is attributed there to Garoufalidis and Frohman--Gelca--Lofaro.

`GeometricKnot` denotes the actual framed knot exterior with its normalized
peripheral action, chosen meridian/longitude, and Jones sequence. `Literature`
is the explicitly adopted theorem IN THAT interpretation, not an axiom about
arbitrary matrices or arbitrary sequences. When using a localized skein model,
its geometric interpretation includes faithful coefficient extension (the
adopted two-bridge basis theorem); the statement below is for finite Laurent
operators and concludes the original all-index recurrence, not evaluation of
arbitrary rational functions at poles.

The caller supplies the geometric interpretation once. The matrix certificate
needs no additional pairing-equality or annihilation hypothesis. The existing
JonesConvention engine theorem fixes the Jones/framing convention; it is not
replaced by a new normalization assumption here. E is the forward shift,
Q J(n)=q^n J(n), and E Q=q Q E.
-/
namespace JonesRec.SkeinUV.PeripheralRecurrence
open PeripheralAnnihilation AnnihilationCertificate
noncomputable section
universe u
variable {F K : Type*} [Field F] [Field K]

/-- The stored normal-ordered Laurent operator acts on the Jones sequence.
The integer index allows the usual odd extension of the colored Jones
sequence. A caller may use a shifted sequence to record its color origin. -/
def sequenceAction (q : Kˣ) (terms : List Term) (J : ℤ → K) (n : ℤ) : K :=
  (terms.map fun term => (term.coefficient:K) *
    (q:K)^(term.qPower+n*term.indexPower) * J (n+term.shift)).sum

/-- An interpreted geometric action, before selecting matrix coordinates.
The units t,m use the same normalization as PeripheralAnnihilation. -/
structure GeometricKnot (F K : Type*) [Field F] [Field K] where
  Skein : Type u
  [addCommGroup : AddCommGroup Skein]
  [module : Module F Skein]
  t : Fˣ
  m : Fˣ
  q : Kˣ
  empty : Skein
  forward : Skein → Skein
  jones : ℤ → K

attribute [instance] GeometricKnot.addCommGroup GeometricKnot.module

namespace GeometricKnot

def orbit (G : GeometricKnot F K) : ℕ → G.Skein
  | 0 => G.empty
  | k+1 => G.forward (G.orbit k)

/-- Grouping by E-degree is purely a finite presentation of the same
Laurent operator. The order bound in the literature interface prevents
silently discarding any term. -/
def peripheralAction (G : GeometricKnot F K) (terms : List Term) (order : ℕ) : G.Skein :=
  ∑ k : Fin (order+1), coefficients G.t G.m terms order k • G.orbit k.val

/-- Explicitly adopted Lê §4.4 Proposition 4.3 in the genuine geometric
model, with the faithful-localization interpretation described above.
This is literature input, not a new per-operator proof obligation. -/
structure Literature (G : GeometricKnot F K) : Prop where
  peripheral_in_recurrence : ∀ (terms : List Term) (order : ℕ),
    (∀ term∈terms, term.shift≤order) →
    G.peripheralAction terms order=0 →
    ∀ n : ℤ, sequenceAction G.q terms G.jones n=0

/-- The peripheral matrices represent the given geometric action. Neither
field mentions the stored operator or its desired zero residual. -/
structure Coordinates (G : GeometricKnot F K) {rank : ℕ}
    (σ : F →+* F) (D : Matrix (Fin rank) (Fin rank) F) (v : Fin rank → F) where
  realize : (Fin rank → F) →ₗ[F] G.Skein
  empty : realize v=G.empty
  forward : ∀ w, realize (AnnihilationCertificate.advance σ D w)=G.forward (realize w)

namespace Coordinates
variable {G : GeometricKnot F K} {rank : ℕ} {σ : F →+* F}
  {D : Matrix (Fin rank) (Fin rank) F} {v : Fin rank → F}

theorem orbit_eq (C : Coordinates G σ D v) (k : ℕ) :
    C.realize (AnnihilationCertificate.orbit σ D v k)=G.orbit k := by
  induction k with
  | zero => exact C.empty
  | succ k ih =>
    change C.realize (AnnihilationCertificate.advance σ D
      (AnnihilationCertificate.orbit σ D v k))=G.forward (G.orbit k)
    rw [C.forward,ih]

/-- Intertwining extends through the entire finite operator, not only its
individual generators. -/
theorem action_eq (C : Coordinates G σ D v) (terms : List Term) (order : ℕ) :
    C.realize (∑ k : Fin (order+1), coefficients G.t G.m terms order k •
      AnnihilationCertificate.orbit σ D v k.val)=G.peripheralAction terms order := by
  simp only [map_sum,map_smul,C.orbit_eq,peripheralAction]

/-- Empty-skein certificate → the adopted peripheral-ideal theorem →
all-index Jones recurrence. No pairing identity is requested per operator. -/
theorem certified_jones [DecidableEq F] (C : Coordinates G σ D v)
    (L : Literature G) (terms : List Term) (order : ℕ)
    (bounds : ∀ term∈terms, term.shift≤order)
    (witness : Witness F rank order)
    (accepted : check σ D v (coefficients G.t G.m terms order) witness=true) :
    ∀ n : ℤ, sequenceAction G.q terms G.jones n=0 := by
  apply L.peripheral_in_recurrence terms order bounds
  rw [←C.action_eq terms order]
  have h := (check_sound σ D v _ witness accepted).2
  rw [h,map_zero]

end Coordinates
end GeometricKnot
end
end JonesRec.SkeinUV.PeripheralRecurrence
#print axioms JonesRec.SkeinUV.PeripheralRecurrence.GeometricKnot.Coordinates.certified_jones
