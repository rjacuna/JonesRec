import JonesRec.SkeinUV.Instances.TrefoilEmpty
import JonesRec.SkeinUV.PeripheralRecurrenceLiterature

/-! The concrete empty-skein certificate followed by the adopted Lê
peripheral-to-recurrence theorem. The only inputs identify the actual knot
and its geometric peripheral representation with the already checked matrix
coordinates, and adopt the scoped literature theorem for that interpretation.
No new operator, residual or pairing-equality proof is supplied. -/
namespace JonesRec.SkeinUV.Instances.TrefoilEmpty.Generic
open GenericPeripheralField PeripheralRecurrence
open PeripheralRecurrence.GeometricKnot
noncomputable section

/-- Stored trefoil operator revision 335 annihilates the geometrically
identified Jones sequence, by the checked empty action and Lê Prop. 4.3.
The sequence includes the framing, handedness and index origin of G. -/
theorem stored_A_jones {K : Type*} [Field K]
    (G : GeometricKnot Values K) (ht : G.t=t) (hm : G.m=m)
    (C : Coordinates G sigma (actionMatrix t m)
      (PeripheralAnnihilation.empty 2 (by decide)))
    (L : Literature G) :
    ∀ n : ℤ, sequenceAction G.q storedTerms G.jones n=0 := by
  letI : DecidableEq Values := Classical.decEq _
  apply C.certified_jones L storedTerms 2 stored_order (witness t m)
  simpa only [ht,hm,coeff] using verified

end
end JonesRec.SkeinUV.Instances.TrefoilEmpty.Generic
#print axioms JonesRec.SkeinUV.Instances.TrefoilEmpty.Generic.stored_A_jones
