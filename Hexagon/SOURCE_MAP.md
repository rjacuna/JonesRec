# Mathematical source map

The notes use the final mathematical statements below. Function names retain their repository spelling; in the notes, the basis generator denoted internally by `y` is γ. `E` is the shift and `Q` is the index multiplier.

The map records statements and interfaces, not a claim that each Python execution is checked by the Lean kernel. The generic algebraic conclusions are theorems; the geometric literature inputs and the hypotheses of each application remain explicit.

## 01 — Temperley--Lieb models

- [lean/JonesRec/TL/Cat.lean](../lean/JonesRec/TL/Cat.lean)
- [lean/JonesRec/TL/Complete.lean](../lean/JonesRec/TL/Complete.lean)
- [lean/JonesRec/TL/Complete/Ev.lean](../lean/JonesRec/TL/Complete/Ev.lean)
- [lean/JonesRec/TL/Fun.lean](../lean/JonesRec/TL/Fun.lean)
- [lean/JonesRec/TL/Faithful.lean](../lean/JonesRec/TL/Faithful.lean)

Principal declarations: `matchCat_initial`, `tensorIso`, `tensor_eval_eq_iff`.

## 02 — Fusion and six-j

- [lean/JonesRec/TL/Theta.lean](../lean/JonesRec/TL/Theta.lean)
- [lean/JonesRec/TL/Bubble.lean](../lean/JonesRec/TL/Bubble.lean)
- [lean/JonesRec/TL/Fusion.lean](../lean/JonesRec/TL/Fusion.lean)
- [lean/JonesRec/TL/TetMain.lean](../lean/JonesRec/TL/TetMain.lean)
- [lean/JonesRec/TL/HalfTwist.lean](../lean/JonesRec/TL/HalfTwist.lean)
- [lean/JonesRec/TL/TreeChange.lean](../lean/JonesRec/TL/TreeChange.lean)
- [lean/JonesRec/Engine/SixJFacts.lean](../lean/JonesRec/Engine/SixJFacts.lean)
- [lean/JonesRec/Engine/RowRecurrence.lean](../lean/JonesRec/Engine/RowRecurrence.lean)
- [lean/JonesRec/QSeries/RacahNewtonGeneric.lean](../lean/JonesRec/QSeries/RacahNewtonGeneric.lean)
- [skein/recoupling.py](../skein/recoupling.py)

Principal declarations: `theta_eq`, `tetNet_eq`.

## 03 — Plat evaluation

- [lean/JonesRec/Engine/Plat/Data.lean](../lean/JonesRec/Engine/Plat/Data.lean)
- [lean/JonesRec/Engine/Plat/Algorithm.lean](../lean/JonesRec/Engine/Plat/Algorithm.lean)
- [lean/JonesRec/TL/KLJonesP.lean](../lean/JonesRec/TL/KLJonesP.lean)
- [lean/JonesRec/TL/KLJonesIndep.lean](../lean/JonesRec/TL/KLJonesIndep.lean)
- [lean/JonesRec/Recon/Plat/Integrality.lean](../lean/JonesRec/Recon/Plat/Integrality.lean)
- [lean/JonesRec/Recon/Plat/QVariable.lean](../lean/JonesRec/Recon/Plat/QVariable.lean)
- [skein/modjones.py](../skein/modjones.py)

Principal declarations: `jonesP_eq_klJonesP_any`, `jonesPolyP_exponent_dvd_four`.

## 04 — Exact reconstruction

- [lean/JonesRec/Recon/LaurentInterp.lean](../lean/JonesRec/Recon/LaurentInterp.lean)
- [lean/JonesRec/Recon/CRT.lean](../lean/JonesRec/Recon/CRT.lean)
- [lean/JonesRec/Recon/Wang.lean](../lean/JonesRec/Recon/Wang.lean)
- [lean/JonesRec/Recon/SharpSoundP.lean](../lean/JonesRec/Recon/SharpSoundP.lean)
- [lean/JonesRec/Recon/CoeffLinP.lean](../lean/JonesRec/Recon/CoeffLinP.lean)
- [aj/qhsolve.py](../aj/qhsolve.py)
- [aj/pmbasis.py](../aj/pmbasis.py)
- [aj/crt_pm.py](../aj/crt_pm.py)

## 05 — Ore ideals and rank

- [lean/JonesRec/Ore/Skew.lean](../lean/JonesRec/Ore/Skew.lean)
- [lean/JonesRec/Ore/Ann.lean](../lean/JonesRec/Ore/Ann.lean)
- [lean/JonesRec/Ore/Germ.lean](../lean/JonesRec/Ore/Germ.lean)
- [lean/JonesRec/Ore/Minimal.lean](../lean/JonesRec/Ore/Minimal.lean)

Principal declarations: `ann_eq_span`, `rightDvd_of_minimal`.

## 06 — Jones and cyclotomic holonomicity

- [lean/JonesRec/Holonomic/JonesHolonomicity.lean](../lean/JonesRec/Holonomic/JonesHolonomicity.lean)
- [lean/JonesRec/Holonomic/CyclotomicHolonomicity.lean](../lean/JonesRec/Holonomic/CyclotomicHolonomicity.lean)
- [lean/JonesRec/Holonomic/MixedRecipeRecurrence.lean](../lean/JonesRec/Holonomic/MixedRecipeRecurrence.lean)
- [lean/JonesRec/Holonomic/FiniteSummation.lean](../lean/JonesRec/Holonomic/FiniteSummation.lean)
- [lean/JonesRec/Holonomic/JonesSourceSupport.lean](../lean/JonesRec/Holonomic/JonesSourceSupport.lean)

Principal declarations: `jones_hasRecurrence`, `hasRecurrence`.

## 07 — Habiro transform and finite transport

- [lean/JonesRec/Ore/HabiroInverse.lean](../lean/JonesRec/Ore/HabiroInverse.lean)
- [lean/JonesRec/Holonomic/HabiroKernel.lean](../lean/JonesRec/Holonomic/HabiroKernel.lean)
- [lean/JonesRec/Holonomic/PlatHabiro.lean](../lean/JonesRec/Holonomic/PlatHabiro.lean)
- [lean/JonesRec/Ore/HabiroSource.lean](../lean/JonesRec/Ore/HabiroSource.lean)
- [aj/qholo.py](../aj/qholo.py)
- [twobridge/newton_trace_intertwiner.py](../twobridge/newton_trace_intertwiner.py)

Principal declarations: `habiro_inverse`, `proper_inverse_source`, `forward_source`.

## 08 — Peripheral literature and presentation

- [lean/JonesRec/SkeinUV/LiteratureInputs.lean](../lean/JonesRec/SkeinUV/LiteratureInputs.lean)
- [lean/JonesRec/SkeinUV/MeridianIdentification.lean](../lean/JonesRec/SkeinUV/MeridianIdentification.lean)
- [lean/JonesRec/SkeinUV/PeripheralRecurrenceLiterature.lean](../lean/JonesRec/SkeinUV/PeripheralRecurrenceLiterature.lean)
- [lean/JonesRec/SkeinUV/SharedAttachment.lean](../lean/JonesRec/SkeinUV/SharedAttachment.lean)

Principal declarations: `LePresentation.meridian_kernel`, `certified_jones`.

## 09 — Geometry, sweep and enhancement

- [lean/JonesRec/SkeinUV/PolygonSource.lean](../lean/JonesRec/SkeinUV/PolygonSource.lean)
- [lean/JonesRec/SkeinUV/GeometricSource.lean](../lean/JonesRec/SkeinUV/GeometricSource.lean)
- [lean/JonesRec/SkeinUV/SharedGeometry.lean](../lean/JonesRec/SkeinUV/SharedGeometry.lean)
- [lean/JonesRec/SkeinUV/LeConstructionCorrespondence.lean](../lean/JonesRec/SkeinUV/LeConstructionCorrespondence.lean)
- [lean/JonesRec/SkeinUV/Enhancement.lean](../lean/JonesRec/SkeinUV/Enhancement.lean)
- [twobridge/punctured_fusion.py](../twobridge/punctured_fusion.py)
- [twobridge/production_geometry.py](../twobridge/production_geometry.py)
- [twobridge/basis_geometry.py](../twobridge/basis_geometry.py)

## 10 — U/V production

- [lean/JonesRec/SkeinUV/SerialComposition.lean](../lean/JonesRec/SkeinUV/SerialComposition.lean)
- [lean/JonesRec/SkeinUV/AffineSerialTransport.lean](../lean/JonesRec/SkeinUV/AffineSerialTransport.lean)
- [lean/JonesRec/SkeinUV/AffineFullFusion.lean](../lean/JonesRec/SkeinUV/AffineFullFusion.lean)
- [lean/JonesRec/SkeinUV/ProducerAffine.lean](../lean/JonesRec/SkeinUV/ProducerAffine.lean)
- [lean/JonesRec/SkeinUV/NativeColumnBinding.lean](../lean/JonesRec/SkeinUV/NativeColumnBinding.lean)
- [lean/JonesRec/SkeinUV/AttachedUVCorrectness.lean](../lean/JonesRec/SkeinUV/AttachedUVCorrectness.lean)
- [twobridge/symbolic_fusion_runtime/run.py](../twobridge/symbolic_fusion_runtime/run.py)
- [twobridge/quantum_longitude.py](../twobridge/quantum_longitude.py)

Principal declarations: `Result.attached_UV`.

## 11 — Empty-skein certificate

- [lean/JonesRec/SkeinUV/AnnihilationCertificate.lean](../lean/JonesRec/SkeinUV/AnnihilationCertificate.lean)
- [lean/JonesRec/SkeinUV/PeripheralAnnihilation.lean](../lean/JonesRec/SkeinUV/PeripheralAnnihilation.lean)
- [lean/JonesRec/SkeinUV/JonesConvention.lean](../lean/JonesRec/SkeinUV/JonesConvention.lean)
- [lean/JonesRec/SkeinUV/PeripheralRecurrenceLiterature.lean](../lean/JonesRec/SkeinUV/PeripheralRecurrenceLiterature.lean)
- [aj/ann_cert.py](../aj/ann_cert.py)

Principal declarations: `check_sound`, `forward_Q`, `engine_bracket`, `certified_jones`.

## 12 — Minimality

- [lean/JonesRec/Ore/Minimization.lean](../lean/JonesRec/Ore/Minimization.lean)
- [lean/JonesRec/Ore/MinimizationCyclic.lean](../lean/JonesRec/Ore/MinimizationCyclic.lean)
- [lean/JonesRec/Ore/ExtPow.lean](../lean/JonesRec/Ore/ExtPow.lean)
- [lean/JonesRec/Ore/Casoratian.lean](../lean/JonesRec/Ore/Casoratian.lean)
- [lean/JonesRec/Ore/Pluecker.lean](../lean/JonesRec/Ore/Pluecker.lean)
- [lean/JonesRec/Ore/Gauss.lean](../lean/JonesRec/Ore/Gauss.lean)
- [lean/JonesRec/Ore/DCurv.lean](../lean/JonesRec/Ore/DCurv.lean)
- [minimality/pipeline.py](../minimality/pipeline.py)
- [minimality/factors.py](../minimality/factors.py)
- [aj/mincert_check.py](../aj/mincert_check.py)

Principal declarations: `accepted_minimal`, `calls_le`, `OrderCheck.cyclic`.

## 13 — Classical character algebra

- [lean/JonesRec/Character/Riley.lean](../lean/JonesRec/Character/Riley.lean)
- [lean/JonesRec/Character/RileyFamilyCharacters.lean](../lean/JonesRec/Character/RileyFamilyCharacters.lean)
- [lean/JonesRec/Character/BoundaryOrder.lean](../lean/JonesRec/Character/BoundaryOrder.lean)
- [lean/JonesRec/Character/FieldMultiplicity.lean](../lean/JonesRec/Character/FieldMultiplicity.lean)
- [lean/JonesRec/Character/QuotientMultiplicity.lean](../lean/JonesRec/Character/QuotientMultiplicity.lean)
- [lean/JonesRec/Character/CyclicMultiplicity.lean](../lean/JonesRec/Character/CyclicMultiplicity.lean)
- [lean/JonesRec/Character/BranchedSmith/K85.lean](../lean/JonesRec/Character/BranchedSmith/K85.lean)

## 14 — Parabolic elimination

- [bj_export.sage](../bj_export.sage)
- [torus_elim.sage](../torus_elim.sage)
- [module_first.sage](../module_first.sage)
- [plural_stage.sage](../plural_stage.sage)

## 15 — Software and certificate interface

- [jonesrec/api.py](../jonesrec/api.py)
- [jonesrec/_backend.py](../jonesrec/_backend.py)
- [jonesrec/_worker.py](../jonesrec/_worker.py)
- [minimality/correspondence.json](../minimality/correspondence.json)
- [lean/gen/check_minimization.py](../lean/gen/check_minimization.py)
- [lean/gen/check_le_construction.py](../lean/gen/check_le_construction.py)
- [lean/gen/check_enhancement_correspondence.py](../lean/gen/check_enhancement_correspondence.py)

## Interpretation of the major interfaces

- `TLIso` is an isomorphism with the diagram-generated tensor category. It does not identify TL with every linear map between tensor powers.
- The plat q-variable theorem has the explicit `PlatParity` hypothesis. The generic Jones and cyclotomic recurrence-existence theorems take a valid formal plat knot.
- `Result.attached_UV` takes source-observation equalities and the interpreted attachment data. Its conclusion derives the matrix action; those inputs must be supplied by the source construction and adopted literature.
- The peripheral-to-Jones theorem is scoped to the genuine interpreted knot exterior, not arbitrary matrices.
- `accepted_minimal` is a theorem about an arbitrary nonzero sequence germ and an accepted run, assuming the initial annihilation. Complete backend factor families are part of the checked hypothesis. Its order-decrease bound concerns certificate decisions, not all adaptive discovery searches.
- The Habiro inverse identities prove the triangular transform. A general conjugation is a sequence endomorphism; a finite Ore representative additionally requires an intertwining or telescoping identity.
- The parabolic elimination scripts are a separate construction. These notes do not identify their output with the colored-Jones annihilator without a theorem supplying that comparison.
