import JonesRec.Character.RileyCensus
import JonesRec.Character.CensusGeometry
import JonesRec.Character.CensusAlgebra
import JonesRec.Character.RileyRepresentation
import JonesRec.Character.RileyFamilyRepresentation
import JonesRec.Character.RileyDegree
import JonesRec.Character.RileyIrreducible
import JonesRec.Character.RepresentationIdeal
import JonesRec.Character.RepresentationEquivalence
import JonesRec.Character.RepairFacts
import JonesRec.Character.NoTrefoil811
import JonesRec.Character.MultiplicityCounterexample
import JonesRec.Character.FieldMultiplicity
import JonesRec.Character.QuotientResultant
import JonesRec.Character.CyclicMultiplicity
import JonesRec.Character.SpecializationExamples
import JonesRec.Character.RegularSpecialization
import JonesRec.Character.LocalCyclicBasis
import JonesRec.Character.BoundaryOrder
import JonesRec.Character.SpecializationObstruction
import JonesRec.Character.SkeinBoundaryApplication
import JonesRec.Character.Quotients.K91
import JonesRec.Character.Quotients.K96
import JonesRec.Character.Quotients.K923
import JonesRec.Character.Quotients.WirtingerK85
import JonesRec.Character.Quotients.WirtingerK810
import JonesRec.Character.Quotients.WirtingerK819
import JonesRec.Character.Quotients.WirtingerK820
import JonesRec.Character.BranchedSmith.K85
import JonesRec.Character.BranchedSmith.K810
import JonesRec.Character.BranchedSmith.K815
import JonesRec.Character.BranchedSmith.K816
import JonesRec.Character.BranchedSmith.K817
import JonesRec.Character.BranchedSmith.K818
import JonesRec.Character.BranchedGroups
import JonesRec.Character.BranchedSmith.K819
import JonesRec.Character.BranchedSmith.K820
import JonesRec.Character.BranchedSmith.K821

import JonesRec.Character.ORSExamples
import JonesRec.Character.TorusCharacterCurve
import JonesRec.Character.TorusMultiplicity
import JonesRec.Character.SplitTraceAlgebra
import JonesRec.Character.PeripheralDegree
import JonesRec.Character.ORSBoundary
import JonesRec.Character.AbelianPeripheral
import JonesRec.Character.TraceSpecialization
import JonesRec.Character.SchubertIrreducible
import JonesRec.Character.SchubertAffineQuotient
import JonesRec.Character.Curves.K96
import JonesRec.Character.Curves.K811
import JonesRec.Character.PolynomialCRT
import JonesRec.Character.Curves.K811CRT

/-!
Algebraic implementation of the repaired PLAN.md. The census concerns
parabolic polynomials, and group maps concern explicit presentations.
The odd torus family has full trace sets, reduced coordinate algebras and
actual longitude norms. Schubert coordinate algebras are identified with
explicit radical quotients. No topological identification or Jones
annihilation/minimality claim is inferred from parabolic factors.
-/
