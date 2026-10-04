import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2
import JonesRec.Skein.K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.Data
import JonesRec.Skein.K811Color2FirstAxisLiteral811

namespace JonesRec.Skein.K811Color2FirstAxisSourceAliases811
open K811Color2FirstAxisLiteral811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]

theorem original_source1_alias (v N X Y : K) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalNumeratorCircuits 0) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.originalDenominatorCircuits 0) = literal0 v N X Y := by
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p1 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p7 = _
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C1.p7,eval,literal0,numerator0,denominator0]
  all_goals (apply congrArg₂ (fun a b : K => a/b) <;> ring)

theorem original_source2_alias (v N X Y : K) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalNumeratorCircuits 0) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.originalDenominatorCircuits 0) = literal0 v N X Y := by
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p1 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p9 = _
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C2.p9,eval,literal0,numerator0,denominator0]
  all_goals (apply congrArg₂ (fun a b : K => a/b) <;> ring)

theorem original_source3_alias (v N X Y : K) :
    eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalNumeratorCircuits 0) /
      eval ![v,N,X,Y] (K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.originalDenominatorCircuits 0) = literal0 v N X Y := by
  change eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p1 / eval ![v,N,X,Y] K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p12 = _
  simp [K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p1,K811Color2FirstAxisPacked.FULLINCIDENT_N_1_C3Split.p12,eval,literal0,numerator0,denominator0]
  all_goals (apply congrArg₂ (fun a b : K => a/b) <;> ring)

#print axioms original_source1_alias
#print axioms original_source2_alias
#print axioms original_source3_alias
end
end JonesRec.Skein.K811Color2FirstAxisSourceAliases811
