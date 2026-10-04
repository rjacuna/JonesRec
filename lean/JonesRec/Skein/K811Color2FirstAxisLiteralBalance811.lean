import JonesRec.Skein.K811Color2FirstAxisLiteral811
import JonesRec.Skein.K811Color2FirstAxisMovingPoleActual811

namespace JonesRec.Skein.K811Color2FirstAxisLiteralBalance811
open K811Color2FirstAxisLiteral811 K811Color2FirstAxisMovingPole811
open K811Color2FirstAxisMovingPoleActual811
noncomputable section
variable {K : Type*} [Field K]

/-- Original pinned rational leaves obey the moving-pole coordinate0 balance;
this is not a certificate for the other three first-pair coordinates. -/
theorem original_scalar_balance (v N X Y : K) (h : Regular v N X Y) :
    literal0 v N X Y = literal1 v N X Y*literal3 v N X Y - literal2 v N X Y +
      literal4 v N X Y + literal5 v N X Y*literal6 v N X Y := by
  rw [literal0_alias _ _ _ _ h,literal1_alias _ _ _ _ h,
    literal2_alias _ _ _ _ h,literal3_alias _ _ _ _ h,
    literal4_alias _ _ _ _ h,literal5_alias _ _ _ _ h,literal6_alias _ _ _ _ h]
  simpa only [div_eq_mul_inv,one_mul] using scalar_telescope v N X Y h

theorem actual_original_scalar_balance (v : K) [Ore.QGeneric v] (n k1 k2 : ℕ)
    (h1 : k1<n) (h2 : k2≤n) :
    literal0 v (v^n) ((v^k1)^2) ((v^k2)^2) =
      literal1 v (v^n) ((v^k1)^2) ((v^k2)^2)*
        literal3 v (v^n) ((v^k1)^2) ((v^k2)^2) -
      literal2 v (v^n) ((v^k1)^2) ((v^k2)^2) +
      literal4 v (v^n) ((v^k1)^2) ((v^k2)^2) +
      literal5 v (v^n) ((v^k1)^2) ((v^k2)^2)*
        literal6 v (v^n) ((v^k1)^2) ((v^k2)^2) :=
  original_scalar_balance _ _ _ _ (regular_at v n k1 k2 h1 h2)

#print axioms original_scalar_balance
#print axioms actual_original_scalar_balance
end
end JonesRec.Skein.K811Color2FirstAxisLiteralBalance811
