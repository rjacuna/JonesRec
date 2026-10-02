import JonesRec.Holonomic.Boundary13Face811

/-! Literal boundary ledger pilot: boundary13 portable record direction=3
(color), basis_index=8, original_tensor_coordinate=12. Original flux and
exported factor/upper value retain every serialized numerator/denominator
monomial. The single-coordinate face conclusion keeps other rows explicit. -/
namespace JonesRec.Holonomic.Boundary13LedgerPilot811
noncomputable section
open scoped Matrix Classical
variable {K : Type*} [Field K]
set_option maxHeartbeats 2000000
def fluxNum (v N X Y Z : K) : K :=
  (((((((1 : K)*v^(20:ℕ)*N^(14:ℕ)) + (((-2 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*Y^(1:ℕ)))) + (((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*Z^(1:ℕ)) + (((-1 : K)*v^(18:ℕ)*N^(12:ℕ)) + ((1 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(2:ℕ))))) + ((((2 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ)) + (((2 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(16:ℕ)*N^(10:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + (((2 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)) + (((1 : K)*v^(16:ℕ)*N^(10:ℕ)*Y^(1:ℕ)) + ((1 : K)*v^(16:ℕ)*N^(10:ℕ)*Z^(1:ℕ)))))) + (((((-1 : K)*v^(14:ℕ)*N^(8:ℕ)*X^(2:ℕ)*Y^(1:ℕ)) + (((-1 : K)*v^(14:ℕ)*N^(8:ℕ)*X^(2:ℕ)*Z^(1:ℕ)) + ((-2 : K)*v^(14:ℕ)*N^(8:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + (((-1 : K)*v^(14:ℕ)*N^(8:ℕ)*X^(2:ℕ)) + (((-2 : K)*v^(14:ℕ)*N^(8:ℕ)*X^(1:ℕ)*Y^(1:ℕ)) + ((-2 : K)*v^(14:ℕ)*N^(8:ℕ)*X^(1:ℕ)*Z^(1:ℕ))))) + ((((-1 : K)*v^(14:ℕ)*N^(8:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((1 : K)*v^(12:ℕ)*N^(6:ℕ)*X^(2:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(12:ℕ)*N^(6:ℕ)*X^(2:ℕ)*Y^(1:ℕ)))) + (((1 : K)*v^(12:ℕ)*N^(6:ℕ)*X^(2:ℕ)*Z^(1:ℕ)) + (((2 : K)*v^(12:ℕ)*N^(6:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(10:ℕ)*N^(10:ℕ))))))) + ((((((-1 : K)*v^(10:ℕ)*N^(4:ℕ)*X^(2:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((2 : K)*v^(8:ℕ)*N^(8:ℕ)*X^(1:ℕ)) + ((1 : K)*v^(8:ℕ)*N^(8:ℕ)*Y^(1:ℕ)))) + (((1 : K)*v^(8:ℕ)*N^(8:ℕ)*Z^(1:ℕ)) + (((1 : K)*v^(8:ℕ)*N^(8:ℕ)) + ((-1 : K)*v^(6:ℕ)*N^(6:ℕ)*X^(2:ℕ))))) + ((((-2 : K)*v^(6:ℕ)*N^(6:ℕ)*X^(1:ℕ)*Y^(1:ℕ)) + (((-2 : K)*v^(6:ℕ)*N^(6:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(6:ℕ)*N^(6:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + (((-2 : K)*v^(6:ℕ)*N^(6:ℕ)*X^(1:ℕ)) + (((-1 : K)*v^(6:ℕ)*N^(6:ℕ)*Y^(1:ℕ)) + ((-1 : K)*v^(6:ℕ)*N^(6:ℕ)*Z^(1:ℕ)))))) + (((((1 : K)*v^(4:ℕ)*N^(4:ℕ)*X^(2:ℕ)*Y^(1:ℕ)) + (((1 : K)*v^(4:ℕ)*N^(4:ℕ)*X^(2:ℕ)*Z^(1:ℕ)) + ((2 : K)*v^(4:ℕ)*N^(4:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + (((1 : K)*v^(4:ℕ)*N^(4:ℕ)*X^(2:ℕ)) + (((2 : K)*v^(4:ℕ)*N^(4:ℕ)*X^(1:ℕ)*Y^(1:ℕ)) + ((2 : K)*v^(4:ℕ)*N^(4:ℕ)*X^(1:ℕ)*Z^(1:ℕ))))) + ((((1 : K)*v^(4:ℕ)*N^(4:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*X^(2:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*X^(2:ℕ)*Y^(1:ℕ)))) + (((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*X^(2:ℕ)*Z^(1:ℕ)) + (((-2 : K)*v^(2:ℕ)*N^(2:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*X^(2:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))))))))
def fluxDen (v N X Y Z : K) : K :=
  ((((((((-1 : K)*v^(34:ℕ)*N^(20:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(32:ℕ)*N^(20:ℕ)*Z^(1:ℕ))) + (((1 : K)*v^(30:ℕ)*N^(18:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(30:ℕ)*N^(18:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + ((((1 : K)*v^(30:ℕ)*N^(18:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(30:ℕ)*N^(18:ℕ))) + (((-1 : K)*v^(28:ℕ)*N^(18:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(28:ℕ)*N^(18:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))))) + (((((-1 : K)*v^(28:ℕ)*N^(18:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(28:ℕ)*N^(18:ℕ))) + (((1 : K)*v^(28:ℕ)*N^(16:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + ((((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*Y^(1:ℕ)))))) + ((((((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(24:ℕ)*N^(16:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((-1 : K)*v^(26:ℕ)*N^(16:ℕ)) + ((1 : K)*v^(24:ℕ)*N^(16:ℕ)*X^(1:ℕ)*Z^(1:ℕ)))) + ((((1 : K)*v^(24:ℕ)*N^(16:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(24:ℕ)*N^(16:ℕ)*X^(1:ℕ))) + (((1 : K)*v^(24:ℕ)*N^(16:ℕ)*Y^(1:ℕ)) + ((1 : K)*v^(24:ℕ)*N^(16:ℕ))))) + (((((-1 : K)*v^(24:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(24:ℕ)*N^(14:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((-1 : K)*v^(24:ℕ)*N^(14:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(22:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + ((((-1 : K)*v^(24:ℕ)*N^(14:ℕ)) + ((1 : K)*v^(22:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(22:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(22:ℕ)*N^(14:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))))))) + (((((((1 : K)*v^(22:ℕ)*N^(14:ℕ)*X^(1:ℕ)) + ((1 : K)*v^(22:ℕ)*N^(14:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(22:ℕ)*N^(14:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + ((((1 : K)*v^(22:ℕ)*N^(14:ℕ)) + ((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Y^(1:ℕ))) + (((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*Y^(1:ℕ))))) + (((((1 : K)*v^(20:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(20:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Z^(1:ℕ))) + (((1 : K)*v^(20:ℕ)*N^(12:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(20:ℕ)*N^(12:ℕ)*X^(1:ℕ)))) + ((((1 : K)*v^(20:ℕ)*N^(12:ℕ)*Y^(1:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((1 : K)*v^(20:ℕ)*N^(12:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Y^(1:ℕ)))))) + ((((((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*Y^(1:ℕ)))) + ((((-1 : K)*v^(18:ℕ)*N^(12:ℕ)) + ((1 : K)*v^(16:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Y^(1:ℕ))) + (((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ))))) + (((((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(14:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(14:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ)))) + ((((1 : K)*v^(14:ℕ)*N^(10:ℕ)*X^(1:ℕ)) + ((1 : K)*v^(14:ℕ)*N^(10:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(12:ℕ)*N^(8:ℕ)*X^(1:ℕ)*Y^(1:ℕ)) + ((-1 : K)*v^(10:ℕ)*N^(8:ℕ)*X^(1:ℕ)*Y^(1:ℕ))))))))
def flux (v N X Y Z : K) := fluxNum v N X Y Z / fluxDen v N X Y Z
def factorNum (v N X Y Z : K) : K :=
  ((((((1 : K)*v^(16:ℕ)*N^(10:ℕ)) + ((-1 : K)*v^(14:ℕ)*N^(8:ℕ)*Y^(1:ℕ))) + (((-1 : K)*v^(14:ℕ)*N^(8:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(14:ℕ)*N^(8:ℕ)))) + ((((1 : K)*v^(12:ℕ)*N^(6:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(12:ℕ)*N^(6:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(12:ℕ)*N^(6:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(10:ℕ)*N^(4:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))))) + (((((-1 : K)*v^(6:ℕ)*N^(6:ℕ)) + ((1 : K)*v^(4:ℕ)*N^(4:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(4:ℕ)*N^(4:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(4:ℕ)*N^(4:ℕ)))) + ((((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*Y^(1:ℕ))) + (((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*Z^(1:ℕ)) + ((1 : K)*Y^(1:ℕ)*Z^(1:ℕ))))))
def factorDen (v N X Y Z : K) : K :=
  ((((((((-1 : K)*v^(34:ℕ)*N^(20:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(32:ℕ)*N^(20:ℕ)*Z^(1:ℕ))) + (((1 : K)*v^(30:ℕ)*N^(18:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(30:ℕ)*N^(18:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + ((((1 : K)*v^(30:ℕ)*N^(18:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(30:ℕ)*N^(18:ℕ))) + (((-1 : K)*v^(28:ℕ)*N^(18:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(28:ℕ)*N^(18:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))))) + (((((-1 : K)*v^(28:ℕ)*N^(18:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(28:ℕ)*N^(18:ℕ))) + (((1 : K)*v^(28:ℕ)*N^(16:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + ((((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*Y^(1:ℕ)))))) + ((((((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(24:ℕ)*N^(16:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((-1 : K)*v^(26:ℕ)*N^(16:ℕ)) + ((1 : K)*v^(24:ℕ)*N^(16:ℕ)*X^(1:ℕ)*Z^(1:ℕ)))) + ((((1 : K)*v^(24:ℕ)*N^(16:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(24:ℕ)*N^(16:ℕ)*X^(1:ℕ))) + (((1 : K)*v^(24:ℕ)*N^(16:ℕ)*Y^(1:ℕ)) + ((1 : K)*v^(24:ℕ)*N^(16:ℕ))))) + (((((-1 : K)*v^(24:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(24:ℕ)*N^(14:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((-1 : K)*v^(24:ℕ)*N^(14:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(22:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + ((((-1 : K)*v^(24:ℕ)*N^(14:ℕ)) + ((1 : K)*v^(22:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(22:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(22:ℕ)*N^(14:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))))))) + (((((((1 : K)*v^(22:ℕ)*N^(14:ℕ)*X^(1:ℕ)) + ((1 : K)*v^(22:ℕ)*N^(14:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(22:ℕ)*N^(14:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))) + ((((1 : K)*v^(22:ℕ)*N^(14:ℕ)) + ((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*X^(1:ℕ)*Y^(1:ℕ))) + (((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*Y^(1:ℕ))))) + (((((1 : K)*v^(20:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(20:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Z^(1:ℕ))) + (((1 : K)*v^(20:ℕ)*N^(12:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(20:ℕ)*N^(12:ℕ)*X^(1:ℕ)))) + ((((1 : K)*v^(20:ℕ)*N^(12:ℕ)*Y^(1:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((1 : K)*v^(20:ℕ)*N^(12:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Y^(1:ℕ)))))) + ((((((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))) + (((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(18:ℕ)*N^(12:ℕ)*Y^(1:ℕ)))) + ((((-1 : K)*v^(18:ℕ)*N^(12:ℕ)) + ((1 : K)*v^(16:ℕ)*N^(12:ℕ)*X^(1:ℕ)*Y^(1:ℕ))) + (((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ))))) + (((((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*X^(1:ℕ)) + ((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(14:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(14:ℕ)*N^(10:ℕ)*X^(1:ℕ)*Y^(1:ℕ)))) + ((((1 : K)*v^(14:ℕ)*N^(10:ℕ)*X^(1:ℕ)) + ((1 : K)*v^(14:ℕ)*N^(10:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(12:ℕ)*N^(8:ℕ)*X^(1:ℕ)*Y^(1:ℕ)) + ((-1 : K)*v^(10:ℕ)*N^(8:ℕ)*X^(1:ℕ)*Y^(1:ℕ))))))))
def factor (v N X Y Z : K) := factorNum v N X Y Z / factorDen v N X Y Z
def upperNum (v N X Y Z : K) : K :=
  ((((((1 : K)*v^(16:ℕ)*N^(10:ℕ)) + ((-1 : K)*v^(14:ℕ)*N^(8:ℕ)*Y^(1:ℕ))) + (((-1 : K)*v^(14:ℕ)*N^(8:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(14:ℕ)*N^(8:ℕ)))) + ((((1 : K)*v^(12:ℕ)*N^(6:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(12:ℕ)*N^(6:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(12:ℕ)*N^(6:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(10:ℕ)*N^(4:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))))) + (((((-1 : K)*v^(6:ℕ)*N^(6:ℕ)) + ((1 : K)*v^(4:ℕ)*N^(4:ℕ)*Y^(1:ℕ))) + (((1 : K)*v^(4:ℕ)*N^(4:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(4:ℕ)*N^(4:ℕ)))) + ((((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*Y^(1:ℕ))) + (((-1 : K)*v^(2:ℕ)*N^(2:ℕ)*Z^(1:ℕ)) + ((1 : K)*Y^(1:ℕ)*Z^(1:ℕ))))))
def upperDen (v N X Y Z : K) : K :=
  (((((((-1 : K)*v^(34:ℕ)*N^(20:ℕ)*Z^(1:ℕ)) + (((2 : K)*v^(32:ℕ)*N^(20:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(30:ℕ)*N^(20:ℕ)*Z^(1:ℕ)))) + (((1 : K)*v^(30:ℕ)*N^(18:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((1 : K)*v^(30:ℕ)*N^(18:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(30:ℕ)*N^(18:ℕ))))) + ((((-2 : K)*v^(28:ℕ)*N^(18:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((-2 : K)*v^(28:ℕ)*N^(18:ℕ)*Z^(1:ℕ)) + ((-2 : K)*v^(28:ℕ)*N^(18:ℕ)))) + (((1 : K)*v^(26:ℕ)*N^(18:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((1 : K)*v^(28:ℕ)*N^(16:ℕ)*Z^(1:ℕ)) + ((1 : K)*v^(26:ℕ)*N^(18:ℕ)*Z^(1:ℕ)))))) + (((((1 : K)*v^(26:ℕ)*N^(18:ℕ)) + (((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(26:ℕ)*N^(16:ℕ)*Y^(1:ℕ)))) + (((-2 : K)*v^(26:ℕ)*N^(16:ℕ)*Z^(1:ℕ)) + (((-1 : K)*v^(26:ℕ)*N^(16:ℕ)) + ((2 : K)*v^(24:ℕ)*N^(16:ℕ)*Y^(1:ℕ)*Z^(1:ℕ))))) + ((((2 : K)*v^(24:ℕ)*N^(16:ℕ)*Y^(1:ℕ)) + (((1 : K)*v^(24:ℕ)*N^(16:ℕ)*Z^(1:ℕ)) + ((2 : K)*v^(24:ℕ)*N^(16:ℕ)))) + (((-1 : K)*v^(24:ℕ)*N^(14:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((-1 : K)*v^(22:ℕ)*N^(16:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-1 : K)*v^(22:ℕ)*N^(16:ℕ)*Y^(1:ℕ))))))) + ((((((-1 : K)*v^(24:ℕ)*N^(14:ℕ)*Z^(1:ℕ)) + (((-1 : K)*v^(24:ℕ)*N^(14:ℕ)) + ((-1 : K)*v^(22:ℕ)*N^(16:ℕ)))) + (((2 : K)*v^(22:ℕ)*N^(14:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((1 : K)*v^(22:ℕ)*N^(14:ℕ)*Y^(1:ℕ)) + ((2 : K)*v^(22:ℕ)*N^(14:ℕ)*Z^(1:ℕ))))) + ((((2 : K)*v^(22:ℕ)*N^(14:ℕ)) + (((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + ((-2 : K)*v^(20:ℕ)*N^(14:ℕ)*Y^(1:ℕ)))) + (((-1 : K)*v^(20:ℕ)*N^(14:ℕ)*Z^(1:ℕ)) + (((-1 : K)*v^(20:ℕ)*N^(14:ℕ)) + ((1 : K)*v^(20:ℕ)*N^(12:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)))))) + (((((1 : K)*v^(20:ℕ)*N^(12:ℕ)*Y^(1:ℕ)) + (((1 : K)*v^(18:ℕ)*N^(14:ℕ)*Y^(1:ℕ)) + ((1 : K)*v^(20:ℕ)*N^(12:ℕ)))) + (((-2 : K)*v^(18:ℕ)*N^(12:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((-2 : K)*v^(18:ℕ)*N^(12:ℕ)*Y^(1:ℕ)) + ((-2 : K)*v^(18:ℕ)*N^(12:ℕ))))) + ((((1 : K)*v^(16:ℕ)*N^(12:ℕ)*Y^(1:ℕ)*Z^(1:ℕ)) + (((1 : K)*v^(16:ℕ)*N^(12:ℕ)*Y^(1:ℕ)) + ((1 : K)*v^(16:ℕ)*N^(12:ℕ)))) + (((-1 : K)*v^(16:ℕ)*N^(10:ℕ)*Y^(1:ℕ)) + (((2 : K)*v^(14:ℕ)*N^(10:ℕ)*Y^(1:ℕ)) + ((-1 : K)*v^(12:ℕ)*N^(10:ℕ)*Y^(1:ℕ))))))))
def upper (v N X Y Z : K) := upperNum v N X Y Z / upperDen v N X Y Z

theorem numerator_factor (v N X Y Z : K) :
    fluxNum v N X Y Z = (X-v^2*N^2)^2 * factorNum v N X Y Z := by
  simp only [fluxNum,factorNum]
  ring

theorem denominator_same (v N X Y Z : K) : fluxDen v N X Y Z = factorDen v N X Y Z := rfl

/-- Direct polynomial factorization, with no cancelled denominator guard. -/
theorem literal_factor (v N X Y Z : K) :
    flux v N X Y Z = (X-v^2*N^2)^2 * factor v N X Y Z := by
  rw [flux,factor,numerator_factor,denominator_same,mul_div_assoc]

theorem denominator_factors (v N X Y Z : K) :
    factorDen v N X Y Z = -(v^2-1)*N^8*v^10*(v^4*N^2-1)*(v^6*N^4-1)*
      (Y-v^4*N^2)*(X-v^4*N^2)*(v^4*N^2*Z-1) := by
  simp only [factorDen]
  ring

theorem upper_literal (v N X Y Z : K) :
    factor v N (v^2*N^2) Y Z = upper v N X Y Z := by
  have hn : factorNum v N (v^2*N^2) Y Z = upperNum v N X Y Z := by
    simp only [factorNum,upperNum] <;> ring
  have hd : factorDen v N (v^2*N^2) Y Z = upperDen v N X Y Z := by
    simp only [factorDen,upperDen]; ring
  rw [factor,upper,hn,hd]

/-- Every original flux/factor denominator is regular throughout the source
box including its upper first-index face. -/
theorem denominator_regular (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (h1 : k1 ≤ n+1) (h2 : k2 ≤ n+1) :
    factorDen v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
  have hv : v ≠ 0 := Ore.QGeneric.ne_zero
  have hd : v^2-1 ≠ 0 := QSeries.RacahNewton.power_minus_ne v 2 (by omega)
  have hp : v^4*(v^n)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hh : v^6*(v^n)^4-1 ≠ 0 := by
    rw [← pow_mul,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hz : v^4*(v^n)^2*(v^k3)^2-1 ≠ 0 := by
    rw [← pow_mul,← pow_mul,← pow_add,← pow_add]
    exact QSeries.RacahNewton.power_minus_ne v _ (by omega)
  have hx : (v^k1)^2-v^4*(v^n)^2 ≠ 0 := by
    rw [← pow_mul,Nat.mul_comm k1 2]
    exact ChannelPoleRegularity.positive_denominator_ne v n k1 2 h1 (by omega)
  have hy : (v^k2)^2-v^4*(v^n)^2 ≠ 0 := by
    rw [← pow_mul,Nat.mul_comm k2 2]
    exact ChannelPoleRegularity.positive_denominator_ne v n k2 2 h2 (by omega)
  rw [denominator_factors]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero
    (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr hd) (pow_ne_zero _ (pow_ne_zero _ hv)))
      (pow_ne_zero _ hv)) hp) hh) hy) hx) hz

theorem original_flux_denominator_regular (v : K) [Ore.QGeneric v] (n k1 k2 k3 : ℕ)
    (h1 : k1 ≤ n+1) (h2 : k2 ≤ n+1) :
    fluxDen v (v^n) ((v^k1)^2) ((v^k2)^2) ((v^k3)^2) ≠ 0 :=
  denominator_regular v n k1 k2 k3 h1 h2

theorem upper_denominators_regular (v : K) [Ore.QGeneric v] (n k2 k3 : ℕ)
    (h2 : k2 ≤ n+1) :
    factorDen v (v^n) (v^2*(v^n)^2) ((v^k2)^2) ((v^k3)^2) ≠ 0 ∧
    upperDen v (v^n) (v^2*(v^n)^2) ((v^k2)^2) ((v^k3)^2) ≠ 0 := by
  have he : (v^(n+1))^2 = v^2*(v^n)^2 := by
    rw [show v^(n+1)=v^n*v from pow_succ v n,mul_pow]; ring
  have hg := denominator_regular v n (n+1) k2 k3 le_rfl h2
  rw [he] at hg
  refine ⟨hg,?_⟩
  convert hg using 1 <;> simp only [upperDen,factorDen] <;> ring

abbrev Coordinate := Fin 4 → Fin 2
def coordinate12 : Coordinate := ![1,1,0,0]

def factorRow (v N Y Z X : K) (c : Coordinate) : K :=
  if c = coordinate12 then factor v N X Y Z else 0

def fluxRow (v N Y Z X : K) (c : Coordinate) : K :=
  if c = coordinate12 then flux v N X Y Z else 0

/-- Literal original entry, with its coordinate and every other component
specified, matches the checked double-zero normalization. -/
theorem row_binding (v N Y Z X : K) :
    fluxRow v N Y Z X =
      Boundary13Face811.normalized X (v^2*N^2) (factorRow v N Y Z X) := by
  ext c
  by_cases hc : c = coordinate12
  · subst c
    simp [fluxRow,factorRow,Boundary13Face811.normalized,
      Boundary13Face811.jointTop,coordinate12,literal_factor]
  · by_cases ht : Boundary13Face811.jointTop c <;>
      simp [fluxRow,factorRow,Boundary13Face811.normalized,hc,ht]

theorem shifted_row_binding (v N Y Z X : K) :
    fluxRow v N Y Z (v^2*X) =
      fun c => (X-N^2)*Boundary13Face811.shiftedDivided v N X (factorRow v N Y Z) c := by
  rw [row_binding,Boundary13Face811.shifted_factor]

/-- Only this ledger entry's face correction disappears. Any remaining row
is retained verbatim, so this is not a claim that the entire boundary vanishes. -/
theorem actual_face_correction_with_rest (v : K) (n k2 k3 : ℕ) (u : K)
    (rest : Coordinate → K) :
    dotProduct (rest + fun c => u*Boundary13Face811.shiftedDivided v (v^n)
      ((v^n)^2) (factorRow v (v^n) ((v^k2)^2) ((v^k3)^2)) c)
      (ChannelState811.tensor v n (n+1) k2 k3) =
    dotProduct rest (ChannelState811.tensor v n (n+1) k2 k3) := by
  rw [add_dotProduct,Boundary13Face811.actual_shifted_correction_zero,add_zero]

/-- The selected entry is genuinely nonzero, including at a lower endpoint.
Double upper normalization does not certify lower-boundary cancellation. -/
theorem lower_coefficient_nonzero : flux (2:ℚ) 2 1 1 1 ≠ 0 := by
  norm_num [flux,fluxNum,fluxDen]

#print axioms lower_coefficient_nonzero
#print axioms literal_factor
#print axioms denominator_regular
#print axioms upper_denominators_regular
#print axioms shifted_row_binding
#print axioms actual_face_correction_with_rest
end
end JonesRec.Holonomic.Boundary13LedgerPilot811
