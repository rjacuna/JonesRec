import JonesRec.Skein.K811E0Diagonal118Aliases811
import JonesRec.Skein.K811E0Diagonal119Aliases811
import JonesRec.Skein.K811E0Diagonal120Aliases811
import JonesRec.Skein.K811E0Diagonal121Aliases811
import JonesRec.Skein.K811E0Diagonal122Aliases811
import JonesRec.Skein.K811E0Diagonal123Aliases811
import JonesRec.Skein.K811E0Diagonal124Aliases811
import JonesRec.Skein.K811E0Diagonal125Aliases811
import JonesRec.Skein.K811E0DiagonalDomain811
namespace JonesRec.Skein.K811E0DiagonalLiteralAllNat811
open K811E0WholeLiteral811 K811E0DiagonalDomain811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem value3_alias (v N : K) : Holonomic.BornDiagonalLiteral811.value3 v N = Holonomic.BornDiagonalLiteral811.value1 v N := by
  have hn : Holonomic.BornDiagonalLiteral811.numerator3 v N = -Holonomic.BornDiagonalLiteral811.numerator1 v N := by
    unfold Holonomic.BornDiagonalLiteral811.numerator3 Holonomic.BornDiagonalLiteral811.numerator1
      Holonomic.BornDiagonalLiteral811.rawnumerator3 Holonomic.BornDiagonalLiteral811.rawnumerator1
    ring
  have hd : Holonomic.BornDiagonalLiteral811.denominator3 v N = -Holonomic.BornDiagonalLiteral811.denominator1 v N := by
    unfold Holonomic.BornDiagonalLiteral811.denominator3 Holonomic.BornDiagonalLiteral811.denominator1
      Holonomic.BornDiagonalLiteral811.rawdenominator3 Holonomic.BornDiagonalLiteral811.rawdenominator1
    ring
  unfold Holonomic.BornDiagonalLiteral811.value3 Holonomic.BornDiagonalLiteral811.value1
  rw [hn,hd,neg_div_neg_eq]
theorem value8_alias (v N : K) : Holonomic.BornDiagonalLiteral811.value8 v N = Holonomic.BornDiagonalLiteral811.value1 v N := by
  have hn : Holonomic.BornDiagonalLiteral811.numerator8 v N = -Holonomic.BornDiagonalLiteral811.numerator1 v N := by
    unfold Holonomic.BornDiagonalLiteral811.numerator8 Holonomic.BornDiagonalLiteral811.numerator1
      Holonomic.BornDiagonalLiteral811.rawnumerator8 Holonomic.BornDiagonalLiteral811.rawnumerator1
    ring
  have hd : Holonomic.BornDiagonalLiteral811.denominator8 v N = -Holonomic.BornDiagonalLiteral811.denominator1 v N := by
    unfold Holonomic.BornDiagonalLiteral811.denominator8 Holonomic.BornDiagonalLiteral811.denominator1
      Holonomic.BornDiagonalLiteral811.rawdenominator8 Holonomic.BornDiagonalLiteral811.rawdenominator1
    ring
  unfold Holonomic.BornDiagonalLiteral811.value8 Holonomic.BornDiagonalLiteral811.value1
  rw [hn,hd,neg_div_neg_eq]
theorem diagonal11_alias (v N : K) (h : Domain v N) (r : Fin 11) :
    Recon.RationalCircuit.eval ![v,N,1] (diagonalExpr r) =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 *
        Holonomic.BornDiagonalLiteral811.originalRow v N r := by
  fin_cases r
  · change Recon.RationalCircuit.eval ![v,N,1] fraction118 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value0 v N
    exact K811E0Diagonal118Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction119 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value1 v N
    exact K811E0Diagonal119Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction120 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value2 v N
    exact K811E0Diagonal120Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction119 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value3 v N
    rw [value3_alias]
    exact K811E0Diagonal119Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction121 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value4 v N
    exact K811E0Diagonal121Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction119 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value5 v N
    exact K811E0Diagonal119Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction122 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value6 v N
    exact K811E0Diagonal122Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction123 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value7 v N
    exact K811E0Diagonal123Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction119 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value8 v N
    rw [value8_alias]
    exact K811E0Diagonal119Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction124 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value9 v N
    exact K811E0Diagonal124Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
  · change Recon.RationalCircuit.eval ![v,N,1] fraction125 =
      Holonomic.ThirdEndpointRational811.tailFraction v (v*N) ((v*N)^2) 0 * Holonomic.BornDiagonalLiteral811.value10 v N
    exact K811E0Diagonal125Aliases811.fraction_diagonal v N h.v_ne h.N_ne h.A h.B h.C h.D h.E h.F h.tail
theorem actual_diagonal11_alias (v : K) [Ore.QGeneric v] (n : ℕ) (r : Fin 11) :
    Recon.RationalCircuit.eval ![v,v^n,1] (diagonalExpr r) =
      Holonomic.PhysicalBornColorDecomposition811.originalDiagonalRow v n r := by
  simpa only [Holonomic.PhysicalBornColorDecomposition811.originalDiagonalRow,
    Pi.smul_apply,smul_eq_mul,pow_succ'] using diagonal11_alias v (v^n) (actual_domain v n) r
#print axioms diagonal11_alias
#print axioms actual_diagonal11_alias
end
end JonesRec.Skein.K811E0DiagonalLiteralAllNat811
