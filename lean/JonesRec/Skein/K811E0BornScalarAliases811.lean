import JonesRec.Skein.K811E0WholeLiteral811
namespace JonesRec.Skein.K811E0BornScalarAliases811
open K811E0WholeLiteral811 K811PhysicalOffset1Literals K811ActualBornMoments811 K811WeightedBornMoment811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem denominator34_factor (v N : K) :
    Recon.RationalCircuit.eval ![v,N,1] denominator34 = v^13*N^8*(v^4*N^2-1) := by
  simp [denominator34,Recon.RationalCircuit.eval]
  ring
theorem denominator63_factor (v N : K) :
    Recon.RationalCircuit.eval ![v,N,1] denominator63 = v^17*N^10*(v^4*N^2-1) := by
  simp [denominator63,Recon.RationalCircuit.eval]
  ring
theorem denominator106_factor (v N : K) :
    Recon.RationalCircuit.eval ![v,N,1] denominator106 = v^9*N^6*(v^4*N^2-1)*(v^6*N^4-1) := by
  simp [denominator106,Recon.RationalCircuit.eval]
  ring
theorem denominator107_factor (v N : K) :
    Recon.RationalCircuit.eval ![v,N,1] denominator107 = v^4*N^2*(v^4*N^2-1)*(v^6*N^4-1)^2 := by
  simp [denominator107,Recon.RationalCircuit.eval]
  ring
theorem denominator108_factor (v N : K) :
    Recon.RationalCircuit.eval ![v,N,1] denominator108 = v^8*N^4*(v^4*N^2-1)*(v^6*N^4-1) := by
  simp [denominator108,Recon.RationalCircuit.eval]
  ring
theorem constant0_literal (v N : K) (hv : v≠0) (hN : N≠0)
    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) :
    Recon.RationalCircuit.eval ![v,N,1] fraction106 = constantCoefficient v N 0 := by
  simp only [fraction106,Recon.RationalCircuit.eval]
  rw [denominator106_factor]
  simp [numerator106,Recon.RationalCircuit.eval,constantCoefficient,coreCoefficient,
    amplitude,pole,Holonomic.PhysicalFirstColor811.firstCoefficients,
    Holonomic.FirstAxisColorOne811.c0,Holonomic.FirstAxisColorOne811.c1,
    Holonomic.FirstAxisColorOne811.pole]
  field_simp [hv,hN,hT,hC] <;> ring
theorem constant1_literal (v N : K) (hv : v≠0) (hN : N≠0)
    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) :
    Recon.RationalCircuit.eval ![v,N,1] fraction34 = constantCoefficient v N 1 := by
  simp only [fraction34,Recon.RationalCircuit.eval]
  rw [denominator34_factor]
  simp [numerator34,Recon.RationalCircuit.eval,constantCoefficient,coreCoefficient,
    amplitude,pole,Holonomic.PhysicalFirstColor811.firstCoefficients,
    Holonomic.FirstAxisColorOne811.c0,Holonomic.FirstAxisColorOne811.c1,
    Holonomic.FirstAxisColorOne811.pole]
  field_simp [hv,hN,hT,hC] <;> ring
theorem constant10_literal (v N : K) (hv : v≠0) (hN : N≠0)
    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) :
    Recon.RationalCircuit.eval ![v,N,1] fraction107 = constantCoefficient v N 10 := by
  simp only [fraction107,Recon.RationalCircuit.eval]
  rw [denominator107_factor]
  simp [numerator107,Recon.RationalCircuit.eval,constantCoefficient,coreCoefficient,
    amplitude,pole,Holonomic.PhysicalFirstColor811.firstCoefficients,
    Holonomic.FirstAxisColorOne811.c0,Holonomic.FirstAxisColorOne811.c1,
    Holonomic.FirstAxisColorOne811.pole]
  field_simp [hv,hN,hT,hC] <;> ring
theorem pole0_literal (v N : K) (hv : v≠0) (hN : N≠0)
    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) :
    Recon.RationalCircuit.eval ![v,N,1] fraction34 = poleCoefficient v N 0 := by
  simp only [fraction34,Recon.RationalCircuit.eval]
  rw [denominator34_factor]
  simp [numerator34,Recon.RationalCircuit.eval,poleCoefficient,coreCoefficient,
    amplitude,pole,Holonomic.PhysicalFirstColor811.firstCoefficients,
    Holonomic.FirstAxisColorOne811.c0,Holonomic.FirstAxisColorOne811.c1,
    Holonomic.FirstAxisColorOne811.pole]
  field_simp [hv,hN,hT,hC] <;> ring
theorem pole1_literal (v N : K) (hv : v≠0) (hN : N≠0)
    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) :
    Recon.RationalCircuit.eval ![v,N,1] fraction63 = poleCoefficient v N 1 := by
  simp only [fraction63,Recon.RationalCircuit.eval]
  rw [denominator63_factor]
  simp [numerator63,Recon.RationalCircuit.eval,poleCoefficient,coreCoefficient,
    amplitude,pole,Holonomic.PhysicalFirstColor811.firstCoefficients,
    Holonomic.FirstAxisColorOne811.c0,Holonomic.FirstAxisColorOne811.c1,
    Holonomic.FirstAxisColorOne811.pole]
  field_simp [hv,hN,hT,hC] <;> ring
theorem pole10_literal (v N : K) (hv : v≠0) (hN : N≠0)
    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) :
    Recon.RationalCircuit.eval ![v,N,1] fraction108 = poleCoefficient v N 10 := by
  simp only [fraction108,Recon.RationalCircuit.eval]
  rw [denominator108_factor]
  simp [numerator108,Recon.RationalCircuit.eval,poleCoefficient,coreCoefficient,
    amplitude,pole,Holonomic.PhysicalFirstColor811.firstCoefficients,
    Holonomic.FirstAxisColorOne811.c0,Holonomic.FirstAxisColorOne811.c1,
    Holonomic.FirstAxisColorOne811.pole]
  field_simp [hv,hN,hT,hC] <;> ring
#print axioms constant0_literal
#print axioms constant1_literal
#print axioms constant10_literal
#print axioms pole0_literal
#print axioms pole1_literal
#print axioms pole10_literal
end
end JonesRec.Skein.K811E0BornScalarAliases811
