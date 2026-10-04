import JonesRec.Skein.K811E0BornScalarAliases811
namespace JonesRec.Skein.K811E0BornLiteralAliases811
open K811E0WholeLiteral811 K811PhysicalOffset1Literals K811ActualBornMoments811 K811E0BornScalarAliases811
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 0
set_option maxRecDepth 100000
theorem born55_alias (v N : K) (hv : v≠0) (hN : N≠0)
    (hT : v^4*N^2-1≠0) (hC : v^6*N^4-1≠0) (r : Fin 55) :
    Recon.RationalCircuit.eval ![v,N,1] (bornExpr r) = row55 v N r := by
  fin_cases r
  · change Recon.RationalCircuit.eval ![v,N,1] fraction106 = constantCoefficient v N 0
    exact constant0_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction34 = constantCoefficient v N 1
    exact constant1_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction106 = constantCoefficient v N 0
    exact constant0_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction34 = constantCoefficient v N 1
    exact constant1_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction106 = constantCoefficient v N 0
    exact constant0_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction34 = constantCoefficient v N 1
    exact constant1_literal v N hv hN hT hC
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · change Recon.RationalCircuit.eval ![v,N,1] fraction106 = constantCoefficient v N 0
    exact constant0_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction34 = constantCoefficient v N 1
    exact constant1_literal v N hv hN hT hC
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · change Recon.RationalCircuit.eval ![v,N,1] fraction107 = constantCoefficient v N 10
    exact constant10_literal v N hv hN hT hC
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · change Recon.RationalCircuit.eval ![v,N,1] fraction34 = poleCoefficient v N 0
    exact pole0_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction63 = poleCoefficient v N 1
    exact pole1_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction34 = poleCoefficient v N 0
    exact pole0_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction63 = poleCoefficient v N 1
    exact pole1_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction34 = poleCoefficient v N 0
    exact pole0_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction63 = poleCoefficient v N 1
    exact pole1_literal v N hv hN hT hC
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · change Recon.RationalCircuit.eval ![v,N,1] fraction34 = poleCoefficient v N 0
    exact pole0_literal v N hv hN hT hC
  · change Recon.RationalCircuit.eval ![v,N,1] fraction63 = poleCoefficient v N 1
    exact pole1_literal v N hv hN hT hC
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · change Recon.RationalCircuit.eval ![v,N,1] fraction108 = poleCoefficient v N 10
    exact pole10_literal v N hv hN hT hC
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
  · simp [bornExpr,bornCodes,K811E0WholeLiteral811.decode,row55,finProdFinEquiv,Fin.divNat,Fin.modNat,constantCoefficient,poleCoefficient,
      coreCoefficient,Holonomic.PhysicalFirstColor811.firstCoefficients,
      Recon.RationalCircuit.eval]
#print axioms born55_alias
end
end JonesRec.Skein.K811E0BornLiteralAliases811
