import JonesRec.Recon.RationalCircuit
import JonesRec.Holonomic.TargetClosureKernelGuards811
import JonesRec.Holonomic.Born3SecondBinding811

namespace JonesRec.Holonomic.TargetClosureBornDense811
open Recon TargetClosureKernelGuards811 Born3SecondBinding811
noncomputable section
variable {K : Type*} [Field K]

def ofPoly {r : ℕ} : PolynomialCircuit.Expr r → RationalCircuit.Expr r
  | .int a => .int a
  | .var i => .var i
  | .add a b => .add (ofPoly a) (ofPoly b)
  | .mul a b => .mul (ofPoly a) (ofPoly b)
  | .pow a n => .pow (ofPoly a) n

theorem regular_ofPoly {r : ℕ} (xs : Fin r → K) (e : PolynomialCircuit.Expr r) :
    RationalCircuit.Regular xs (ofPoly e) := by
  induction e with
  | int a => trivial
  | var i => trivial
  | add a b ha hb => exact ⟨ha,hb⟩
  | mul a b ha hb => exact ⟨ha,hb⟩
  | pow a n ha => exact ha

theorem eval_ofPoly {r : ℕ} (xs : Fin r → K) (e : PolynomialCircuit.Expr r) :
    RationalCircuit.eval xs (ofPoly e)=PolynomialCircuit.eval xs e := by
  induction e <;> simp_all [ofPoly,RationalCircuit.eval,PolynomialCircuit.eval]

structure BornRegular (v N Y : K) : Prop where
  source : SourceRegular v N
  Y_ne : Y ≠ 0
  self : v^2*Y-1 ≠ 0
  mixed : v^4*N^2*Y-1 ≠ 0

theorem self_pole_ne (v Y : K) (hv : v ≠ 0) (hs : v^2*Y-1 ≠ 0) :
    Y-1/v^2 ≠ 0 := by
  intro hz
  apply hs
  rw [sub_eq_zero.mp hz]
  field_simp [hv]
  ring

theorem base_pole_ne (v N Y : K) (hv : v ≠ 0) (hN : N ≠ 0)
    (hs : v^4*N^2*Y-1 ≠ 0) : Y-1/(v^4*N^2) ≠ 0 := by
  intro hz
  apply hs
  rw [sub_eq_zero.mp hz]
  field_simp [hv,hN]
  ring

theorem original_denominator_ne (v N Y : K) (h : BornRegular v N Y)
    (hi : N^2-Y ≠ 0) (i : Fin 21) :
    PolynomialCircuit.eval ![v,N,Y] (originalDenominator i) ≠ 0 := by
  rw [denominator_binding]
  have hy : Y-N^2 ≠ 0 := by
    rw [show Y-N^2= -(N^2-Y) by ring]
    exact neg_ne_zero.mpr hi
  fin_cases i <;>
    simp [factorDenominator,mul_ne_zero,h.source.v_ne,h.source.N_ne,hy,hi,h.self,
      h.source.oddPlus,h.source.oddMinus]

#print axioms regular_ofPoly
#print axioms eval_ofPoly
#print axioms original_denominator_ne
end
end JonesRec.Holonomic.TargetClosureBornDense811
