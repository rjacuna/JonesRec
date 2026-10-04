import JonesRec.Skein.K811PhysicalTerminalQuotient11FinalGuards
import JonesRec.Skein.K811PhysicalTerminalQuotient11Numerator
import JonesRec.Skein.K811PhysicalTerminalQuotient11Clearings00
import JonesRec.Skein.K811PhysicalTerminalQuotient11Clearings01
import JonesRec.Skein.K811PhysicalTerminalQuotient11Clearings02
import JonesRec.Skein.K811PhysicalTerminalQuotient11Clearings03
import JonesRec.Skein.K811PhysicalTerminalQuotient11Clearings04
import JonesRec.Skein.K811PhysicalTerminalQuotient11Clearings05
import JonesRec.Skein.K811PhysicalTerminalQuotient11Clearings06
import JonesRec.Skein.K811PhysicalTerminalQuotient11Data
import JonesRec.Skein.K811PhysicalTerminalQuotient11Products00
import JonesRec.Skein.K811PhysicalTerminalQuotient11Products01
import JonesRec.Skein.K811PhysicalTerminalQuotient11Products02
import JonesRec.Skein.K811PhysicalTerminalQuotient11Products03
import JonesRec.Skein.K811PhysicalTerminalQuotient11Products04
import JonesRec.Skein.K811PhysicalTerminalQuotient11Products05
import JonesRec.Skein.K811PhysicalTerminalQuotient11Products06
namespace JonesRec.Skein.K811PhysicalTerminalQuotient11
open K811PhysicalColorUpperSharedFractions
open K811PhysicalOriginalFFlatData
open Holonomic.TerminalOriginalTensor811.Data
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
local instance : CharZero K := algebraRat.charZero K
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option linter.unusedSimpArgs false
theorem product_sum (v N Z : K) (h : UpperRegular v N Z) : K811PhysicalTerminalSparse11.quotientSparse v N (N^2) Z = (Pn0 v N (N^2) Z)/(Pd0 v N (N^2) Z) + (Pn1 v N (N^2) Z)/(Pd1 v N (N^2) Z) + (Pn2 v N (N^2) Z)/(Pd2 v N (N^2) Z) + (Pn3 v N (N^2) Z)/(Pd3 v N (N^2) Z) + (Pn4 v N (N^2) Z)/(Pd4 v N (N^2) Z) + (Pn5 v N (N^2) Z)/(Pd5 v N (N^2) Z) + (Pn6 v N (N^2) Z)/(Pd6 v N (N^2) Z) + (Pn7 v N (N^2) Z)/(Pd7 v N (N^2) Z) + (Pn8 v N (N^2) Z)/(Pd8 v N (N^2) Z) + (Pn9 v N (N^2) Z)/(Pd9 v N (N^2) Z) + (Pn10 v N (N^2) Z)/(Pd10 v N (N^2) Z) + (Pn11 v N (N^2) Z)/(Pd11 v N (N^2) Z) + (Pn12 v N (N^2) Z)/(Pd12 v N (N^2) Z) + (Pn13 v N (N^2) Z)/(Pd13 v N (N^2) Z) + (Pn14 v N (N^2) Z)/(Pd14 v N (N^2) Z) + (Pn15 v N (N^2) Z)/(Pd15 v N (N^2) Z) + (Pn16 v N (N^2) Z)/(Pd16 v N (N^2) Z) + (Pn17 v N (N^2) Z)/(Pd17 v N (N^2) Z) + (Pn18 v N (N^2) Z)/(Pd18 v N (N^2) Z) + (Pn19 v N (N^2) Z)/(Pd19 v N (N^2) Z) + (Pn20 v N (N^2) Z)/(Pd20 v N (N^2) Z) + (Pn21 v N (N^2) Z)/(Pd21 v N (N^2) Z) + (Pn22 v N (N^2) Z)/(Pd22 v N (N^2) Z) + (Pn23 v N (N^2) Z)/(Pd23 v N (N^2) Z) + (Pn24 v N (N^2) Z)/(Pd24 v N (N^2) Z) := by
  exact (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (congrArg₂ (fun a b : K => a+b) (product0 v N Z h) (product1 v N Z h)) (product2 v N Z h)) (product3 v N Z h)) (product4 v N Z h)) (product5 v N Z h)) (product6 v N Z h)) (product7 v N Z h)) (product8 v N Z h)) (product9 v N Z h)) (product10 v N Z h)) (product11 v N Z h)) (product12 v N Z h)) (product13 v N Z h)) (product14 v N Z h)) (product15 v N Z h)) (product16 v N Z h)) (product17 v N Z h)) (product18 v N Z h)) (product19 v N Z h)) (product20 v N Z h)) (product21 v N Z h)) (product22 v N Z h)) (product23 v N Z h)) (product24 v N Z h))
#print axioms product_sum
end
end JonesRec.Skein.K811PhysicalTerminalQuotient11
