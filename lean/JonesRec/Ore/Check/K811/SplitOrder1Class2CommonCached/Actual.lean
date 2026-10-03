import JonesRec.Ore.Check.K811.SplitOrder1Class2CommonCached.Points008_010
import JonesRec.Ore.Check.K811.SplitOrder1Class2CommonBase.Inverse
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order1Class2
open JonesRec.Ore.DCurv JonesRec.Ore.Native JonesRec.Ore.Sys
theorem suffix11 : witLoop kk nn LL rv numv denv DD iv gg Di ee 0 11 xx11 ss11 VV11 AA11 = AA11 := by
  rfl
theorem suffix10 : witLoop kk nn LL rv numv denv DD iv gg Di ee 1 10 xx10 ss10 VV10 AA10 = AA11 := by
  rw [witLoop, xpos10, spos10, vpos10, apos10]
  exact suffix11
theorem suffix9 : witLoop kk nn LL rv numv denv DD iv gg Di ee 2 9 xx9 ss9 VV9 AA9 = AA11 := by
  rw [witLoop, xpos9, spos9, vpos9, apos9]
  exact suffix10
theorem suffix8 : witLoop kk nn LL rv numv denv DD iv gg Di ee 3 8 xx8 ss8 VV8 AA8 = AA11 := by
  rw [witLoop, xpos8, spos8, vpos8, apos8]
  exact suffix9
theorem suffix7 : witLoop kk nn LL rv numv denv DD iv gg Di ee 4 7 xx7 ss7 VV7 AA7 = AA11 := by
  rw [witLoop, xpos7, spos7, vpos7, apos7]
  exact suffix8
theorem suffix6 : witLoop kk nn LL rv numv denv DD iv gg Di ee 5 6 xx6 ss6 VV6 AA6 = AA11 := by
  rw [witLoop, xpos6, spos6, vpos6, apos6]
  exact suffix7
theorem suffix5 : witLoop kk nn LL rv numv denv DD iv gg Di ee 6 5 xx5 ss5 VV5 AA5 = AA11 := by
  rw [witLoop, xpos5, spos5, vpos5, apos5]
  exact suffix6
theorem suffix4 : witLoop kk nn LL rv numv denv DD iv gg Di ee 7 4 xx4 ss4 VV4 AA4 = AA11 := by
  rw [witLoop, xpos4, spos4, vpos4, apos4]
  exact suffix5
theorem suffix3 : witLoop kk nn LL rv numv denv DD iv gg Di ee 8 3 xx3 ss3 VV3 AA3 = AA11 := by
  rw [witLoop, xpos3, spos3, vpos3, apos3]
  exact suffix4
theorem suffix2 : witLoop kk nn LL rv numv denv DD iv gg Di ee 9 2 xx2 ss2 VV2 AA2 = AA11 := by
  rw [witLoop, xpos2, spos2, vpos2, apos2]
  exact suffix3
theorem suffix1 : witLoop kk nn LL rv numv denv DD iv gg Di ee 10 1 xx1 ss1 VV1 AA1 = AA11 := by
  rw [witLoop, xpos1, spos1, vpos1, apos1]
  exact suffix2
theorem suffix0 : witLoop kk nn LL rv numv denv DD iv gg Di ee 11 0 xx0 ss0 VV0 AA0 = AA11 := by
  rw [witLoop, xpos0, spos0, vpos0, apos0]
  exact suffix1
theorem witness_rows : witnessML kk nn rv numv denv DD iv gg (ww.x0 : ZMod ww.p) ww.d = AA11 := by
  exact suffix0
#print axioms witness_rows
end JonesRec.Ore.Sys.K811Q2Order1Class2

namespace JonesRec.Ore.Sys.K811Q2Order1Class2
open Matrix
 theorem actual_matrix_2 : w2.actualMatrix c sourceRows =
    Packed811Order1Class2.A.map (Nat.cast : ℕ → ZMod w2.p) := by
  rw [WitHint.actualMatrix, witness_rows]
  decide +kernel
 theorem actual_nonsingular_2 : (w2.actualMatrix c sourceRows).det ≠ 0 := by
   rw [actual_matrix_2]
   exact Packed811Order1Class2.nonsingular
 theorem class_excluded_2 :
    ¬ HasPolySol (specAt 2 JonesRec.Ore.Check.K811.Ahat) c.n c.k
      (c.ratio (List.replicate c.orbits.length 0) w2.t0)
      (DOf c.g c.orbits (List.replicate c.orbits.length 0))
      (c.dcl (List.replicate c.orbits.length 0) w2.t0) := by
   refine not_hasPolySol_of_witSideCheck c (by norm_num [c]) (by decide +kernel)
     (specAt 2 JonesRec.Ore.Check.K811.Ahat) sourceRows ?_ ?_ w2 ?_ side_check_2 actual_nonsingular_2
   · intro i _
     exact JonesRec.Ore.Check.K811.coeff_specAt_Ahat i
   · exact JonesRec.Ore.Check.K811.specAt_lc
   · change Nat.Prime 1078351331; norm_num
 #print axioms class_excluded_2
end JonesRec.Ore.Sys.K811Q2Order1Class2
