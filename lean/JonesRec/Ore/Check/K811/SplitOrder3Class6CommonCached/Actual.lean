import JonesRec.Ore.Check.K811.SplitOrder3Class6CommonCached.Points003_003
import JonesRec.Ore.Check.K811.SplitOrder3Class6CommonBase.Inverse
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class6
open JonesRec.Ore.DCurv JonesRec.Ore.Native JonesRec.Ore.Sys
theorem suffix4 : witLoop kk nn LL rv numv denv DD iv gg Di ee 0 4 xx4 ss4 VV4 AA4 = AA4 := by
  rfl
theorem suffix3 : witLoop kk nn LL rv numv denv DD iv gg Di ee 1 3 xx3 ss3 VV3 AA3 = AA4 := by
  rw [witLoop, xpos3, spos3, vpos3, apos3]
  exact suffix4
theorem suffix2 : witLoop kk nn LL rv numv denv DD iv gg Di ee 2 2 xx2 ss2 VV2 AA2 = AA4 := by
  rw [witLoop, xpos2, spos2, vpos2, apos2]
  exact suffix3
theorem suffix1 : witLoop kk nn LL rv numv denv DD iv gg Di ee 3 1 xx1 ss1 VV1 AA1 = AA4 := by
  rw [witLoop, xpos1, spos1, vpos1, apos1]
  exact suffix2
theorem suffix0 : witLoop kk nn LL rv numv denv DD iv gg Di ee 4 0 xx0 ss0 VV0 AA0 = AA4 := by
  rw [witLoop, xpos0, spos0, vpos0, apos0]
  exact suffix1
theorem witness_rows : witnessML kk nn rv numv denv DD iv gg (ww.x0 : ZMod ww.p) ww.d = AA4 := by
  exact suffix0
#print axioms witness_rows
end JonesRec.Ore.Sys.K811Q2Order3Class6

namespace JonesRec.Ore.Sys.K811Q2Order3Class6
open Matrix
 theorem actual_matrix_6 : w6.actualMatrix c sourceRows =
    Packed811Order3Class6.A.map (Nat.cast : ℕ → ZMod w6.p) := by
  rw [WitHint.actualMatrix, witness_rows]
  decide +kernel
 theorem actual_nonsingular_6 : (w6.actualMatrix c sourceRows).det ≠ 0 := by
   rw [actual_matrix_6]
   exact Packed811Order3Class6.nonsingular
 theorem class_excluded_6 :
    ¬ HasPolySol (JonesRec.Ore.Check.K811.Rop) c.n c.k
      (c.ratio (List.replicate c.orbits.length 0) w6.t0)
      (DOf c.g c.orbits (List.replicate c.orbits.length 0))
      (c.dcl (List.replicate c.orbits.length 0) w6.t0) := by
   refine not_hasPolySol_of_witSideCheck c (by norm_num [c]) (by decide +kernel)
     (JonesRec.Ore.Check.K811.Rop) sourceRows ?_ ?_ w6 ?_ side_check_6 actual_nonsingular_6
   · intro i _
     exact JonesRec.Ore.Check.K811.coeff_Rop i
   · exact JonesRec.Ore.Check.K811.Rop_exactOrd.2
   · change Nat.Prime 1074134489; norm_num
 #print axioms class_excluded_6
end JonesRec.Ore.Sys.K811Q2Order3Class6
