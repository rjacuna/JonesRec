import JonesRec.Ore.Check.K811.SharedWeightedClass2.System
import JonesRec.Ore.Check.K811.SharedWeightedClass0.PackBank
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
set_option autoImplicit false
namespace JonesRec.Ore.Sys.K811Q2Order3Class2
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
abbrev ww := w2
abbrev kk := c.k-1
abbrev nn := c.n
abbrev LL := subsL (kk+1) nn
noncomputable abbrev rv : ℕ → ZMod ww.p → ZMod ww.p := fun l y => hornerZ (sourceRows l) y
abbrev gg : ZMod ww.p := (c.g : ℤ)
abbrev numv := ww.numv
abbrev denv := ww.denv
abbrev DD := DvOf ww.p c.g c.orbits (List.replicate c.orbits.length 0)
abbrev iv := invZ ww.p
abbrev Di := iv (DD (ww.x0 : ZMod ww.p))
abbrev ee := orbEL gg ww.d
abbrev packBase := JonesRec.Ore.Sys.K811Q2Order3Class0.packBase
abbrev xx0 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx0
abbrev VV0 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV0
abbrev xx1 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx1
abbrev VV1 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV1
abbrev xx2 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx2
abbrev VV2 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV2
abbrev xx3 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx3
abbrev VV3 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV3
abbrev xx4 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx4
abbrev VV4 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV4
abbrev xx5 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx5
abbrev VV5 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV5
abbrev xx6 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx6
abbrev VV6 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV6
abbrev xx7 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx7
abbrev VV7 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV7
abbrev xx8 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx8
abbrev VV8 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV8
abbrev xx9 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx9
abbrev VV9 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV9
abbrev xx10 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx10
abbrev VV10 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV10
abbrev xx11 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx11
abbrev VV11 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV11
abbrev xx12 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx12
abbrev VV12 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV12
abbrev xx13 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx13
abbrev VV13 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV13
abbrev xx14 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx14
abbrev VV14 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV14
abbrev xx15 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx15
abbrev VV15 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV15
abbrev xx16 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx16
abbrev VV16 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV16
abbrev xx17 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx17
abbrev VV17 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV17
abbrev xx18 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx18
abbrev VV18 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV18
abbrev xx19 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx19
abbrev VV19 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV19
abbrev xx20 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx20
abbrev VV20 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV20
abbrev xx21 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx21
abbrev VV21 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV21
abbrev xx22 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx22
abbrev VV22 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV22
abbrev xx23 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx23
abbrev VV23 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV23
abbrev xx24 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx24
abbrev VV24 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV24
abbrev xx25 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx25
abbrev VV25 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV25
abbrev xx26 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx26
abbrev VV26 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV26
abbrev xx27 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx27
abbrev VV27 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV27
abbrev xx28 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx28
abbrev VV28 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV28
abbrev xx29 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx29
abbrev VV29 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV29
abbrev xx30 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx30
abbrev VV30 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV30
abbrev xx31 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx31
abbrev VV31 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV31
abbrev xx32 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx32
abbrev VV32 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV32
abbrev xx33 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx33
abbrev VV33 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV33
abbrev xx34 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx34
abbrev VV34 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV34
abbrev xx35 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx35
abbrev VV35 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV35
abbrev xx36 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx36
abbrev VV36 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV36
abbrev xx37 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx37
abbrev VV37 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV37
abbrev xx38 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx38
abbrev VV38 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV38
abbrev xx39 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx39
abbrev VV39 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV39
abbrev xx40 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx40
abbrev VV40 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV40
abbrev xx41 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx41
abbrev VV41 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV41
abbrev xx42 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx42
abbrev VV42 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV42
abbrev xx43 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx43
abbrev VV43 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV43
abbrev xx44 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx44
abbrev VV44 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV44
abbrev xx45 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx45
abbrev VV45 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV45
abbrev xx46 : ZMod ww.p := JonesRec.Ore.Sys.K811Q2Order3Class0.xx46
abbrev VV46 : List (List (ZMod ww.p)) := JonesRec.Ore.Sys.K811Q2Order3Class0.VV46
theorem shape0 : Shape LL.length VV0 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape0
theorem xpos0 : xx0 * gg = xx1 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos0
theorem vpos0 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx0).getD l 0) VV0 = VV1 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos0
noncomputable abbrev frameNatRow0 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow0
abbrev framePackedRow0 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow0
abbrev frameRowSum0 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum0
theorem frame_cast0 (i : Fin 66) : (frameNatRow0 i).map (Nat.cast : ℕ → ZMod ww.p) = VV0.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast0 i
theorem frame_pack0 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow0 i) = framePackedRow0 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack0 i
theorem frame_sum0 (i : Fin 66) : (frameNatRow0 i).sum = frameRowSum0 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum0 i
theorem shape1 : Shape LL.length VV1 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape1
theorem xpos1 : xx1 * gg = xx2 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos1
theorem vpos1 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx1).getD l 0) VV1 = VV2 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos1
noncomputable abbrev frameNatRow1 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow1
abbrev framePackedRow1 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow1
abbrev frameRowSum1 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum1
theorem frame_cast1 (i : Fin 66) : (frameNatRow1 i).map (Nat.cast : ℕ → ZMod ww.p) = VV1.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast1 i
theorem frame_pack1 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow1 i) = framePackedRow1 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack1 i
theorem frame_sum1 (i : Fin 66) : (frameNatRow1 i).sum = frameRowSum1 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum1 i
theorem shape2 : Shape LL.length VV2 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape2
theorem xpos2 : xx2 * gg = xx3 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos2
theorem vpos2 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx2).getD l 0) VV2 = VV3 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos2
noncomputable abbrev frameNatRow2 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow2
abbrev framePackedRow2 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow2
abbrev frameRowSum2 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum2
theorem frame_cast2 (i : Fin 66) : (frameNatRow2 i).map (Nat.cast : ℕ → ZMod ww.p) = VV2.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast2 i
theorem frame_pack2 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow2 i) = framePackedRow2 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack2 i
theorem frame_sum2 (i : Fin 66) : (frameNatRow2 i).sum = frameRowSum2 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum2 i
theorem shape3 : Shape LL.length VV3 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape3
theorem xpos3 : xx3 * gg = xx4 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos3
theorem vpos3 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx3).getD l 0) VV3 = VV4 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos3
noncomputable abbrev frameNatRow3 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow3
abbrev framePackedRow3 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow3
abbrev frameRowSum3 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum3
theorem frame_cast3 (i : Fin 66) : (frameNatRow3 i).map (Nat.cast : ℕ → ZMod ww.p) = VV3.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast3 i
theorem frame_pack3 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow3 i) = framePackedRow3 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack3 i
theorem frame_sum3 (i : Fin 66) : (frameNatRow3 i).sum = frameRowSum3 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum3 i
theorem shape4 : Shape LL.length VV4 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape4
theorem xpos4 : xx4 * gg = xx5 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos4
theorem vpos4 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx4).getD l 0) VV4 = VV5 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos4
noncomputable abbrev frameNatRow4 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow4
abbrev framePackedRow4 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow4
abbrev frameRowSum4 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum4
theorem frame_cast4 (i : Fin 66) : (frameNatRow4 i).map (Nat.cast : ℕ → ZMod ww.p) = VV4.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast4 i
theorem frame_pack4 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow4 i) = framePackedRow4 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack4 i
theorem frame_sum4 (i : Fin 66) : (frameNatRow4 i).sum = frameRowSum4 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum4 i
theorem shape5 : Shape LL.length VV5 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape5
theorem xpos5 : xx5 * gg = xx6 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos5
theorem vpos5 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx5).getD l 0) VV5 = VV6 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos5
noncomputable abbrev frameNatRow5 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow5
abbrev framePackedRow5 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow5
abbrev frameRowSum5 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum5
theorem frame_cast5 (i : Fin 66) : (frameNatRow5 i).map (Nat.cast : ℕ → ZMod ww.p) = VV5.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast5 i
theorem frame_pack5 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow5 i) = framePackedRow5 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack5 i
theorem frame_sum5 (i : Fin 66) : (frameNatRow5 i).sum = frameRowSum5 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum5 i
theorem shape6 : Shape LL.length VV6 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape6
theorem xpos6 : xx6 * gg = xx7 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos6
theorem vpos6 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx6).getD l 0) VV6 = VV7 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos6
noncomputable abbrev frameNatRow6 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow6
abbrev framePackedRow6 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow6
abbrev frameRowSum6 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum6
theorem frame_cast6 (i : Fin 66) : (frameNatRow6 i).map (Nat.cast : ℕ → ZMod ww.p) = VV6.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast6 i
theorem frame_pack6 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow6 i) = framePackedRow6 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack6 i
theorem frame_sum6 (i : Fin 66) : (frameNatRow6 i).sum = frameRowSum6 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum6 i
theorem shape7 : Shape LL.length VV7 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape7
theorem xpos7 : xx7 * gg = xx8 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos7
theorem vpos7 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx7).getD l 0) VV7 = VV8 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos7
noncomputable abbrev frameNatRow7 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow7
abbrev framePackedRow7 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow7
abbrev frameRowSum7 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum7
theorem frame_cast7 (i : Fin 66) : (frameNatRow7 i).map (Nat.cast : ℕ → ZMod ww.p) = VV7.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast7 i
theorem frame_pack7 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow7 i) = framePackedRow7 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack7 i
theorem frame_sum7 (i : Fin 66) : (frameNatRow7 i).sum = frameRowSum7 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum7 i
theorem shape8 : Shape LL.length VV8 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape8
theorem xpos8 : xx8 * gg = xx9 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos8
theorem vpos8 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx8).getD l 0) VV8 = VV9 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos8
noncomputable abbrev frameNatRow8 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow8
abbrev framePackedRow8 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow8
abbrev frameRowSum8 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum8
theorem frame_cast8 (i : Fin 66) : (frameNatRow8 i).map (Nat.cast : ℕ → ZMod ww.p) = VV8.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast8 i
theorem frame_pack8 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow8 i) = framePackedRow8 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack8 i
theorem frame_sum8 (i : Fin 66) : (frameNatRow8 i).sum = frameRowSum8 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum8 i
theorem shape9 : Shape LL.length VV9 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape9
theorem xpos9 : xx9 * gg = xx10 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos9
theorem vpos9 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx9).getD l 0) VV9 = VV10 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos9
noncomputable abbrev frameNatRow9 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow9
abbrev framePackedRow9 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow9
abbrev frameRowSum9 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum9
theorem frame_cast9 (i : Fin 66) : (frameNatRow9 i).map (Nat.cast : ℕ → ZMod ww.p) = VV9.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast9 i
theorem frame_pack9 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow9 i) = framePackedRow9 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack9 i
theorem frame_sum9 (i : Fin 66) : (frameNatRow9 i).sum = frameRowSum9 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum9 i
theorem shape10 : Shape LL.length VV10 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape10
theorem xpos10 : xx10 * gg = xx11 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos10
theorem vpos10 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx10).getD l 0) VV10 = VV11 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos10
noncomputable abbrev frameNatRow10 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow10
abbrev framePackedRow10 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow10
abbrev frameRowSum10 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum10
theorem frame_cast10 (i : Fin 66) : (frameNatRow10 i).map (Nat.cast : ℕ → ZMod ww.p) = VV10.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast10 i
theorem frame_pack10 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow10 i) = framePackedRow10 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack10 i
theorem frame_sum10 (i : Fin 66) : (frameNatRow10 i).sum = frameRowSum10 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum10 i
theorem shape11 : Shape LL.length VV11 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape11
theorem xpos11 : xx11 * gg = xx12 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos11
theorem vpos11 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx11).getD l 0) VV11 = VV12 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos11
noncomputable abbrev frameNatRow11 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow11
abbrev framePackedRow11 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow11
abbrev frameRowSum11 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum11
theorem frame_cast11 (i : Fin 66) : (frameNatRow11 i).map (Nat.cast : ℕ → ZMod ww.p) = VV11.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast11 i
theorem frame_pack11 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow11 i) = framePackedRow11 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack11 i
theorem frame_sum11 (i : Fin 66) : (frameNatRow11 i).sum = frameRowSum11 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum11 i
theorem shape12 : Shape LL.length VV12 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape12
theorem xpos12 : xx12 * gg = xx13 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos12
theorem vpos12 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx12).getD l 0) VV12 = VV13 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos12
noncomputable abbrev frameNatRow12 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow12
abbrev framePackedRow12 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow12
abbrev frameRowSum12 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum12
theorem frame_cast12 (i : Fin 66) : (frameNatRow12 i).map (Nat.cast : ℕ → ZMod ww.p) = VV12.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast12 i
theorem frame_pack12 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow12 i) = framePackedRow12 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack12 i
theorem frame_sum12 (i : Fin 66) : (frameNatRow12 i).sum = frameRowSum12 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum12 i
theorem shape13 : Shape LL.length VV13 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape13
theorem xpos13 : xx13 * gg = xx14 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos13
theorem vpos13 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx13).getD l 0) VV13 = VV14 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos13
noncomputable abbrev frameNatRow13 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow13
abbrev framePackedRow13 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow13
abbrev frameRowSum13 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum13
theorem frame_cast13 (i : Fin 66) : (frameNatRow13 i).map (Nat.cast : ℕ → ZMod ww.p) = VV13.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast13 i
theorem frame_pack13 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow13 i) = framePackedRow13 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack13 i
theorem frame_sum13 (i : Fin 66) : (frameNatRow13 i).sum = frameRowSum13 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum13 i
theorem shape14 : Shape LL.length VV14 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape14
theorem xpos14 : xx14 * gg = xx15 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos14
theorem vpos14 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx14).getD l 0) VV14 = VV15 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos14
noncomputable abbrev frameNatRow14 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow14
abbrev framePackedRow14 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow14
abbrev frameRowSum14 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum14
theorem frame_cast14 (i : Fin 66) : (frameNatRow14 i).map (Nat.cast : ℕ → ZMod ww.p) = VV14.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast14 i
theorem frame_pack14 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow14 i) = framePackedRow14 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack14 i
theorem frame_sum14 (i : Fin 66) : (frameNatRow14 i).sum = frameRowSum14 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum14 i
theorem shape15 : Shape LL.length VV15 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape15
theorem xpos15 : xx15 * gg = xx16 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos15
theorem vpos15 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx15).getD l 0) VV15 = VV16 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos15
noncomputable abbrev frameNatRow15 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow15
abbrev framePackedRow15 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow15
abbrev frameRowSum15 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum15
theorem frame_cast15 (i : Fin 66) : (frameNatRow15 i).map (Nat.cast : ℕ → ZMod ww.p) = VV15.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast15 i
theorem frame_pack15 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow15 i) = framePackedRow15 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack15 i
theorem frame_sum15 (i : Fin 66) : (frameNatRow15 i).sum = frameRowSum15 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum15 i
theorem shape16 : Shape LL.length VV16 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape16
theorem xpos16 : xx16 * gg = xx17 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos16
theorem vpos16 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx16).getD l 0) VV16 = VV17 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos16
noncomputable abbrev frameNatRow16 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow16
abbrev framePackedRow16 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow16
abbrev frameRowSum16 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum16
theorem frame_cast16 (i : Fin 66) : (frameNatRow16 i).map (Nat.cast : ℕ → ZMod ww.p) = VV16.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast16 i
theorem frame_pack16 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow16 i) = framePackedRow16 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack16 i
theorem frame_sum16 (i : Fin 66) : (frameNatRow16 i).sum = frameRowSum16 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum16 i
theorem shape17 : Shape LL.length VV17 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape17
theorem xpos17 : xx17 * gg = xx18 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos17
theorem vpos17 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx17).getD l 0) VV17 = VV18 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos17
noncomputable abbrev frameNatRow17 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow17
abbrev framePackedRow17 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow17
abbrev frameRowSum17 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum17
theorem frame_cast17 (i : Fin 66) : (frameNatRow17 i).map (Nat.cast : ℕ → ZMod ww.p) = VV17.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast17 i
theorem frame_pack17 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow17 i) = framePackedRow17 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack17 i
theorem frame_sum17 (i : Fin 66) : (frameNatRow17 i).sum = frameRowSum17 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum17 i
theorem shape18 : Shape LL.length VV18 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape18
theorem xpos18 : xx18 * gg = xx19 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos18
theorem vpos18 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx18).getD l 0) VV18 = VV19 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos18
noncomputable abbrev frameNatRow18 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow18
abbrev framePackedRow18 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow18
abbrev frameRowSum18 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum18
theorem frame_cast18 (i : Fin 66) : (frameNatRow18 i).map (Nat.cast : ℕ → ZMod ww.p) = VV18.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast18 i
theorem frame_pack18 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow18 i) = framePackedRow18 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack18 i
theorem frame_sum18 (i : Fin 66) : (frameNatRow18 i).sum = frameRowSum18 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum18 i
theorem shape19 : Shape LL.length VV19 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape19
theorem xpos19 : xx19 * gg = xx20 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos19
theorem vpos19 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx19).getD l 0) VV19 = VV20 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos19
noncomputable abbrev frameNatRow19 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow19
abbrev framePackedRow19 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow19
abbrev frameRowSum19 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum19
theorem frame_cast19 (i : Fin 66) : (frameNatRow19 i).map (Nat.cast : ℕ → ZMod ww.p) = VV19.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast19 i
theorem frame_pack19 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow19 i) = framePackedRow19 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack19 i
theorem frame_sum19 (i : Fin 66) : (frameNatRow19 i).sum = frameRowSum19 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum19 i
theorem shape20 : Shape LL.length VV20 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape20
theorem xpos20 : xx20 * gg = xx21 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos20
theorem vpos20 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx20).getD l 0) VV20 = VV21 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos20
noncomputable abbrev frameNatRow20 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow20
abbrev framePackedRow20 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow20
abbrev frameRowSum20 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum20
theorem frame_cast20 (i : Fin 66) : (frameNatRow20 i).map (Nat.cast : ℕ → ZMod ww.p) = VV20.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast20 i
theorem frame_pack20 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow20 i) = framePackedRow20 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack20 i
theorem frame_sum20 (i : Fin 66) : (frameNatRow20 i).sum = frameRowSum20 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum20 i
theorem shape21 : Shape LL.length VV21 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape21
theorem xpos21 : xx21 * gg = xx22 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos21
theorem vpos21 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx21).getD l 0) VV21 = VV22 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos21
noncomputable abbrev frameNatRow21 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow21
abbrev framePackedRow21 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow21
abbrev frameRowSum21 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum21
theorem frame_cast21 (i : Fin 66) : (frameNatRow21 i).map (Nat.cast : ℕ → ZMod ww.p) = VV21.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast21 i
theorem frame_pack21 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow21 i) = framePackedRow21 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack21 i
theorem frame_sum21 (i : Fin 66) : (frameNatRow21 i).sum = frameRowSum21 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum21 i
theorem shape22 : Shape LL.length VV22 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape22
theorem xpos22 : xx22 * gg = xx23 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos22
theorem vpos22 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx22).getD l 0) VV22 = VV23 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos22
noncomputable abbrev frameNatRow22 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow22
abbrev framePackedRow22 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow22
abbrev frameRowSum22 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum22
theorem frame_cast22 (i : Fin 66) : (frameNatRow22 i).map (Nat.cast : ℕ → ZMod ww.p) = VV22.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast22 i
theorem frame_pack22 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow22 i) = framePackedRow22 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack22 i
theorem frame_sum22 (i : Fin 66) : (frameNatRow22 i).sum = frameRowSum22 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum22 i
theorem shape23 : Shape LL.length VV23 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape23
theorem xpos23 : xx23 * gg = xx24 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos23
theorem vpos23 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx23).getD l 0) VV23 = VV24 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos23
noncomputable abbrev frameNatRow23 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow23
abbrev framePackedRow23 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow23
abbrev frameRowSum23 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum23
theorem frame_cast23 (i : Fin 66) : (frameNatRow23 i).map (Nat.cast : ℕ → ZMod ww.p) = VV23.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast23 i
theorem frame_pack23 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow23 i) = framePackedRow23 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack23 i
theorem frame_sum23 (i : Fin 66) : (frameNatRow23 i).sum = frameRowSum23 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum23 i
theorem shape24 : Shape LL.length VV24 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape24
theorem xpos24 : xx24 * gg = xx25 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos24
theorem vpos24 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx24).getD l 0) VV24 = VV25 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos24
noncomputable abbrev frameNatRow24 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow24
abbrev framePackedRow24 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow24
abbrev frameRowSum24 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum24
theorem frame_cast24 (i : Fin 66) : (frameNatRow24 i).map (Nat.cast : ℕ → ZMod ww.p) = VV24.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast24 i
theorem frame_pack24 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow24 i) = framePackedRow24 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack24 i
theorem frame_sum24 (i : Fin 66) : (frameNatRow24 i).sum = frameRowSum24 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum24 i
theorem shape25 : Shape LL.length VV25 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape25
theorem xpos25 : xx25 * gg = xx26 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos25
theorem vpos25 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx25).getD l 0) VV25 = VV26 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos25
noncomputable abbrev frameNatRow25 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow25
abbrev framePackedRow25 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow25
abbrev frameRowSum25 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum25
theorem frame_cast25 (i : Fin 66) : (frameNatRow25 i).map (Nat.cast : ℕ → ZMod ww.p) = VV25.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast25 i
theorem frame_pack25 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow25 i) = framePackedRow25 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack25 i
theorem frame_sum25 (i : Fin 66) : (frameNatRow25 i).sum = frameRowSum25 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum25 i
theorem shape26 : Shape LL.length VV26 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape26
theorem xpos26 : xx26 * gg = xx27 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos26
theorem vpos26 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx26).getD l 0) VV26 = VV27 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos26
noncomputable abbrev frameNatRow26 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow26
abbrev framePackedRow26 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow26
abbrev frameRowSum26 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum26
theorem frame_cast26 (i : Fin 66) : (frameNatRow26 i).map (Nat.cast : ℕ → ZMod ww.p) = VV26.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast26 i
theorem frame_pack26 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow26 i) = framePackedRow26 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack26 i
theorem frame_sum26 (i : Fin 66) : (frameNatRow26 i).sum = frameRowSum26 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum26 i
theorem shape27 : Shape LL.length VV27 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape27
theorem xpos27 : xx27 * gg = xx28 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos27
theorem vpos27 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx27).getD l 0) VV27 = VV28 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos27
noncomputable abbrev frameNatRow27 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow27
abbrev framePackedRow27 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow27
abbrev frameRowSum27 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum27
theorem frame_cast27 (i : Fin 66) : (frameNatRow27 i).map (Nat.cast : ℕ → ZMod ww.p) = VV27.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast27 i
theorem frame_pack27 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow27 i) = framePackedRow27 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack27 i
theorem frame_sum27 (i : Fin 66) : (frameNatRow27 i).sum = frameRowSum27 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum27 i
theorem shape28 : Shape LL.length VV28 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape28
theorem xpos28 : xx28 * gg = xx29 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos28
theorem vpos28 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx28).getD l 0) VV28 = VV29 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos28
noncomputable abbrev frameNatRow28 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow28
abbrev framePackedRow28 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow28
abbrev frameRowSum28 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum28
theorem frame_cast28 (i : Fin 66) : (frameNatRow28 i).map (Nat.cast : ℕ → ZMod ww.p) = VV28.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast28 i
theorem frame_pack28 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow28 i) = framePackedRow28 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack28 i
theorem frame_sum28 (i : Fin 66) : (frameNatRow28 i).sum = frameRowSum28 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum28 i
theorem shape29 : Shape LL.length VV29 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape29
theorem xpos29 : xx29 * gg = xx30 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos29
theorem vpos29 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx29).getD l 0) VV29 = VV30 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos29
noncomputable abbrev frameNatRow29 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow29
abbrev framePackedRow29 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow29
abbrev frameRowSum29 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum29
theorem frame_cast29 (i : Fin 66) : (frameNatRow29 i).map (Nat.cast : ℕ → ZMod ww.p) = VV29.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast29 i
theorem frame_pack29 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow29 i) = framePackedRow29 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack29 i
theorem frame_sum29 (i : Fin 66) : (frameNatRow29 i).sum = frameRowSum29 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum29 i
theorem shape30 : Shape LL.length VV30 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape30
theorem xpos30 : xx30 * gg = xx31 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos30
theorem vpos30 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx30).getD l 0) VV30 = VV31 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos30
noncomputable abbrev frameNatRow30 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow30
abbrev framePackedRow30 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow30
abbrev frameRowSum30 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum30
theorem frame_cast30 (i : Fin 66) : (frameNatRow30 i).map (Nat.cast : ℕ → ZMod ww.p) = VV30.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast30 i
theorem frame_pack30 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow30 i) = framePackedRow30 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack30 i
theorem frame_sum30 (i : Fin 66) : (frameNatRow30 i).sum = frameRowSum30 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum30 i
theorem shape31 : Shape LL.length VV31 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape31
theorem xpos31 : xx31 * gg = xx32 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos31
theorem vpos31 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx31).getD l 0) VV31 = VV32 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos31
noncomputable abbrev frameNatRow31 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow31
abbrev framePackedRow31 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow31
abbrev frameRowSum31 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum31
theorem frame_cast31 (i : Fin 66) : (frameNatRow31 i).map (Nat.cast : ℕ → ZMod ww.p) = VV31.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast31 i
theorem frame_pack31 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow31 i) = framePackedRow31 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack31 i
theorem frame_sum31 (i : Fin 66) : (frameNatRow31 i).sum = frameRowSum31 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum31 i
theorem shape32 : Shape LL.length VV32 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape32
theorem xpos32 : xx32 * gg = xx33 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos32
theorem vpos32 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx32).getD l 0) VV32 = VV33 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos32
noncomputable abbrev frameNatRow32 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow32
abbrev framePackedRow32 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow32
abbrev frameRowSum32 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum32
theorem frame_cast32 (i : Fin 66) : (frameNatRow32 i).map (Nat.cast : ℕ → ZMod ww.p) = VV32.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast32 i
theorem frame_pack32 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow32 i) = framePackedRow32 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack32 i
theorem frame_sum32 (i : Fin 66) : (frameNatRow32 i).sum = frameRowSum32 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum32 i
theorem shape33 : Shape LL.length VV33 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape33
theorem xpos33 : xx33 * gg = xx34 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos33
theorem vpos33 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx33).getD l 0) VV33 = VV34 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos33
noncomputable abbrev frameNatRow33 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow33
abbrev framePackedRow33 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow33
abbrev frameRowSum33 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum33
theorem frame_cast33 (i : Fin 66) : (frameNatRow33 i).map (Nat.cast : ℕ → ZMod ww.p) = VV33.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast33 i
theorem frame_pack33 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow33 i) = framePackedRow33 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack33 i
theorem frame_sum33 (i : Fin 66) : (frameNatRow33 i).sum = frameRowSum33 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum33 i
theorem shape34 : Shape LL.length VV34 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape34
theorem xpos34 : xx34 * gg = xx35 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos34
theorem vpos34 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx34).getD l 0) VV34 = VV35 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos34
noncomputable abbrev frameNatRow34 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow34
abbrev framePackedRow34 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow34
abbrev frameRowSum34 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum34
theorem frame_cast34 (i : Fin 66) : (frameNatRow34 i).map (Nat.cast : ℕ → ZMod ww.p) = VV34.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast34 i
theorem frame_pack34 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow34 i) = framePackedRow34 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack34 i
theorem frame_sum34 (i : Fin 66) : (frameNatRow34 i).sum = frameRowSum34 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum34 i
theorem shape35 : Shape LL.length VV35 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape35
theorem xpos35 : xx35 * gg = xx36 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos35
theorem vpos35 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx35).getD l 0) VV35 = VV36 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos35
noncomputable abbrev frameNatRow35 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow35
abbrev framePackedRow35 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow35
abbrev frameRowSum35 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum35
theorem frame_cast35 (i : Fin 66) : (frameNatRow35 i).map (Nat.cast : ℕ → ZMod ww.p) = VV35.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast35 i
theorem frame_pack35 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow35 i) = framePackedRow35 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack35 i
theorem frame_sum35 (i : Fin 66) : (frameNatRow35 i).sum = frameRowSum35 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum35 i
theorem shape36 : Shape LL.length VV36 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape36
theorem xpos36 : xx36 * gg = xx37 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos36
theorem vpos36 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx36).getD l 0) VV36 = VV37 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos36
noncomputable abbrev frameNatRow36 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow36
abbrev framePackedRow36 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow36
abbrev frameRowSum36 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum36
theorem frame_cast36 (i : Fin 66) : (frameNatRow36 i).map (Nat.cast : ℕ → ZMod ww.p) = VV36.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast36 i
theorem frame_pack36 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow36 i) = framePackedRow36 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack36 i
theorem frame_sum36 (i : Fin 66) : (frameNatRow36 i).sum = frameRowSum36 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum36 i
theorem shape37 : Shape LL.length VV37 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape37
theorem xpos37 : xx37 * gg = xx38 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos37
theorem vpos37 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx37).getD l 0) VV37 = VV38 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos37
noncomputable abbrev frameNatRow37 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow37
abbrev framePackedRow37 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow37
abbrev frameRowSum37 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum37
theorem frame_cast37 (i : Fin 66) : (frameNatRow37 i).map (Nat.cast : ℕ → ZMod ww.p) = VV37.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast37 i
theorem frame_pack37 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow37 i) = framePackedRow37 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack37 i
theorem frame_sum37 (i : Fin 66) : (frameNatRow37 i).sum = frameRowSum37 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum37 i
theorem shape38 : Shape LL.length VV38 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape38
theorem xpos38 : xx38 * gg = xx39 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos38
theorem vpos38 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx38).getD l 0) VV38 = VV39 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos38
noncomputable abbrev frameNatRow38 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow38
abbrev framePackedRow38 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow38
abbrev frameRowSum38 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum38
theorem frame_cast38 (i : Fin 66) : (frameNatRow38 i).map (Nat.cast : ℕ → ZMod ww.p) = VV38.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast38 i
theorem frame_pack38 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow38 i) = framePackedRow38 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack38 i
theorem frame_sum38 (i : Fin 66) : (frameNatRow38 i).sum = frameRowSum38 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum38 i
theorem shape39 : Shape LL.length VV39 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape39
theorem xpos39 : xx39 * gg = xx40 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos39
theorem vpos39 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx39).getD l 0) VV39 = VV40 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos39
noncomputable abbrev frameNatRow39 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow39
abbrev framePackedRow39 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow39
abbrev frameRowSum39 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum39
theorem frame_cast39 (i : Fin 66) : (frameNatRow39 i).map (Nat.cast : ℕ → ZMod ww.p) = VV39.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast39 i
theorem frame_pack39 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow39 i) = framePackedRow39 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack39 i
theorem frame_sum39 (i : Fin 66) : (frameNatRow39 i).sum = frameRowSum39 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum39 i
theorem shape40 : Shape LL.length VV40 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape40
theorem xpos40 : xx40 * gg = xx41 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos40
theorem vpos40 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx40).getD l 0) VV40 = VV41 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos40
noncomputable abbrev frameNatRow40 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow40
abbrev framePackedRow40 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow40
abbrev frameRowSum40 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum40
theorem frame_cast40 (i : Fin 66) : (frameNatRow40 i).map (Nat.cast : ℕ → ZMod ww.p) = VV40.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast40 i
theorem frame_pack40 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow40 i) = framePackedRow40 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack40 i
theorem frame_sum40 (i : Fin 66) : (frameNatRow40 i).sum = frameRowSum40 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum40 i
theorem shape41 : Shape LL.length VV41 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape41
theorem xpos41 : xx41 * gg = xx42 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos41
theorem vpos41 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx41).getD l 0) VV41 = VV42 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos41
noncomputable abbrev frameNatRow41 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow41
abbrev framePackedRow41 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow41
abbrev frameRowSum41 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum41
theorem frame_cast41 (i : Fin 66) : (frameNatRow41 i).map (Nat.cast : ℕ → ZMod ww.p) = VV41.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast41 i
theorem frame_pack41 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow41 i) = framePackedRow41 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack41 i
theorem frame_sum41 (i : Fin 66) : (frameNatRow41 i).sum = frameRowSum41 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum41 i
theorem shape42 : Shape LL.length VV42 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape42
theorem xpos42 : xx42 * gg = xx43 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos42
theorem vpos42 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx42).getD l 0) VV42 = VV43 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos42
noncomputable abbrev frameNatRow42 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow42
abbrev framePackedRow42 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow42
abbrev frameRowSum42 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum42
theorem frame_cast42 (i : Fin 66) : (frameNatRow42 i).map (Nat.cast : ℕ → ZMod ww.p) = VV42.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast42 i
theorem frame_pack42 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow42 i) = framePackedRow42 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack42 i
theorem frame_sum42 (i : Fin 66) : (frameNatRow42 i).sum = frameRowSum42 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum42 i
theorem shape43 : Shape LL.length VV43 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape43
theorem xpos43 : xx43 * gg = xx44 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos43
theorem vpos43 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx43).getD l 0) VV43 = VV44 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos43
noncomputable abbrev frameNatRow43 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow43
abbrev framePackedRow43 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow43
abbrev frameRowSum43 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum43
theorem frame_cast43 (i : Fin 66) : (frameNatRow43 i).map (Nat.cast : ℕ → ZMod ww.p) = VV43.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast43 i
theorem frame_pack43 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow43 i) = framePackedRow43 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack43 i
theorem frame_sum43 (i : Fin 66) : (frameNatRow43 i).sum = frameRowSum43 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum43 i
theorem shape44 : Shape LL.length VV44 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape44
theorem xpos44 : xx44 * gg = xx45 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos44
theorem vpos44 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx44).getD l 0) VV44 = VV45 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos44
noncomputable abbrev frameNatRow44 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow44
abbrev framePackedRow44 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow44
abbrev frameRowSum44 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum44
theorem frame_cast44 (i : Fin 66) : (frameNatRow44 i).map (Nat.cast : ℕ → ZMod ww.p) = VV44.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast44 i
theorem frame_pack44 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow44 i) = framePackedRow44 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack44 i
theorem frame_sum44 (i : Fin 66) : (frameNatRow44 i).sum = frameRowSum44 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum44 i
theorem shape45 : Shape LL.length VV45 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape45
theorem xpos45 : xx45 * gg = xx46 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.xpos45
theorem vpos45 : mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx45).getD l 0) VV45 = VV46 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.vpos45
noncomputable abbrev frameNatRow45 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameNatRow45
abbrev framePackedRow45 := JonesRec.Ore.Sys.K811Q2Order3Class0.framePackedRow45
abbrev frameRowSum45 := JonesRec.Ore.Sys.K811Q2Order3Class0.frameRowSum45
theorem frame_cast45 (i : Fin 66) : (frameNatRow45 i).map (Nat.cast : ℕ → ZMod ww.p) = VV45.getD i.val [] := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_cast45 i
theorem frame_pack45 (i : Fin 66) : Nat.ofDigits packBase (frameNatRow45 i) = framePackedRow45 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_pack45 i
theorem frame_sum45 (i : Fin 66) : (frameNatRow45 i).sum = frameRowSum45 i := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.frame_sum45 i
theorem shape46 : Shape LL.length VV46 := by exact JonesRec.Ore.Sys.K811Q2Order3Class0.shape46
end JonesRec.Ore.Sys.K811Q2Order3Class2
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.vpos0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.vpos45
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.frame_cast0
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.frame_pack45
