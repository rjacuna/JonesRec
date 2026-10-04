import JonesRec.Ore.Check.K811.SharedWeightedClass2.Weights.Weight45
import JonesRec.Ore.Sys.WitnessWeightedFinite
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Sys.K811Q2Order3Class2
open JonesRec.Ore.Sys JonesRec.Ore.Native JonesRec.Ore.DCurv
noncomputable def xs (j : ℕ) : ZMod ww.p := [xx0, xx1, xx2, xx3, xx4, xx5, xx6, xx7, xx8, xx9, xx10, xx11, xx12, xx13, xx14, xx15, xx16, xx17, xx18, xx19, xx20, xx21, xx22, xx23, xx24, xx25, xx26, xx27, xx28, xx29, xx30, xx31, xx32, xx33, xx34, xx35, xx36, xx37, xx38, xx39, xx40, xx41, xx42, xx43, xx44, xx45, xx46].getD j 0
noncomputable def ss (j : ℕ) : ZMod ww.p := [ss0, ss1, ss2, ss3, ss4, ss5, ss6, ss7, ss8, ss9, ss10, ss11, ss12, ss13, ss14, ss15, ss16, ss17, ss18, ss19, ss20, ss21, ss22, ss23, ss24, ss25, ss26, ss27, ss28, ss29, ss30, ss31, ss32, ss33, ss34, ss35, ss36, ss37, ss38, ss39, ss40, ss41, ss42, ss43, ss44, ss45, ss46].getD j 0
noncomputable def frames (j : ℕ) : List (List (ZMod ww.p)) := [VV0, VV1, VV2, VV3, VV4, VV5, VV6, VV7, VV8, VV9, VV10, VV11, VV12, VV13, VV14, VV15, VV16, VV17, VV18, VV19, VV20, VV21, VV22, VV23, VV24, VV25, VV26, VV27, VV28, VV29, VV30, VV31, VV32, VV33, VV34, VV35, VV36, VV37, VV38, VV39, VV40, VV41, VV42, VV43, VV44, VV45, VV46].getD j []
noncomputable def weights (j : ℕ) : ZMod ww.p := [(weightNat0 : ZMod ww.p), (weightNat1 : ZMod ww.p), (weightNat2 : ZMod ww.p), (weightNat3 : ZMod ww.p), (weightNat4 : ZMod ww.p), (weightNat5 : ZMod ww.p), (weightNat6 : ZMod ww.p), (weightNat7 : ZMod ww.p), (weightNat8 : ZMod ww.p), (weightNat9 : ZMod ww.p), (weightNat10 : ZMod ww.p), (weightNat11 : ZMod ww.p), (weightNat12 : ZMod ww.p), (weightNat13 : ZMod ww.p), (weightNat14 : ZMod ww.p), (weightNat15 : ZMod ww.p), (weightNat16 : ZMod ww.p), (weightNat17 : ZMod ww.p), (weightNat18 : ZMod ww.p), (weightNat19 : ZMod ww.p), (weightNat20 : ZMod ww.p), (weightNat21 : ZMod ww.p), (weightNat22 : ZMod ww.p), (weightNat23 : ZMod ww.p), (weightNat24 : ZMod ww.p), (weightNat25 : ZMod ww.p), (weightNat26 : ZMod ww.p), (weightNat27 : ZMod ww.p), (weightNat28 : ZMod ww.p), (weightNat29 : ZMod ww.p), (weightNat30 : ZMod ww.p), (weightNat31 : ZMod ww.p), (weightNat32 : ZMod ww.p), (weightNat33 : ZMod ww.p), (weightNat34 : ZMod ww.p), (weightNat35 : ZMod ww.p), (weightNat36 : ZMod ww.p), (weightNat37 : ZMod ww.p), (weightNat38 : ZMod ww.p), (weightNat39 : ZMod ww.p), (weightNat40 : ZMod ww.p), (weightNat41 : ZMod ww.p), (weightNat42 : ZMod ww.p), (weightNat43 : ZMod ww.p), (weightNat44 : ZMod ww.p), (weightNat45 : ZMod ww.p)].getD j 0
theorem all_x : ∀ j, j < 46 → xs j * gg = xs (j+1) := by
  have hf : ∀ j : Fin 46, xs j * gg = xs (j+1) := by
    intro j
    fin_cases j
    · change xx0 * gg = xx1
      exact xpos0
    · change xx1 * gg = xx2
      exact xpos1
    · change xx2 * gg = xx3
      exact xpos2
    · change xx3 * gg = xx4
      exact xpos3
    · change xx4 * gg = xx5
      exact xpos4
    · change xx5 * gg = xx6
      exact xpos5
    · change xx6 * gg = xx7
      exact xpos6
    · change xx7 * gg = xx8
      exact xpos7
    · change xx8 * gg = xx9
      exact xpos8
    · change xx9 * gg = xx10
      exact xpos9
    · change xx10 * gg = xx11
      exact xpos10
    · change xx11 * gg = xx12
      exact xpos11
    · change xx12 * gg = xx13
      exact xpos12
    · change xx13 * gg = xx14
      exact xpos13
    · change xx14 * gg = xx15
      exact xpos14
    · change xx15 * gg = xx16
      exact xpos15
    · change xx16 * gg = xx17
      exact xpos16
    · change xx17 * gg = xx18
      exact xpos17
    · change xx18 * gg = xx19
      exact xpos18
    · change xx19 * gg = xx20
      exact xpos19
    · change xx20 * gg = xx21
      exact xpos20
    · change xx21 * gg = xx22
      exact xpos21
    · change xx22 * gg = xx23
      exact xpos22
    · change xx23 * gg = xx24
      exact xpos23
    · change xx24 * gg = xx25
      exact xpos24
    · change xx25 * gg = xx26
      exact xpos25
    · change xx26 * gg = xx27
      exact xpos26
    · change xx27 * gg = xx28
      exact xpos27
    · change xx28 * gg = xx29
      exact xpos28
    · change xx29 * gg = xx30
      exact xpos29
    · change xx30 * gg = xx31
      exact xpos30
    · change xx31 * gg = xx32
      exact xpos31
    · change xx32 * gg = xx33
      exact xpos32
    · change xx33 * gg = xx34
      exact xpos33
    · change xx34 * gg = xx35
      exact xpos34
    · change xx35 * gg = xx36
      exact xpos35
    · change xx36 * gg = xx37
      exact xpos36
    · change xx37 * gg = xx38
      exact xpos37
    · change xx38 * gg = xx39
      exact xpos38
    · change xx39 * gg = xx40
      exact xpos39
    · change xx40 * gg = xx41
      exact xpos40
    · change xx41 * gg = xx42
      exact xpos41
    · change xx42 * gg = xx43
      exact xpos42
    · change xx43 * gg = xx44
      exact xpos43
    · change xx44 * gg = xx45
      exact xpos44
    · change xx45 * gg = xx46
      exact xpos45
  intro j hj
  exact hf ⟨j, by omega⟩
theorem all_s : ∀ j, j < 46 → ss j * (denv (xs j) * iv (numv (xs j))) = ss (j+1) := by
  have hf : ∀ j : Fin 46, ss j * (denv (xs j) * iv (numv (xs j))) = ss (j+1) := by
    intro j
    fin_cases j
    · change ss0 * (denv xx0 * iv (numv xx0)) = ss1
      exact spos0
    · change ss1 * (denv xx1 * iv (numv xx1)) = ss2
      exact spos1
    · change ss2 * (denv xx2 * iv (numv xx2)) = ss3
      exact spos2
    · change ss3 * (denv xx3 * iv (numv xx3)) = ss4
      exact spos3
    · change ss4 * (denv xx4 * iv (numv xx4)) = ss5
      exact spos4
    · change ss5 * (denv xx5 * iv (numv xx5)) = ss6
      exact spos5
    · change ss6 * (denv xx6 * iv (numv xx6)) = ss7
      exact spos6
    · change ss7 * (denv xx7 * iv (numv xx7)) = ss8
      exact spos7
    · change ss8 * (denv xx8 * iv (numv xx8)) = ss9
      exact spos8
    · change ss9 * (denv xx9 * iv (numv xx9)) = ss10
      exact spos9
    · change ss10 * (denv xx10 * iv (numv xx10)) = ss11
      exact spos10
    · change ss11 * (denv xx11 * iv (numv xx11)) = ss12
      exact spos11
    · change ss12 * (denv xx12 * iv (numv xx12)) = ss13
      exact spos12
    · change ss13 * (denv xx13 * iv (numv xx13)) = ss14
      exact spos13
    · change ss14 * (denv xx14 * iv (numv xx14)) = ss15
      exact spos14
    · change ss15 * (denv xx15 * iv (numv xx15)) = ss16
      exact spos15
    · change ss16 * (denv xx16 * iv (numv xx16)) = ss17
      exact spos16
    · change ss17 * (denv xx17 * iv (numv xx17)) = ss18
      exact spos17
    · change ss18 * (denv xx18 * iv (numv xx18)) = ss19
      exact spos18
    · change ss19 * (denv xx19 * iv (numv xx19)) = ss20
      exact spos19
    · change ss20 * (denv xx20 * iv (numv xx20)) = ss21
      exact spos20
    · change ss21 * (denv xx21 * iv (numv xx21)) = ss22
      exact spos21
    · change ss22 * (denv xx22 * iv (numv xx22)) = ss23
      exact spos22
    · change ss23 * (denv xx23 * iv (numv xx23)) = ss24
      exact spos23
    · change ss24 * (denv xx24 * iv (numv xx24)) = ss25
      exact spos24
    · change ss25 * (denv xx25 * iv (numv xx25)) = ss26
      exact spos25
    · change ss26 * (denv xx26 * iv (numv xx26)) = ss27
      exact spos26
    · change ss27 * (denv xx27 * iv (numv xx27)) = ss28
      exact spos27
    · change ss28 * (denv xx28 * iv (numv xx28)) = ss29
      exact spos28
    · change ss29 * (denv xx29 * iv (numv xx29)) = ss30
      exact spos29
    · change ss30 * (denv xx30 * iv (numv xx30)) = ss31
      exact spos30
    · change ss31 * (denv xx31 * iv (numv xx31)) = ss32
      exact spos31
    · change ss32 * (denv xx32 * iv (numv xx32)) = ss33
      exact spos32
    · change ss33 * (denv xx33 * iv (numv xx33)) = ss34
      exact spos33
    · change ss34 * (denv xx34 * iv (numv xx34)) = ss35
      exact spos34
    · change ss35 * (denv xx35 * iv (numv xx35)) = ss36
      exact spos35
    · change ss36 * (denv xx36 * iv (numv xx36)) = ss37
      exact spos36
    · change ss37 * (denv xx37 * iv (numv xx37)) = ss38
      exact spos37
    · change ss38 * (denv xx38 * iv (numv xx38)) = ss39
      exact spos38
    · change ss39 * (denv xx39 * iv (numv xx39)) = ss40
      exact spos39
    · change ss40 * (denv xx40 * iv (numv xx40)) = ss41
      exact spos40
    · change ss41 * (denv xx41 * iv (numv xx41)) = ss42
      exact spos41
    · change ss42 * (denv xx42 * iv (numv xx42)) = ss43
      exact spos42
    · change ss43 * (denv xx43 * iv (numv xx43)) = ss44
      exact spos43
    · change ss44 * (denv xx44 * iv (numv xx44)) = ss45
      exact spos44
    · change ss45 * (denv xx45 * iv (numv xx45)) = ss46
      exact spos45
  intro j hj
  exact hf ⟨j, by omega⟩
theorem all_frames : ∀ j, j < 46 → mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv (xs j)).getD l 0) (frames j) = frames (j+1) := by
  have hf : ∀ j : Fin 46, mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv (xs j)).getD l 0) (frames j) = frames (j+1) := by
    intro j
    fin_cases j
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx0).getD l 0) VV0 = VV1
      exact vpos0
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx1).getD l 0) VV1 = VV2
      exact vpos1
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx2).getD l 0) VV2 = VV3
      exact vpos2
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx3).getD l 0) VV3 = VV4
      exact vpos3
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx4).getD l 0) VV4 = VV5
      exact vpos4
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx5).getD l 0) VV5 = VV6
      exact vpos5
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx6).getD l 0) VV6 = VV7
      exact vpos6
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx7).getD l 0) VV7 = VV8
      exact vpos7
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx8).getD l 0) VV8 = VV9
      exact vpos8
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx9).getD l 0) VV9 = VV10
      exact vpos9
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx10).getD l 0) VV10 = VV11
      exact vpos10
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx11).getD l 0) VV11 = VV12
      exact vpos11
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx12).getD l 0) VV12 = VV13
      exact vpos12
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx13).getD l 0) VV13 = VV14
      exact vpos13
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx14).getD l 0) VV14 = VV15
      exact vpos14
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx15).getD l 0) VV15 = VV16
      exact vpos15
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx16).getD l 0) VV16 = VV17
      exact vpos16
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx17).getD l 0) VV17 = VV18
      exact vpos17
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx18).getD l 0) VV18 = VV19
      exact vpos18
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx19).getD l 0) VV19 = VV20
      exact vpos19
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx20).getD l 0) VV20 = VV21
      exact vpos20
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx21).getD l 0) VV21 = VV22
      exact vpos21
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx22).getD l 0) VV22 = VV23
      exact vpos22
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx23).getD l 0) VV23 = VV24
      exact vpos23
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx24).getD l 0) VV24 = VV25
      exact vpos24
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx25).getD l 0) VV25 = VV26
      exact vpos25
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx26).getD l 0) VV26 = VV27
      exact vpos26
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx27).getD l 0) VV27 = VV28
      exact vpos27
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx28).getD l 0) VV28 = VV29
      exact vpos28
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx29).getD l 0) VV29 = VV30
      exact vpos29
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx30).getD l 0) VV30 = VV31
      exact vpos30
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx31).getD l 0) VV31 = VV32
      exact vpos31
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx32).getD l 0) VV32 = VV33
      exact vpos32
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx33).getD l 0) VV33 = VV34
      exact vpos33
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx34).getD l 0) VV34 = VV35
      exact vpos34
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx35).getD l 0) VV35 = VV36
      exact vpos35
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx36).getD l 0) VV36 = VV37
      exact vpos36
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx37).getD l 0) VV37 = VV38
      exact vpos37
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx38).getD l 0) VV38 = VV39
      exact vpos38
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx39).getD l 0) VV39 = VV40
      exact vpos39
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx40).getD l 0) VV40 = VV41
      exact vpos40
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx41).getD l 0) VV41 = VV42
      exact vpos41
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx42).getD l 0) VV42 = VV43
      exact vpos42
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx43).getD l 0) VV43 = VV44
      exact vpos43
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx44).getD l 0) VV44 = VV45
      exact vpos44
    · change mulL LL.length (compL kk nn LL fun l => (lvec nn rv iv xx45).getD l 0) VV45 = VV46
      exact vpos45
  intro j hj
  exact hf ⟨j, by omega⟩
theorem all_weights : ∀ j, j < 46 → ee.getD j 0 * ss j * (DD (xs j) * Di) = weights j := by
  have hf : ∀ j : Fin 46, ee.getD j 0 * ss j * (DD (xs j) * Di) = weights j := by
    intro j
    fin_cases j
    · change ee.getD 0 0 * ss0 * (DD xx0 * Di) = (weightNat0 : ZMod ww.p)
      exact coefficient0
    · change ee.getD 1 0 * ss1 * (DD xx1 * Di) = (weightNat1 : ZMod ww.p)
      exact coefficient1
    · change ee.getD 2 0 * ss2 * (DD xx2 * Di) = (weightNat2 : ZMod ww.p)
      exact coefficient2
    · change ee.getD 3 0 * ss3 * (DD xx3 * Di) = (weightNat3 : ZMod ww.p)
      exact coefficient3
    · change ee.getD 4 0 * ss4 * (DD xx4 * Di) = (weightNat4 : ZMod ww.p)
      exact coefficient4
    · change ee.getD 5 0 * ss5 * (DD xx5 * Di) = (weightNat5 : ZMod ww.p)
      exact coefficient5
    · change ee.getD 6 0 * ss6 * (DD xx6 * Di) = (weightNat6 : ZMod ww.p)
      exact coefficient6
    · change ee.getD 7 0 * ss7 * (DD xx7 * Di) = (weightNat7 : ZMod ww.p)
      exact coefficient7
    · change ee.getD 8 0 * ss8 * (DD xx8 * Di) = (weightNat8 : ZMod ww.p)
      exact coefficient8
    · change ee.getD 9 0 * ss9 * (DD xx9 * Di) = (weightNat9 : ZMod ww.p)
      exact coefficient9
    · change ee.getD 10 0 * ss10 * (DD xx10 * Di) = (weightNat10 : ZMod ww.p)
      exact coefficient10
    · change ee.getD 11 0 * ss11 * (DD xx11 * Di) = (weightNat11 : ZMod ww.p)
      exact coefficient11
    · change ee.getD 12 0 * ss12 * (DD xx12 * Di) = (weightNat12 : ZMod ww.p)
      exact coefficient12
    · change ee.getD 13 0 * ss13 * (DD xx13 * Di) = (weightNat13 : ZMod ww.p)
      exact coefficient13
    · change ee.getD 14 0 * ss14 * (DD xx14 * Di) = (weightNat14 : ZMod ww.p)
      exact coefficient14
    · change ee.getD 15 0 * ss15 * (DD xx15 * Di) = (weightNat15 : ZMod ww.p)
      exact coefficient15
    · change ee.getD 16 0 * ss16 * (DD xx16 * Di) = (weightNat16 : ZMod ww.p)
      exact coefficient16
    · change ee.getD 17 0 * ss17 * (DD xx17 * Di) = (weightNat17 : ZMod ww.p)
      exact coefficient17
    · change ee.getD 18 0 * ss18 * (DD xx18 * Di) = (weightNat18 : ZMod ww.p)
      exact coefficient18
    · change ee.getD 19 0 * ss19 * (DD xx19 * Di) = (weightNat19 : ZMod ww.p)
      exact coefficient19
    · change ee.getD 20 0 * ss20 * (DD xx20 * Di) = (weightNat20 : ZMod ww.p)
      exact coefficient20
    · change ee.getD 21 0 * ss21 * (DD xx21 * Di) = (weightNat21 : ZMod ww.p)
      exact coefficient21
    · change ee.getD 22 0 * ss22 * (DD xx22 * Di) = (weightNat22 : ZMod ww.p)
      exact coefficient22
    · change ee.getD 23 0 * ss23 * (DD xx23 * Di) = (weightNat23 : ZMod ww.p)
      exact coefficient23
    · change ee.getD 24 0 * ss24 * (DD xx24 * Di) = (weightNat24 : ZMod ww.p)
      exact coefficient24
    · change ee.getD 25 0 * ss25 * (DD xx25 * Di) = (weightNat25 : ZMod ww.p)
      exact coefficient25
    · change ee.getD 26 0 * ss26 * (DD xx26 * Di) = (weightNat26 : ZMod ww.p)
      exact coefficient26
    · change ee.getD 27 0 * ss27 * (DD xx27 * Di) = (weightNat27 : ZMod ww.p)
      exact coefficient27
    · change ee.getD 28 0 * ss28 * (DD xx28 * Di) = (weightNat28 : ZMod ww.p)
      exact coefficient28
    · change ee.getD 29 0 * ss29 * (DD xx29 * Di) = (weightNat29 : ZMod ww.p)
      exact coefficient29
    · change ee.getD 30 0 * ss30 * (DD xx30 * Di) = (weightNat30 : ZMod ww.p)
      exact coefficient30
    · change ee.getD 31 0 * ss31 * (DD xx31 * Di) = (weightNat31 : ZMod ww.p)
      exact coefficient31
    · change ee.getD 32 0 * ss32 * (DD xx32 * Di) = (weightNat32 : ZMod ww.p)
      exact coefficient32
    · change ee.getD 33 0 * ss33 * (DD xx33 * Di) = (weightNat33 : ZMod ww.p)
      exact coefficient33
    · change ee.getD 34 0 * ss34 * (DD xx34 * Di) = (weightNat34 : ZMod ww.p)
      exact coefficient34
    · change ee.getD 35 0 * ss35 * (DD xx35 * Di) = (weightNat35 : ZMod ww.p)
      exact coefficient35
    · change ee.getD 36 0 * ss36 * (DD xx36 * Di) = (weightNat36 : ZMod ww.p)
      exact coefficient36
    · change ee.getD 37 0 * ss37 * (DD xx37 * Di) = (weightNat37 : ZMod ww.p)
      exact coefficient37
    · change ee.getD 38 0 * ss38 * (DD xx38 * Di) = (weightNat38 : ZMod ww.p)
      exact coefficient38
    · change ee.getD 39 0 * ss39 * (DD xx39 * Di) = (weightNat39 : ZMod ww.p)
      exact coefficient39
    · change ee.getD 40 0 * ss40 * (DD xx40 * Di) = (weightNat40 : ZMod ww.p)
      exact coefficient40
    · change ee.getD 41 0 * ss41 * (DD xx41 * Di) = (weightNat41 : ZMod ww.p)
      exact coefficient41
    · change ee.getD 42 0 * ss42 * (DD xx42 * Di) = (weightNat42 : ZMod ww.p)
      exact coefficient42
    · change ee.getD 43 0 * ss43 * (DD xx43 * Di) = (weightNat43 : ZMod ww.p)
      exact coefficient43
    · change ee.getD 44 0 * ss44 * (DD xx44 * Di) = (weightNat44 : ZMod ww.p)
      exact coefficient44
    · change ee.getD 45 0 * ss45 * (DD xx45 * Di) = (weightNat45 : ZMod ww.p)
      exact coefficient45
  intro j hj
  exact hf ⟨j, by omega⟩
theorem all_shapes : ∀ j, j ≤ 46 → Shape LL.length (frames j) := by
  have hf : ∀ j : Fin 47, Shape LL.length (frames j) := by
    intro j
    fin_cases j
    · change Shape LL.length VV0
      exact shape0
    · change Shape LL.length VV1
      exact shape1
    · change Shape LL.length VV2
      exact shape2
    · change Shape LL.length VV3
      exact shape3
    · change Shape LL.length VV4
      exact shape4
    · change Shape LL.length VV5
      exact shape5
    · change Shape LL.length VV6
      exact shape6
    · change Shape LL.length VV7
      exact shape7
    · change Shape LL.length VV8
      exact shape8
    · change Shape LL.length VV9
      exact shape9
    · change Shape LL.length VV10
      exact shape10
    · change Shape LL.length VV11
      exact shape11
    · change Shape LL.length VV12
      exact shape12
    · change Shape LL.length VV13
      exact shape13
    · change Shape LL.length VV14
      exact shape14
    · change Shape LL.length VV15
      exact shape15
    · change Shape LL.length VV16
      exact shape16
    · change Shape LL.length VV17
      exact shape17
    · change Shape LL.length VV18
      exact shape18
    · change Shape LL.length VV19
      exact shape19
    · change Shape LL.length VV20
      exact shape20
    · change Shape LL.length VV21
      exact shape21
    · change Shape LL.length VV22
      exact shape22
    · change Shape LL.length VV23
      exact shape23
    · change Shape LL.length VV24
      exact shape24
    · change Shape LL.length VV25
      exact shape25
    · change Shape LL.length VV26
      exact shape26
    · change Shape LL.length VV27
      exact shape27
    · change Shape LL.length VV28
      exact shape28
    · change Shape LL.length VV29
      exact shape29
    · change Shape LL.length VV30
      exact shape30
    · change Shape LL.length VV31
      exact shape31
    · change Shape LL.length VV32
      exact shape32
    · change Shape LL.length VV33
      exact shape33
    · change Shape LL.length VV34
      exact shape34
    · change Shape LL.length VV35
      exact shape35
    · change Shape LL.length VV36
      exact shape36
    · change Shape LL.length VV37
      exact shape37
    · change Shape LL.length VV38
      exact shape38
    · change Shape LL.length VV39
      exact shape39
    · change Shape LL.length VV40
      exact shape40
    · change Shape LL.length VV41
      exact shape41
    · change Shape LL.length VV42
      exact shape42
    · change Shape LL.length VV43
      exact shape43
    · change Shape LL.length VV44
      exact shape44
    · change Shape LL.length VV45
      exact shape45
    · change Shape LL.length VV46
      exact shape46
  intro j hj
  exact hf ⟨j, by omega⟩
theorem actual_matrix_sum : ww.actualMatrix c sourceRows =
    ∑ j : Fin 46, weights j.val • toMat LL.length (frames j.val) := by
  rw [← weightedMatrixSum_eq_fin]
  have ht := witLoop_matrix_of_checked_frames kk nn LL rv numv denv DD iv gg Di ee
    46 xs ss frames weights all_x all_s all_frames all_weights all_shapes
    46 0 (zeroL LL.length) (by omega) (shape_zeroL LL.length)
  change toMat LL.length (witLoop kk nn LL rv numv denv DD iv gg Di ee
    46 0 (xs 0) (ss 0) (frames 0) (zeroL LL.length)) = _
  simpa only [toMat_zeroL, zero_add] using ht
end JonesRec.Ore.Sys.K811Q2Order3Class2
#print axioms JonesRec.Ore.Sys.K811Q2Order3Class2.actual_matrix_sum
