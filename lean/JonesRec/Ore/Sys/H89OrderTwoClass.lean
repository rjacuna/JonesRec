import JonesRec.Ore.Sys.QuadraticEdgeCertificate
import JonesRec.Ore.Sys.Cert

/-! # Hhat(8_9), q=2: the order-two negative-degree class

This proves the exact arithmetic for the Fuchs/q-power-compatible class with
signed growth (1,-1), and its exclusion AFTER a signed-growth normal form has
been supplied. It does not assert that the stored edge/orbit data are those of
the source operator, or that this class exhausts all source possibilities.
-/
namespace JonesRec.Ore.Sys.H89Q2
open Polynomial JonesRec.Ore JonesRec.Ore.DCurv

noncomputable def phiZero : ℚ := atZero.coeff 0
noncomputable def phiInfinity : ℚ := atInfinity.coeff 0
def growthRho : ℚ := 129192662866755240245620926458966836728627616770448703204757766279252110811896022679387809159941789385158667023113803515677960799264817535395813267618497421859229635464002832161512300766455711450879375768788273312025296878134090253937436052592632265070292540702470562881042208260975646579701011881034709773201412726974063738579282411750262071842813443003532768044259653050908644110793507517684502317607702461506769680190438852686799384656894878145244222592400572770133422908201198952104780550216015907864099025828697443795952942076760532361302774617475089727999953558501602414425591184530624028320226360507131600472710773122136966852316513999400590346295106811533396662189461340160/13963709031196579297028819589769241153734274063330834944547020623375764290040480705765296044031934604544770158387812825763495244459906878209628643991633822277320337700772465403480371278329597023476100874141328951344302516894914494240107315563431043625408343006128281423992051427241649886373298232899971594086872075172222712893017847054222435182402719248545678080514046398943801008601899796902400888232115825728863412921958623634336902583282750218725523737921201743769878370453108227931542653308159153620878673198268672759113472953704374012368158531366101715393726851839756639308716902335728209647214859969944162707472621590665485115940809802997216091914734329717571556634667

theorem phiZero_growthRho_ne_zero : phiZero * growthRho ≠ 0 := by
  norm_num [phiZero, atZero, growthRho]

/-- Exact q-power relation of the saved signed-growth class. -/
theorem orderTwo_power_relation :
    phiInfinity = phiZero * growthRho * (2 : ℚ) ^ (-56 : ℤ) := by
  norm_num [phiZero, phiInfinity, atZero, atInfinity, growthRho]

/-- The exponent is forced, rather than merely found by a bounded search. -/
theorem orderTwo_exponent {t : ℤ}
    (h : phiInfinity = phiZero * growthRho * (2 : ℚ) ^ t) : t = -56 := by
  have hp : (2 : ℚ) ^ t = (2 : ℚ) ^ (-56 : ℤ) :=
    mul_left_cancel₀ phiZero_growthRho_ne_zero (h.symm.trans orderTwo_power_relation)
  exact zpow_right_injective₀ (a := (2 : ℚ)) (by norm_num) (by norm_num) hp

/-- D=1, mu=delta=0, and the exact exponent give the class degree -56. -/
theorem orderTwo_classDegOK :
    ClassDegOK (Set.univ : Set Unit) (fun _ => 0) (fun _ => phiInfinity) (fun _ => 0)
      (2 : ℚ) 0 phiZero 0 0 0 growthRho (-56) := by
  intro s hs t hF hQ
  have ht := orderTwo_exponent hQ
  simp [ht]

/-- This normalized class cannot have the polynomial solution required by
Theorem 7. Source normal form and edge membership remain explicit hypotheses. -/
theorem orderTwo_class_excluded {P Y G : Dg (2 : ℚ)} {n : ℕ}
    (hP : ExactOrd P n) (htc : P.coeff 0 ≠ 0) (hk : 2 ≤ n)
    (hG : ExactOrd G 2) (hfac : P = Y * G) (Om : QRat ℚ (2 : ℚ))
    (hOm : OmOK Om 0 growthRho)
    (hS7 : FinOrbitNF (Set.univ : Set Unit) (fun _ => Om) (fun _ => (1 : ℚ[X]))
      (comp G 2).det (pl G 2 n))
    (hS0 : EdgeAt0 (Set.univ : Set Unit) (fun _ => 0) (fun _ => phiZero) (fun _ => 0)
      (comp G 2).det (pl G 2 n))
    (hSI : EdgeAtInf (Set.univ : Set Unit) (fun _ => 0) (fun _ => phiInfinity) (fun _ => 0)
      (comp G 2).det (pl G 2 n)) : False := by
  obtain ⟨gv, hgv, t0, ht0, hsol⟩ := exists_class_solution (by norm_num : (2 : ℚ) ≠ 0)
    hP htc hk hG hfac (fun _ _ => hOm) (fun _ _ => by simp)
    (dcl := fun _ _ => (-56 : ℤ))
    (fun _ _ _ _ => by simpa using orderTwo_classDegOK) hS7 hS0 hSI
  exact not_hasPolySol_of_neg (by norm_num) hsol

end JonesRec.Ore.Sys.H89Q2
