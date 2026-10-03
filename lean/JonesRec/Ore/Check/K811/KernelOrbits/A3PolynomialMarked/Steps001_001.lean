import JonesRec.Ore.Check.K811.KernelOrbits.A3PolynomialSingle.Data
set_option maxHeartbeats 0
set_option maxRecDepth 100000
set_option Elab.async false
namespace JonesRec.Ore.Check.K811.KernelOrbitSparseA
open JonesRec.Ore.Native JonesRec.Ore.Sys
def rn1 : List ℕ := [14, 118, 108, 25, 116, 102, 2, 5, 123, 118, 3, 28, 119, 2, 76, 115, 105, 86, 26, 76, 120, 105, 22, 83, 28, 95, 83, 72, 31, 52, 121, 76, 50, 102, 37, 82, 80, 127, 80, 108, 99, 58, 90, 66, 107, 104, 40, 44, 4, 8, 55, 121, 129, 47, 108, 107, 1, 121, 116, 114, 62, 1, 97, 12, 41, 3, 65, 6, 17, 5, 14, 111, 31, 114, 80, 39, 15, 106, 22, 35, 4, 112]
def r1 : List (ZMod 131) := rn1.map (Nat.cast : ℕ → ZMod 131)
def qn1 : List ℕ := [63, 35, 117, 21, 42, 71, 34, 81, 26, 97, 91, 72, 16, 80, 38, 77, 11, 71, 80, 41, 79, 91, 109, 103, 77, 50, 97, 65, 44, 117, 38, 64, 0, 121, 81, 40, 32, 18, 30, 55, 100, 38, 38, 79, 1, 4, 14, 54, 84, 1]
noncomputable def qp1 : Polynomial (ZMod 131) := (liftedNatPoly qn1).map (Int.castRingHom (ZMod 131))
def hp1 : List ℕ := []
def hm1 : List ℕ := [28, 39, 95, 94, 130, 184, 217, 279, 300, 290, 361, 311, 370, 432, 461, 515, 402, 486, 502, 492, 506, 523, 652, 714, 645, 756, 731, 827, 793, 891, 880, 933, 873, 989, 1009, 1101, 1072, 1043, 1128, 1077, 1140, 1145, 1204, 1145, 1243, 1277, 1335, 1226, 1310, 1220, 1200, 1413, 1337, 1435, 1295, 1325, 1430, 1297, 1282, 1257, 1395, 1246, 1380, 1275, 1341, 1318, 1371, 1312, 1275, 1553, 1439, 1387, 1308, 1397, 1387, 1565, 1481, 1468, 1511, 1383, 1371, 1417, 1520, 1452, 1321, 1354, 1339, 1228, 1258, 1318, 1163, 1331, 1050, 1123, 1104, 1064, 1040, 1055, 1103, 946, 979, 891, 930, 854, 720, 724, 655, 773, 691, 596, 482, 496, 558, 438, 416, 428, 416, 327, 271, 263, 243, 283, 208, 160, 127, 80, 122, 88, 58, 31, 1]
theorem integer1 : Polynomial.expand ℤ 131 (liftedNatPoly rn0) = liftedNatPoly qn1 * liftedNatPoly fn + liftedNatPoly rn1 + Polynomial.C (131 : ℤ) * (liftedNatPoly hp1 - liftedNatPoly hm1) := by
  exact sparse_integer_identity_of_packed 131 14973957 rn0 fn rn1 qn1 hp1 hm1 (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)
#print axioms integer1
theorem step1 : Polynomial.expand (ZMod 131) 131 (polyL r0) = qp1 * polyL M + polyL r1 := by
  exact sparse_mod_poly_of_nat_integer_identity rn0 fn rn1 qn1 hp1 hm1 integer1
#print axioms step1
theorem power1 : phiM M r1 = phiM M [0,1] ^ (131 ^ 1) := phiM_sparse_polynomial_frobenius_step power0 step1
#print axioms power1

end JonesRec.Ore.Check.K811.KernelOrbitSparseA
