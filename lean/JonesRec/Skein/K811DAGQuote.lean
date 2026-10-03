import JonesRec.Skein.BoundaryDAGWord

/-! Exact quoted corrected DAG. The AST identity below is kernel replay,
not an annihilation or peripheral-action claim.
Certificate SHA256: 36e7fabab58c513ffd9a0e4447c48f0a568f21a6bb1f765d4a1d3a71dfa56071 -/
namespace JonesRec.Skein
universe u
variable {K : Type u} [Field K]

def corrected811DAG (v m : K) : Fin 3 → BoundaryExpr K :=
  let d0 : BoundaryExpr K := BoundaryExpr.generator 0
  let d1 : BoundaryExpr K := BoundaryExpr.generator 1
  let d2 : BoundaryExpr K := BoundaryExpr.generator 2
  let d3 : BoundaryExpr K := BoundaryExpr.mul d0 d1
  let d4 : BoundaryExpr K := BoundaryExpr.scalar (v)
  let d5 : BoundaryExpr K := BoundaryExpr.mul d4 d3
  let d6 : BoundaryExpr K := BoundaryExpr.scalar (-(v ^ 2))
  let d7 : BoundaryExpr K := BoundaryExpr.mul d6 d2
  let d8 : BoundaryExpr K := BoundaryExpr.scalar (-(2 * v * m ^ 2))
  let d9 : BoundaryExpr K := BoundaryExpr.add (BoundaryExpr.add d5 d7) d8
  let d10 : BoundaryExpr K := BoundaryExpr.mul d9 d1
  let d11 : BoundaryExpr K := BoundaryExpr.mul d4 d10
  let d12 : BoundaryExpr K := BoundaryExpr.mul d6 d0
  let d13 : BoundaryExpr K := BoundaryExpr.add (BoundaryExpr.add d11 d12) d8
  let d14 : BoundaryExpr K := BoundaryExpr.mul d9 d13
  let d15 : BoundaryExpr K := BoundaryExpr.mul d4 d14
  let d16 : BoundaryExpr K := BoundaryExpr.mul d6 d1
  let d17 : BoundaryExpr K := BoundaryExpr.add (BoundaryExpr.add d15 d16) d8
  let d18 : BoundaryExpr K := BoundaryExpr.mul d9 d17
  let d19 : BoundaryExpr K := BoundaryExpr.mul d4 d18
  let d20 : BoundaryExpr K := BoundaryExpr.mul d6 d13
  let d21 : BoundaryExpr K := BoundaryExpr.add (BoundaryExpr.add d19 d20) d8
  let d22 : BoundaryExpr K := BoundaryExpr.mul d21 d17
  let d23 : BoundaryExpr K := BoundaryExpr.mul d4 d22
  let d24 : BoundaryExpr K := BoundaryExpr.mul d6 d9
  let d25 : BoundaryExpr K := BoundaryExpr.add (BoundaryExpr.add d23 d24) d8
  let d26 : BoundaryExpr K := BoundaryExpr.mul d25 d17
  let d27 : BoundaryExpr K := BoundaryExpr.mul d4 d26
  let d28 : BoundaryExpr K := BoundaryExpr.mul d6 d21
  let d29 : BoundaryExpr K := BoundaryExpr.add (BoundaryExpr.add d27 d28) d8
  let d30 : BoundaryExpr K := BoundaryExpr.mul d25 d29
  let d31 : BoundaryExpr K := BoundaryExpr.mul d4 d30
  let d32 : BoundaryExpr K := BoundaryExpr.mul d6 d17
  let d33 : BoundaryExpr K := BoundaryExpr.add (BoundaryExpr.add d31 d32) d8
  let d34 : BoundaryExpr K := BoundaryExpr.mul d33 d29
  let d35 : BoundaryExpr K := BoundaryExpr.mul d4 d34
  let d36 : BoundaryExpr K := BoundaryExpr.mul d6 d25
  let d37 : BoundaryExpr K := BoundaryExpr.add (BoundaryExpr.add d35 d36) d8
  ![d37,d29,d33]

theorem corrected811DAG_eq_physicalWordImage (v m : K) :
    corrected811DAG v m = BoundaryExpr.physicalWordImage
      (boundaryStoredLocalExpr v m) K811BoundaryWord.word := by
  funext i
  fin_cases i <;> rfl

#print axioms corrected811DAG_eq_physicalWordImage
end JonesRec.Skein
