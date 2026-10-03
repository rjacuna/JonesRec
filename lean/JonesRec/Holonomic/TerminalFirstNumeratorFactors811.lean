import JonesRec.Holonomic.TerminalFirstGuards811

namespace JonesRec.Holonomic.TerminalFirstNumeratorFactors811
open TerminalFirstRecipes811 Recon.PolynomialCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 5000000
set_option maxRecDepth 100000
def factor0 (v N X : K) : K := eval ![v,N,X] (.mul (.int (1)) (.pow (.var 1) 1))
def factor1 (v N X : K) : K := eval ![v,N,X] (.mul (.int (1)) (.pow (.var 0) 1))
def factor2 (v N X : K) : K := eval ![v,N,X] (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 1) (.pow (.var 1) 1))))
def factor3 (v N X : K) : K := eval ![v,N,X] (.add (.int (1)) (.mul (.int (1)) (.mul (.pow (.var 0) 1) (.pow (.var 1) 1))))
def factor4 (v N X : K) : K := eval ![v,N,X] (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))
def factor5 (v N X : K) : K := eval ![v,N,X] (.add (.add (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 2) 1))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (3)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))))))) (.add (.add (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4)))))) (.add (.add (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))))))))
def factor6 (v N X : K) : K := eval ![v,N,X] (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 0) 1)))
def factor7 (v N X : K) : K := eval ![v,N,X] (.add (.int (1)) (.mul (.int (1)) (.pow (.var 0) 1)))
def factor8 (v N X : K) : K := eval ![v,N,X] (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 1))))
def factor9 (v N X : K) : K := eval ![v,N,X] (.add (.int (1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 1))))
def factor10 (v N X : K) : K := eval ![v,N,X] (.mul (.int (1)) (.pow (.var 2) 1))
def factor11 (v N X : K) : K := eval ![v,N,X] (.add (.add (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 1))) (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))) (.add (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (3)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))))) (.add (.add (.add (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))) (.add (.mul (.mul (.int (-3)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))) (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 1)))))))))
def factor12 (v N X : K) : K := eval ![v,N,X] (.add (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 1)))))))
def factor13 (v N X : K) : K := eval ![v,N,X] (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 1))))
def factor14 (v N X : K) : K := eval ![v,N,X] (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
def factor15 (v N X : K) : K := eval ![v,N,X] (.add (.int (-1)) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))))
def factor16 (v N X : K) : K := eval ![v,N,X] (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))))
def factor17 (v N X : K) : K := eval ![v,N,X] (.add (.int (1)) (.mul (.int (1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2))))
def numeratorProduct2 (v N X : K) : K := (1 : K)*(factor0 v N X)^2*(factor1 v N X)^2*(factor2 v N X)^1*(factor3 v N X)^1*(factor4 v N X)^1*(factor5 v N X)^1
theorem binding2 (v N X : K) :
    eval ![v,N,X] originalNumerator2=numeratorProduct2 v N X := by
  simp [originalNumerator2,numeratorProduct2,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding2
def numeratorProduct3 (v N X : K) : K := (1 : K)*(factor6 v N X)^1*(factor7 v N X)^1*(factor0 v N X)^8*(factor1 v N X)^8*(factor2 v N X)^1*(factor3 v N X)^1*(factor8 v N X)^2*(factor9 v N X)^2*(factor4 v N X)^1
theorem binding3 (v N X : K) :
    eval ![v,N,X] originalNumerator3=numeratorProduct3 v N X := by
  simp [originalNumerator3,numeratorProduct3,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding3
def numeratorProduct8 (v N X : K) : K := (1 : K)*(factor10 v N X)^1*(factor0 v N X)^4*(factor6 v N X)^4*(factor1 v N X)^4*(factor7 v N X)^4*(factor11 v N X)^1
theorem binding8 (v N X : K) :
    eval ![v,N,X] originalNumerator8=numeratorProduct8 v N X := by
  simp [originalNumerator8,numeratorProduct8,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding8
def numeratorProduct9 (v N X : K) : K := (1 : K)*(factor10 v N X)^1*(factor6 v N X)^5*(factor7 v N X)^5*(factor0 v N X)^10*(factor1 v N X)^10*(factor8 v N X)^2*(factor9 v N X)^2
theorem binding9 (v N X : K) :
    eval ![v,N,X] originalNumerator9=numeratorProduct9 v N X := by
  simp [originalNumerator9,numeratorProduct9,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding9
def numeratorProduct10 (v N X : K) : K := (-1 : K)*(factor10 v N X)^1*(factor1 v N X)^2*(factor0 v N X)^4*(factor6 v N X)^4*(factor7 v N X)^4*(factor2 v N X)^1*(factor3 v N X)^1*(factor11 v N X)^1
theorem binding10 (v N X : K) :
    eval ![v,N,X] originalNumerator10=numeratorProduct10 v N X := by
  simp [originalNumerator10,numeratorProduct10,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding10
def numeratorProduct11 (v N X : K) : K := (1 : K)*(factor10 v N X)^1*(factor6 v N X)^5*(factor7 v N X)^5*(factor1 v N X)^8*(factor0 v N X)^10*(factor2 v N X)^1*(factor3 v N X)^1*(factor8 v N X)^2*(factor9 v N X)^2
theorem binding11 (v N X : K) :
    eval ![v,N,X] originalNumerator11=numeratorProduct11 v N X := by
  simp [originalNumerator11,numeratorProduct11,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding11
def numeratorProduct13 (v N X : K) : K := (-1 : K)*(factor1 v N X)^2*(factor2 v N X)^1*(factor3 v N X)^1*(factor12 v N X)^1
theorem binding13 (v N X : K) :
    eval ![v,N,X] originalNumerator13=numeratorProduct13 v N X := by
  simp [originalNumerator13,numeratorProduct13,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding13
def numeratorProduct48 (v N X : K) : K := (-1 : K)*(factor2 v N X)^1*(factor3 v N X)^1*(factor13 v N X)^1*(factor4 v N X)^1*(factor14 v N X)^1
theorem binding48 (v N X : K) :
    eval ![v,N,X] originalNumerator48=numeratorProduct48 v N X := by
  simp [originalNumerator48,numeratorProduct48,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding48
def numeratorProduct49 (v N X : K) : K := (1 : K)*(factor1 v N X)^4*(factor2 v N X)^2*(factor3 v N X)^2*(factor4 v N X)^2
theorem binding49 (v N X : K) :
    eval ![v,N,X] originalNumerator49=numeratorProduct49 v N X := by
  simp [originalNumerator49,numeratorProduct49,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding49
def numeratorProduct51 (v N X : K) : K := (-1 : K)*(factor2 v N X)^1*(factor3 v N X)^1*(factor4 v N X)^2*(factor15 v N X)^1
theorem binding51 (v N X : K) :
    eval ![v,N,X] originalNumerator51=numeratorProduct51 v N X := by
  simp [originalNumerator51,numeratorProduct51,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding51
def numeratorProduct52 (v N X : K) : K := (1 : K)*(factor13 v N X)^1*(factor4 v N X)^1*(factor14 v N X)^1*(factor15 v N X)^1
theorem binding52 (v N X : K) :
    eval ![v,N,X] originalNumerator52=numeratorProduct52 v N X := by
  simp [originalNumerator52,numeratorProduct52,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding52
def numeratorProduct53 (v N X : K) : K := (1 : K)*(factor1 v N X)^4*(factor2 v N X)^1*(factor3 v N X)^1*(factor4 v N X)^2*(factor15 v N X)^1
theorem binding53 (v N X : K) :
    eval ![v,N,X] originalNumerator53=numeratorProduct53 v N X := by
  simp [originalNumerator53,numeratorProduct53,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding53
def numeratorProduct54 (v N X : K) : K := (1 : K)*(factor4 v N X)^2*(factor15 v N X)^2
theorem binding54 (v N X : K) :
    eval ![v,N,X] originalNumerator54=numeratorProduct54 v N X := by
  simp [originalNumerator54,numeratorProduct54,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding54
def numeratorProduct65 (v N X : K) : K := (1 : K)*(factor14 v N X)^1*(factor16 v N X)^1*(factor17 v N X)^1
theorem binding65 (v N X : K) :
    eval ![v,N,X] originalNumerator65=numeratorProduct65 v N X := by
  simp [originalNumerator65,numeratorProduct65,factor0,factor1,factor2,factor3,factor4,factor5,factor6,factor7,factor8,factor9,factor10,factor11,factor12,factor13,factor14,factor15,factor16,factor17,eval] <;> ring
#print axioms binding65
end
end JonesRec.Holonomic.TerminalFirstNumeratorFactors811
