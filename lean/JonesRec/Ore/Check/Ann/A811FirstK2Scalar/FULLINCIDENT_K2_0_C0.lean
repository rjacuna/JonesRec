import JonesRec.Recon.ClearedRationalIdentity
import Mathlib.Tactic.FinCases

/-! Original scalar law 0, with every original variable retained.
Immutable portable source SHA256: 3bc68c589ce36c9d1e9e26a17894436ef7a84833a0ceba903b4a82ea6a5c4d22
Formal variable order: v, N, X2, X1; X3 is absent.
All nineteen original fractions, common and preproduct guards are literal.
No specialization, source transport or annihilation is asserted here. -/
namespace JonesRec.Ore.Check.A811FirstK2Scalar.FULLINCIDENT_K2_0_C0
open Recon.PolynomialCircuit Recon.ClearedRationalIdentity
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 100000000

def p0_chunk0 : Expr 4 := (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.mul (.var 2) (.var 3))))))
def p0_chunk1 : Expr 4 := (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 3) (.var 3))))))
def p0_chunk2 : Expr 4 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))
def p0_chunk3 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 3))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.mul (.var 2) (.var 3)))))))
def p0_chunk4 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.var 2))))
def p0_chunk5 : Expr 4 := (.add (.add (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 3) (.var 3)))) (.mul (.mul (.pow (.var 0) 12) (.pow (.var 1) 4)) (.mul (.pow (.var 2) 4) (.var 3)))) p0_chunk0) (.add p0_chunk1 p0_chunk2)) (.add p0_chunk3 p0_chunk4))
def p0 : Expr 4 := p0_chunk5
def p1_chunk0 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 7) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.var 2)))))
def p1 : Expr 4 := (.add p1_chunk0 (.add (.mul (.mul (.pow (.var 0) 3) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.mul (.int (-1)) (.var 0)) (.mul (.pow (.var 1) 2) (.var 2))))))
def p2_chunk0 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 13) (.pow (.var 1) 4)) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.var 3))))))
def p2_chunk1 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 9) (.pow (.var 1) 4)) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.var 3))))))
def p2 : Expr 4 := (.add p2_chunk0 p2_chunk1)
def p3 : Expr 4 := (.int 0)
def p4_chunk0 : Expr 4 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.pow (.var 0) 3) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.var 3)))))
def p4_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.pow (.var 0) 7) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.var 3))))) p4_chunk0)
def p4 : Expr 4 := p4_chunk1
def p5_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 2) (.var 2)))))
def p5_chunk1 : Expr 4 := (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 5) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.var 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 3))) (.add (.mul (.var 0) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.int (-1)) (.mul (.var 0) (.pow (.var 2) 3))))))
def p5 : Expr 4 := (.add p5_chunk0 p5_chunk1)
def p6_chunk0 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 7) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 5) (.pow (.var 2) 3))))) (.add (.mul (.pow (.var 0) 3) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 3))) (.mul (.int (-1)) (.mul (.var 0) (.pow (.var 2) 3))))))
def p6 : Expr 4 := p6_chunk0
def p7_chunk0 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 6) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))
def p7 : Expr 4 := (.add p7_chunk0 (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.var 2)))))
def p8 : Expr 4 := (.int 1)
def p9_chunk0 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 2))))))
def p9_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.var 2))))
def p9 : Expr 4 := (.add p9_chunk0 p9_chunk1)
def p10_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 2))))))
def p10_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.var 2)))))
def p10 : Expr 4 := (.add p10_chunk0 p10_chunk1)
def p11_chunk0 : Expr 4 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.mul (.mul (.pow (.var 0) 11) (.pow (.var 1) 4)) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))))
def p11_chunk1 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 11) (.pow (.var 1) 4)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 3) (.pow (.var 3) 2)))) (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))))))
def p11_chunk2 : Expr 4 := (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3)))) (.mul (.mul (.pow (.var 0) 7) (.pow (.var 1) 4)) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))))
def p11_chunk3 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 9) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 3) (.var 3))) (.add (.mul (.mul (.pow (.var 0) 7) (.pow (.var 1) 4)) (.mul (.pow (.var 2) 2) (.var 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3))))))
def p11_chunk4 : Expr 4 := (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 3) (.var 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3))))))
def p11_chunk5 : Expr 4 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.pow (.var 0) 5) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 3) (.var 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3))))))
def p11_chunk6 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.var 0) (.mul (.pow (.var 1) 2) (.var 2))))))
def p11 : Expr 4 := (.add (.add (.add p11_chunk0 p11_chunk1) (.add p11_chunk2 p11_chunk3)) (.add (.add p11_chunk4 p11_chunk5) p11_chunk6))
def p12_chunk0 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 13) (.pow (.var 1) 6)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2))))))
def p12_chunk1 : Expr 4 := (.add (.mul (.mul (.pow (.var 0) 9) (.pow (.var 1) 6)) (.mul (.pow (.var 2) 2) (.var 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))
def p12_chunk2 : Expr 4 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.mul (.pow (.var 2) 2) (.pow (.var 3) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.pow (.var 0) 7) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.var 3)))))
def p12_chunk3 : Expr 4 := (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.pow (.var 0) 3) (.pow (.var 1) 2)) (.mul (.pow (.var 2) 2) (.var 3)))))
def p12 : Expr 4 := (.add (.add p12_chunk0 p12_chunk1) (.add p12_chunk2 p12_chunk3))
def p13_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 13)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.int (2)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.mul (.pow (.var 2) 2) (.var 3)))) (.mul (.mul (.pow (.var 0) 9) (.pow (.var 1) 4)) (.mul (.var 2) (.var 3)))))
def p13_chunk1 : Expr 4 := (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.mul (.var 2) (.var 3)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 3) (.var 3))))))
def p13_chunk2 : Expr 4 := (.add (.add (.mul (.mul (.pow (.var 0) 5) (.pow (.var 1) 4)) (.mul (.var 2) (.var 3))) (.mul (.pow (.var 0) 5) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 3) (.var 3)))) (.mul (.mul (.int (-1)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.var 2)))))
def p13_chunk3 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 5) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.var 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 3) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-1)) (.var 0)) (.mul (.pow (.var 1) 2) (.var 2))) (.mul (.var 0) (.pow (.var 2) 3)))))
def p13 : Expr 4 := (.add (.add p13_chunk0 (.add (.add (.mul (.pow (.var 0) 9) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 2) (.mul (.pow (.var 2) 3) (.var 3))))) p13_chunk1)) (.add p13_chunk2 p13_chunk3))
def p14 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 3))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.pow (.var 3) 2)))) (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.var 3))))
def p15_chunk0 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 14) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 8) (.var 2))))))
def p15_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 10) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))))))
def p15_chunk2 : Expr 4 := (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.pow (.var 0) 6) (.mul (.pow (.var 1) 4) (.var 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 2))))))
def p15_chunk3 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.var 2)))))
def p15 : Expr 4 := (.add (.add p15_chunk0 p15_chunk1) (.add p15_chunk2 p15_chunk3))
def p16_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 11) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 6) (.var 2))))))
def p16_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.var 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 3) (.pow (.var 1) 4)) (.mul (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.pow (.var 1) 2) (.var 2))))))
def p16 : Expr 4 := (.add p16_chunk0 p16_chunk1)
def p17 : Expr 4 := (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 2) (.var 3))) (.int (-1)))
def p18_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 14) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2))))))
def p18_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))))) (.add (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4))))))
def p18_chunk2 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 6) (.pow (.var 1) 6)) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 2))))))
def p18_chunk3 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.var 2))))
def p18 : Expr 4 := (.add (.add p18_chunk0 p18_chunk1) (.add p18_chunk2 p18_chunk3))
def p19_chunk0 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 20) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))))
def p19_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 12) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.var 2)))))
def p19_chunk2 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10))))
def p19_chunk3 : Expr 4 := (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.var 2)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2)))))
def p19_chunk4 : Expr 4 := (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))
def p19_chunk5 : Expr 4 := (.add (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))
def p19_chunk6 : Expr 4 := (.add (.add (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))
def p19_chunk7 : Expr 4 := (.add p19_chunk6 (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.var 2))))))
def p19 : Expr 4 := (.add (.add (.add p19_chunk0 p19_chunk1) (.add p19_chunk2 p19_chunk3)) (.add (.add p19_chunk4 p19_chunk5) p19_chunk7))
def p20_chunk0 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 11) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 11)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 9)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.pow (.var 0) 7) (.mul (.pow (.var 1) 6) (.var 2))))))
def p20_chunk1 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 7)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.add (.mul (.pow (.var 0) 7) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 4) (.var 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 5)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 4))) (.mul (.pow (.var 0) 3) (.mul (.pow (.var 1) 2) (.var 2))))))
def p20 : Expr 4 := (.add p20_chunk0 p20_chunk1)
def p21_chunk0 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 20) (.mul (.pow (.var 1) 12) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 20)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 4)))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 12) (.pow (.var 2) 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 18)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 3)))))
def p21_chunk1 : Expr 4 := (.add (.add (.mul (.pow (.var 0) 16) (.mul (.pow (.var 1) 12) (.var 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 16)) (.mul (.pow (.var 1) 10) (.pow (.var 2) 2)))) (.add (.mul (.pow (.var 0) 16) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 10) (.var 2)))))
def p21_chunk2 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2)))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 14)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 10)))))
def p21_chunk3 : Expr 4 := (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 8) (.pow (.var 2) 2))) (.mul (.pow (.var 0) 12) (.mul (.pow (.var 1) 8) (.var 2)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 12)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 3))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 8) (.var 2)))))
def p21_chunk4 : Expr 4 := (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))) (.add (.mul (.mul (.int (-4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.var 2))) (.mul (.pow (.var 0) 8) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3)))))
def p21_chunk5 : Expr 4 := (.add (.add (.mul (.mul (.int (4)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 4)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2)))))
def p21_chunk6 : Expr 4 := (.add (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3)))) (.add (.mul (.pow (.var 0) 4) (.mul (.pow (.var 1) 4) (.var 2))) (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))
def p21_chunk7 : Expr 4 := (.add (.add p21_chunk4 p21_chunk5) (.add p21_chunk6 (.add (.add (.mul (.pow (.var 0) 4) (.pow (.var 2) 3)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.var 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.var 2))))))
def p21 : Expr 4 := (.add (.add (.add p21_chunk0 p21_chunk1) (.add p21_chunk2 p21_chunk3)) p21_chunk7)

def originalNumeratorCircuits : Fin 19 → Expr 4 := ![p1, p2, p3, p3, p3, p4, p5, p6, p3, p3, p3, p3, p3, p3, p3, p3, p3, p3, p3]
def originalDenominatorCircuits : Fin 19 → Expr 4 := ![p7, p0, p8, p8, p8, p9, p10, p0, p8, p8, p8, p8, p8, p8, p8, p8, p8, p8, p8]
def originalClearedCircuits : Fin 19 → Expr 4 := ![p11, p2, p3, p3, p3, p12, p13, p6, p3, p3, p3, p3, p3, p3, p3, p3, p3, p3, p3]
def originalSourceFactorGuards : Fin 16 → Expr 4 := ![p7, p9, p14, p15, p10, p8, p16, p17, p15, p16, p18, p16, p15, p19, p20, p21]
def originalCommon : Expr 4 := p0
def zeroCircuit : Expr 4 := (.add p11 (.add p2 (.add p3 (.add p3 (.add p3 (.add p12 (.add p13 (.add p6 (.add p3 (.add p3 (.add p3 (.add p3 (.add p3 (.add p3 (.add p3 (.add p3 (.add p3 (.add p3 (.add p3 (.int 0))))))))))))))))))))

theorem cross_zero {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    ∀ i, eval xs (crossTerm (originalNumeratorCircuits i)
      (originalDenominatorCircuits i) originalCommon (originalClearedCircuits i)) = 0 := by
  intro i
  fin_cases i
  · exact check_sound _ 20 1024 [1024] 0 (by decide) xs
  · exact check_sound _ 26 1024 [1024] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 22 1024 [1024] 0 (by decide) xs
  · exact check_sound _ 22 1024 [1024] 0 (by decide) xs
  · exact check_sound _ 20 1024 [1024] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs
  · exact check_sound _ 13 2 [2] 0 (by decide) xs

theorem cleared_sum_zero {K : Type*} [CommRing K] (xs : Fin 4 → K) :
    ∑ i, eval xs (originalClearedCircuits i) = 0 := by
  have h := check_sound zeroCircuit 14 128 [128] 0 (by decide) xs
  simpa [zeroCircuit,originalClearedCircuits,Fin.sum_univ_succ,eval] using h

theorem original_rational_algebra {K : Type*} [Field K] (xs : Fin 4 → K)
    (hden : ∀ i, eval xs (originalDenominatorCircuits i) ≠ 0)
    (hcommon : eval xs originalCommon ≠ 0) :
    ∑ i, eval xs (originalNumeratorCircuits i) / eval xs (originalDenominatorCircuits i) = 0 :=
  sum_eq_zero_of_cross xs originalNumeratorCircuits originalDenominatorCircuits
    originalClearedCircuits originalCommon hden hcommon (cross_zero xs) (cleared_sum_zero xs)

#print axioms cross_zero
#print axioms cleared_sum_zero
#print axioms original_rational_algebra
end JonesRec.Ore.Check.A811FirstK2Scalar.FULLINCIDENT_K2_0_C0
