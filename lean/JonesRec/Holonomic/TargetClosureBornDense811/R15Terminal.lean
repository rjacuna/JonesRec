import JonesRec.Holonomic.TargetClosureBornDense811.Data
namespace JonesRec.Holonomic.TargetClosureBornDense811
open Recon.RationalCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000000
namespace R15TerminalC0
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC0
namespace R15TerminalC1
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC1
namespace R15TerminalC2
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC2
namespace R15TerminalC3
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC3
namespace R15TerminalC4
def left : RExpr := (.add (.mul (.mul (.add (.int (1)) (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.int (1))) (.add (.mul (.mul (.add (.add (.int (2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (1)) (.mul (.int (-1)) (.pow (.var 0) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))))) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))))))) (.mul (.int (-1)) (.add (.inv (.pow (.var 1) 2)) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 35 512 [512] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC4
namespace R15TerminalC5
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC5
namespace R15TerminalC6
def left : RExpr := (.add (.mul (.mul (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))))) (.int (1))) (.add (.mul (.mul (.add (.add (.int (-2)) (.mul (.int (1)) (.pow (.var 0) 2))) (.add (.mul (.int (3)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4)))))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 2))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.add (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))) (.inv (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 37 512 [512] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC6
namespace R15TerminalC7
def left : RExpr := (.add (.mul (.mul (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.int (1))) (.add (.mul (.mul (.add (.int (-2)) (.add (.mul (.int (4)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6)))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (-1)) (.mul (.int (3)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.add (.mul (.int (-3)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))))) (.inv (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6)))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))))) (.inv (.add (.add (.int (-1)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 53 4096 [4096] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC7
namespace R15TerminalC8
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC8
namespace R15TerminalC9
def left : RExpr := (.add (.mul (.mul (.add (.int (1)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6)))))) (.int (1))) (.add (.mul (.mul (.add (.add (.int (2)) (.mul (.int (-6)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.add (.mul (.int (6)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-2)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 6)))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (1)) (.mul (.int (-4)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.add (.mul (.int (6)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.add (.mul (.int (-4)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 8)))))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 16) (.pow (.var 1) 6)))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.add (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (-4)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))))))) (.inv (.add (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8)))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 61 8192 [8192] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC9
namespace R15TerminalC10
def left : RExpr := (.add (.mul (.mul (.add (.mul (.int (1)) (.mul (.pow (.var 0) 1) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 3) (.pow (.var 1) 2)))) (.inv (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))) (.int (1))) (.add (.mul (.mul (.add (.add (.mul (.int (2)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.inv (.add (.mul (.int (-1)) (.pow (.var 0) 1)) (.mul (.int (1)) (.mul (.pow (.var 0) 7) (.pow (.var 1) 4)))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.mul (.int (1)) (.pow (.var 1) 2)) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.add (.mul (.int (-1)) (.pow (.var 0) 3)) (.mul (.int (1)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 4)))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 5) (.pow (.var 1) 6))) (.mul (.int (-3)) (.mul (.pow (.var 0) 7) (.pow (.var 1) 6)))) (.add (.mul (.int (3)) (.mul (.pow (.var 0) 9) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 11) (.pow (.var 1) 6))))) (.inv (.add (.add (.int (-1)) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8)))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 40 4096 [4096] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R15TerminalC10
end
end JonesRec.Holonomic.TargetClosureBornDense811
