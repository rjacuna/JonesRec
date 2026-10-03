import JonesRec.Holonomic.TargetClosureBornDense811.Data
namespace JonesRec.Holonomic.TargetClosureBornDense811
open Recon.RationalCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000000
namespace R6TerminalC0
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC0
namespace R6TerminalC1
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC1
namespace R6TerminalC2
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC2
namespace R6TerminalC3
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC3
namespace R6TerminalC4
def left : RExpr := (.add (.mul (.mul (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.int (1)))) (.int (1))) (.add (.mul (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.inv (.int (1)))) (.pow (.var 1) 2)) (.mul (.mul (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.mul (.int (1)) (.pow (.var 0) 2)))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))))))
def right : RExpr := (.add (.mul (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))) (.inv (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 11 32 [32] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC4
namespace R6TerminalC5
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC5
namespace R6TerminalC6
def left : RExpr := (.add (.mul (.mul (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 0) 2))) (.inv (.mul (.int (-1)) (.pow (.var 0) 2)))) (.int (1))) (.mul (.mul (.add (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 0) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))))) (.inv (.mul (.int (-1)) (.pow (.var 0) 4)))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))))
def right : RExpr := (.add (.mul (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.inv (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))) (.mul (.int (-1)) (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 13 64 [64] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC6
namespace R6TerminalC7
def left : RExpr := (.add (.add (.mul (.mul (.add (.add (.int (2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.inv (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))) (.int (1))) (.mul (.mul (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))) (.pow (.var 1) 2))) (.add (.mul (.mul (.add (.add (.int (-3)) (.add (.mul (.int (3)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (4)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (-4)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.add (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (1)) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.add (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4)))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6))))) (.inv (.add (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 47 8192 [8192] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC7
namespace R6TerminalC8
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC8
namespace R6TerminalC9
def left : RExpr := (.add (.add (.mul (.mul (.add (.add (.int (2)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-4)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (4)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4)))))) (.int (1))) (.mul (.mul (.add (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.inv (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))) (.pow (.var 1) 2))) (.add (.mul (.mul (.add (.add (.add (.int (-3)) (.mul (.int (3)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (7)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-7)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (-5)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (5)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (-1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8)))))) (.inv (.add (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4)))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-3)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (3)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.add (.add (.mul (.int (3)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (-3)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 14) (.pow (.var 1) 8)))))) (.inv (.add (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 4)))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 6))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 8))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 8))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 8)))))) (.inv (.add (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 55 16384 [16384] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC9
namespace R6TerminalC10
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R6TerminalC10
end
end JonesRec.Holonomic.TargetClosureBornDense811
