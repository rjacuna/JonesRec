import JonesRec.Holonomic.TargetClosureBornDense811.Data
namespace JonesRec.Holonomic.TargetClosureBornDense811
open Recon.RationalCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000000
namespace R16TerminalC0
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC0
namespace R16TerminalC1
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC1
namespace R16TerminalC2
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC2
namespace R16TerminalC3
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC3
namespace R16TerminalC4
def left : RExpr := (.add (.mul (.mul (.int (-1)) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.int (1))) (.mul (.mul (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))))
def right : RExpr := (.add (.mul (.add (.int (-1)) (.mul (.int (1)) (.pow (.var 0) 2))) (.inv (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 11 16 [16] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC4
namespace R16TerminalC5
def left : RExpr := (.add (.mul (.mul (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.int (1))) (.mul (.mul (.add (.int (1)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))))
def right : RExpr := (.add (.mul (.add (.int (1)) (.add (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.int (1)) (.pow (.var 0) 4)))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4)))))) (.mul (.int (-1)) (.add (.inv (.pow (.var 1) 2)) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 25 64 [64] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC5
namespace R16TerminalC6
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC6
namespace R16TerminalC7
def left : RExpr := (.add (.mul (.mul (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))))) (.int (1))) (.add (.mul (.mul (.add (.add (.int (-2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6)))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))))) (.inv (.add (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 45 2048 [2048] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC7
namespace R16TerminalC8
def left : RExpr := (.add (.mul (.mul (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.int (1))) (.add (.mul (.mul (.add (.add (.int (2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))))) (.pow (.inv (.add (.pow (.var 1) 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.int (-1)) (.add (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.pow (.var 0) 4)))) (.inv (.add (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 35 256 [256] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC8
namespace R16TerminalC9
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC9
namespace R16TerminalC10
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.int (0)) (.inv (.int (1)))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 1 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16TerminalC10
end
end JonesRec.Holonomic.TargetClosureBornDense811
