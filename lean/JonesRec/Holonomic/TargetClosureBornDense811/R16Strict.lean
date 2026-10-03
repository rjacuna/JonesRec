import JonesRec.Holonomic.TargetClosureBornDense811.Data
namespace JonesRec.Holonomic.TargetClosureBornDense811
open Recon.RationalCircuit
noncomputable section
variable {K : Type*} [Field K]
set_option maxRecDepth 100000
set_option maxHeartbeats 3000000
set_option exponentiation.threshold 100000000
namespace R16StrictC0
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.int (0)) (.inv (.int (1))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 5 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC0
namespace R16StrictC1
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.int (0)) (.inv (.int (1))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 5 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC1
namespace R16StrictC2
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.int (0)) (.inv (.int (1))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 5 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC2
namespace R16StrictC3
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.int (0)) (.inv (.int (1))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 5 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC3
namespace R16StrictC4
def left : RExpr := (.add (.mul (.mul (.int (-1)) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.int (1))) (.mul (.mul (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.inv (.add (.var 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))) (.inv (.add (.add (.mul (.int (-1)) (.pow (.var 2) 1)) (.mul (.int (1)) (.pow (.var 1) 2))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1)))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 15 32 [32] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC4
namespace R16StrictC5
def left : RExpr := (.add (.mul (.mul (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2)))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.int (1))) (.mul (.mul (.add (.int (1)) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.add (.var 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.add (.mul (.int (-1)) (.pow (.var 2) 2)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 4))))) (.inv (.add (.add (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 4)))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1)))))))) (.mul (.int (-1)) (.add (.inv (.var 2)) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 27 128 [128] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC5
namespace R16StrictC6
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.int (0)) (.inv (.int (1))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 5 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC6
namespace R16StrictC7
def left : RExpr := (.add (.mul (.mul (.add (.int (-1)) (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 6)))))) (.int (1))) (.add (.mul (.mul (.add (.add (.int (-2)) (.mul (.int (2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.add (.var 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 2))) (.mul (.int (-1)) (.mul (.pow (.var 0) 12) (.pow (.var 1) 6)))))) (.pow (.inv (.add (.var 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.add (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (1)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))) (.inv (.add (.add (.add (.mul (.int (1)) (.pow (.var 2) 1)) (.add (.mul (.int (-1)) (.pow (.var 1) 2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2)))))) (.add (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 6))) (.mul (.mul (.int (2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 8)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 10)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 2)))))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 51 8192 [8192] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC7
namespace R16StrictC8
def left : RExpr := (.add (.mul (.mul (.add (.int (1)) (.mul (.int (-1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.int (1))) (.add (.mul (.mul (.add (.add (.int (2)) (.mul (.int (-2)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2)))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))))) (.inv (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))))) (.inv (.add (.var 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2)))))) (.mul (.mul (.add (.add (.int (-1)) (.add (.mul (.int (1)) (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))) (.mul (.int (2)) (.mul (.pow (.var 0) 4) (.pow (.var 1) 2))))) (.add (.mul (.int (-2)) (.mul (.pow (.var 0) 6) (.pow (.var 1) 4))) (.add (.mul (.int (-1)) (.mul (.pow (.var 0) 8) (.pow (.var 1) 4))) (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 6)))))) (.inv (.mul (.int (1)) (.mul (.pow (.var 0) 10) (.pow (.var 1) 4))))) (.pow (.inv (.add (.var 2) (.mul (.int (-1)) (.inv (.pow (.var 0) 2))))) 2))))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.add (.add (.mul (.int (-1)) (.pow (.var 2) 3)) (.add (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))) (.mul (.mul (.int (1)) (.pow (.var 0) 6)) (.mul (.pow (.var 1) 6) (.pow (.var 2) 1)))))) (.inv (.add (.add (.mul (.int (-1)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 1))) (.add (.mul (.int (1)) (.pow (.var 1) 4)) (.mul (.mul (.int (2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 2))))) (.add (.mul (.mul (.int (-2)) (.pow (.var 0) 2)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 1))) (.add (.mul (.mul (.int (-1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 2) (.pow (.var 2) 3))) (.mul (.mul (.int (1)) (.pow (.var 0) 4)) (.mul (.pow (.var 1) 4) (.pow (.var 2) 2))))))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 39 1024 [1024] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC8
namespace R16StrictC9
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.int (0)) (.inv (.int (1))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 5 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC9
namespace R16StrictC10
def left : RExpr := (.int (0))
def right : RExpr := (.add (.mul (.add (.inv (.mul (.pow (.var 0) 2) (.var 2))) (.mul (.int (-1)) (.inv (.mul (.pow (.var 0) 2) (.pow (.var 1) 2))))) (.mul (.int (0)) (.inv (.int (1))))) (.mul (.int (-1)) (.int (0))))
theorem cross_zero (v N Y : K) : Recon.PolynomialCircuit.eval ![v,N,Y] (cross left right)=0 := by
  exact Recon.PolynomialCircuit.check_sound (cross left right) 5 2 [2] 0 (by decide) ![v,N,Y]
theorem rational_identity (v N Y : K) (hl : Regular ![v,N,Y] left) (hr : Regular ![v,N,Y] right) :
    eval ![v,N,Y] left=eval ![v,N,Y] right :=
  eq_of_cross _ _ _ hl hr (cross_zero v N Y)
end R16StrictC10
end
end JonesRec.Holonomic.TargetClosureBornDense811
