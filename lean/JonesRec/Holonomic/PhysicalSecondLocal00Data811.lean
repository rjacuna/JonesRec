import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Ring

/-! Generated from exact coordinate00 SHA256 2fe25644bc59ef54538563b2a31f1f2b0527546d92f4d7a7717b0f8a0656ab0f.
Original v,N,Y,Z order and every signed integer coefficient are retained. -/
namespace JonesRec.Holonomic.PhysicalSecondLocal00Data811
noncomputable section
variable {K : Type*} [Field K]

def p0 (v N Y Z : K) : K := 0

def p1 (v N Y Z : K) : K := (1 : K)

def p2 (v N Y Z : K) : K := (((Y*Z+(-1 : K)*v^2*N^2*Z)+((-1 : K)*v^2*N^2*Y+(-1 : K)*v^2*N^2*Y*Z))+((v^4*N^4+v^4*N^4*Z)+(v^4*N^4*Y+(-1 : K)*v^6*N^6)))

def p3 (v N Y Z : K) : K := ((((-1 : K)*v^6*N^6+v^10*N^8)+(v^10*N^8*Z+v^10*N^8*Y))+(((-1 : K)*v^14*N^10*Z+(-1 : K)*v^14*N^10*Y)+((-1 : K)*v^14*N^10*Y*Z+v^18*N^12*Y*Z)))

def p4 (v N Y Z : K) : K := ((((((-1 : K)*v^6*N^6*Y*Z+(v^8*N^8*Z+v^8*N^8*Y))+(v^8*N^8*Y*Z+(v^10*N^8*Y*Z+v^10*N^8*Y*Z^2)))+((v^10*N^8*Y^2*Z+((-1 : K)*v^10*N^10+(-1 : K)*v^10*N^10*Z))+(((-1 : K)*v^10*N^10*Y+(-1 : K)*v^12*N^10*Z)+((-1 : K)*v^12*N^10*Z^2+(-1 : K)*v^12*N^10*Y))))+((((-3 : K)*v^12*N^10*Y*Z+((-1 : K)*v^12*N^10*Y*Z^2+(-1 : K)*v^12*N^10*Y^2))+(((-1 : K)*v^12*N^10*Y^2*Z+v^12*N^12)+((-1 : K)*v^14*N^10*Y*Z^2+(-1 : K)*v^14*N^10*Y^2*Z)))+(((-1 : K)*v^14*N^10*Y^2*Z^2+(v^14*N^12+(2 : K)*v^14*N^12*Z))+((v^14*N^12*Z^2+(2 : K)*v^14*N^12*Y)+((2 : K)*v^14*N^12*Y*Z+v^14*N^12*Y^2)))))+((((v^16*N^12*Z^2+((2 : K)*v^16*N^12*Y*Z+(2 : K)*v^16*N^12*Y*Z^2))+(v^16*N^12*Y^2+((2 : K)*v^16*N^12*Y^2*Z+v^16*N^12*Y^2*Z^2)))+(((-1 : K)*v^16*N^14+((-1 : K)*v^16*N^14*Z+(-1 : K)*v^16*N^14*Y))+((v^18*N^12*Y^2*Z^2+(-1 : K)*v^18*N^14*Z)+((-1 : K)*v^18*N^14*Z^2+(-1 : K)*v^18*N^14*Y))))+((((-3 : K)*v^18*N^14*Y*Z+((-1 : K)*v^18*N^14*Y*Z^2+(-1 : K)*v^18*N^14*Y^2))+(((-1 : K)*v^18*N^14*Y^2*Z+(-1 : K)*v^20*N^14*Y*Z^2)+((-1 : K)*v^20*N^14*Y^2*Z+(-1 : K)*v^20*N^14*Y^2*Z^2)))+((v^20*N^16*Z+(v^20*N^16*Y+v^20*N^16*Y*Z))+((v^22*N^16*Y*Z+v^22*N^16*Y*Z^2)+(v^22*N^16*Y^2*Z+(-1 : K)*v^24*N^18*Y*Z))))))

def p5 (v N Y Z : K) : K := ((Z+(-1 : K)*v^2*N^2)+((-1 : K)*v^2*N^2*Z+v^4*N^4))

def p6 (v N Y Z : K) : K := ((v^10*N^8+(-1 : K)*v^14*N^10)+((-1 : K)*v^14*N^10*Z+v^18*N^12*Z))

def p7 (v N Y Z : K) : K := (((v^10*N^8*Z+((-1 : K)*v^12*N^10+(-1 : K)*v^12*N^10*Z))+(((-1 : K)*v^14*N^10*Z+(-1 : K)*v^14*N^10*Z^2)+(v^14*N^12+v^16*N^12)))+((((2 : K)*v^16*N^12*Z+v^16*N^12*Z^2)+(v^18*N^12*Z^2+(-1 : K)*v^18*N^14))+(((-1 : K)*v^18*N^14*Z+(-1 : K)*v^20*N^14*Z)+((-1 : K)*v^20*N^14*Z^2+v^22*N^16*Z))))

def p8 (v N Y Z : K) : K := (((Z+(-1 : K)*v^2*N^2)+((-1 : K)*v^2*N^2*Z+v^4*N^4))+(((-1 : K)*v^6*N^4*Z+v^8*N^6)+(v^8*N^6*Z+(-1 : K)*v^10*N^8)))

def p9 (v N Y Z : K) : K := ((v^14*N^10+(-1 : K)*v^18*N^12)+((-1 : K)*v^18*N^12*Z+v^22*N^14*Z))

def p10 (v N Y Z : K) : K := ((((v^14*N^10*Z+(-1 : K)*v^16*N^12)+((-1 : K)*v^16*N^12*Z+((-1 : K)*v^18*N^12*Z+(-1 : K)*v^18*N^12*Z^2)))+((v^18*N^14+v^20*N^14)+(v^20*N^14*Z+(v^20*N^14*Z^2+v^22*N^14*Z^2))))+((((-1 : K)*v^24*N^18+(-1 : K)*v^26*N^18)+((-1 : K)*v^26*N^18*Z+((-1 : K)*v^26*N^18*Z^2+(-1 : K)*v^28*N^18*Z^2)))+((v^28*N^20+v^28*N^20*Z)+(v^30*N^20*Z+(v^30*N^20*Z^2+(-1 : K)*v^32*N^22*Z)))))

def p11 (v N Y Z : K) : K := v^4*N^2

def p12 (v N Y Z : K) : K := ((-1 : K)+v^4*N^2*Y)

def p13 (v N Y Z : K) : K := ((-1 : K)*v^4*N^2+v^8*N^4*Y)

def p14 (v N Y Z : K) : K := ((((-1 : K)*v^10*N^8+v^14*N^10)+(v^14*N^10*Z+v^14*N^10*Y))+(((-1 : K)*v^18*N^12*Z+(-1 : K)*v^18*N^12*Y)+((-1 : K)*v^18*N^12*Y*Z+v^22*N^14*Y*Z)))

def p15 (v N Y Z : K) : K := (((v^4*N^2*Z+(-1 : K)*v^6*N^4)+((-1 : K)*v^6*N^4*Z+v^8*N^6))+(((-1 : K)*v^10*N^6*Z+v^12*N^8)+(v^12*N^8*Z+(-1 : K)*v^14*N^10)))

def p16 (v N Y Z : K) : K := ((((-1 : K)*v^14*N^10+v^18*N^12)+(v^18*N^12*Z+v^18*N^12*Y))+(((-1 : K)*v^22*N^14*Z+(-1 : K)*v^22*N^14*Y)+((-1 : K)*v^22*N^14*Y*Z+v^26*N^16*Y*Z)))

def p17 (v N Y Z : K) : K := ((((((-1 : K)*v^14*N^10*Z+v^16*N^12)+(v^16*N^12*Z+(v^18*N^12*Z+v^18*N^12*Z^2)))+((v^18*N^12*Y*Z+(-1 : K)*v^18*N^14)+((-1 : K)*v^20*N^14+((-1 : K)*v^20*N^14*Z+(-1 : K)*v^20*N^14*Z^2))))+((((-1 : K)*v^20*N^14*Y+(-1 : K)*v^20*N^14*Y*Z)+((-1 : K)*v^22*N^14*Z^2+((-1 : K)*v^22*N^14*Y*Z+(-1 : K)*v^22*N^14*Y*Z^2)))+((v^22*N^16*Y+v^24*N^16*Y)+(v^24*N^16*Y*Z+(v^24*N^16*Y*Z^2+v^24*N^18)))))+((((v^26*N^16*Y*Z^2+v^26*N^18)+(v^26*N^18*Z+(v^26*N^18*Z^2+v^28*N^18*Z^2)))+(((-1 : K)*v^28*N^20+(-1 : K)*v^28*N^20*Z)+((-1 : K)*v^28*N^20*Y+((-1 : K)*v^30*N^20*Z+(-1 : K)*v^30*N^20*Z^2))))+((((-1 : K)*v^30*N^20*Y+(-1 : K)*v^30*N^20*Y*Z)+((-1 : K)*v^30*N^20*Y*Z^2+((-1 : K)*v^32*N^20*Y*Z^2+v^32*N^22*Z)))+((v^32*N^22*Y+v^32*N^22*Y*Z)+(v^34*N^22*Y*Z+(v^34*N^22*Y*Z^2+(-1 : K)*v^36*N^24*Y*Z))))))

def p18 (v N Y Z : K) : K := ((((-1 : K)*Z+v^2*N^2)+(v^2*N^2*Z+v^4*N^2*Y*Z))+(((-1 : K)*v^4*N^4+(-1 : K)*v^6*N^4*Y)+((-1 : K)*v^6*N^4*Y*Z+v^8*N^6*Y)))

def p19 (v N Y Z : K) : K := ((((-1 : K)*v^4*N^2*Y*Z+v^6*N^4*Z)+(v^6*N^4*Y+v^6*N^4*Y*Z))+(((-1 : K)*v^8*N^6+(-1 : K)*v^8*N^6*Z)+((-1 : K)*v^8*N^6*Y+v^10*N^8)))

def originalNodes (v N Y Z : K) : Fin 9 → K :=
  ![0,1,p2 v N Y Z/p3 v N Y Z,p5 v N Y Z/p6 v N Y Z,
    p1 v N Y Z/p1 v N Y Z,(p5 v N Y Z/p6 v N Y Z)*(p1 v N Y Z/p1 v N Y Z),
    p8 v N Y Z/p9 v N Y Z,p11 v N Y Z/p12 v N Y Z,
    (p8 v N Y Z/p9 v N Y Z)*(p11 v N Y Z/p12 v N Y Z)]

structure OriginalRegular (v N Y Z : K) : Prop where
  leaf2 : p3 v N Y Z ≠ 0
  leaf3 : p6 v N Y Z ≠ 0
  leaf4 : p1 v N Y Z ≠ 0
  leaf6 : p9 v N Y Z ≠ 0
  leaf7 : p12 v N Y Z ≠ 0

def finalNumerators (v N Y Z : K) : Fin 3 → K := ![p5 v N Y Z,p8 v N Y Z,-p2 v N Y Z]
def finalDenominators (v N Y Z : K) : Fin 3 → K := ![p6 v N Y Z,p14 v N Y Z,p3 v N Y Z]
def finalQuotients (v N Y Z : K) : Fin 3 → K := ![p12 v N Y Z,1,p11 v N Y Z]
end
end JonesRec.Holonomic.PhysicalSecondLocal00Data811
