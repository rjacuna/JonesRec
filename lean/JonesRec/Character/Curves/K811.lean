import JonesRec.Character.SchubertTrace

/-! Generated full trace equation. Every polynomial transition is checked. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace JonesRec.Character.Curves.K811
open Riley TwoGenerator SchubertTrace

def state0 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(1 : R), (0 : R), (0 : R), (0 : R)]

def state1 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(0 : R), (0 : R), (1 : R), (0 : R)]

theorem checked1 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state0 x z) = state1 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state0, state1] <;> ring

def state2 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(0 : R), (0 : R), ((1)*x : R), (-1 : R)]

theorem checked2 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state1 x z) = state2 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state1, state2] <;> ring

def state3 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(0 : R), (1 : R), ((1)*z : R), ((-1)*x : R)]

theorem checked3 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state2 x z) = state3 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state2, state3] <;> ring

def state4 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(-1 : R), ((1)*x : R), ((1)*x : R), ((-1)*x^2+((1)*z) : R)]

theorem checked4 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state3 x z) = state4 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state3, state4] <;> ring

def state5 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(0 : R), ((1)*x^2+((-1)*z) : R), (((1)*z+(-1))*x^2+((-1)*z^2+(1)) : R), (((-1)*x^2+((1)*z+(1)))*x : R)]

theorem checked5 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state4 x z) = state5 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state4, state5] <;> ring

def state6 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((1)*x^2+((-1)*z) : R), (0 : R), ((((1)*z+(-2))*x^2+(((-1)*z+(1))*z+(2)))*x : R), (((-1)*z+(1))*x^2+((1)*z^2+(-1)) : R)]

theorem checked6 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state5 x z) = state6 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state5, state6] <;> ring

def state7 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((1)*x^2+((-1)*z+(-1)))*x : R), (((-1)*z+(1))*x^2+((1)*z^2+(-1)) : R), ((((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(3)))*x^2+(((1)*z^2+(-2))*z) : R), (0 : R)]

theorem checked7 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state6 x z) = state7 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state6, state7] <;> ring

def state8 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((1)*x^2+((-2)*z))*x^2+((1)*z^2+(-1)) : R), (((-1)*x^2+((1)*z+(1)))*x : R), (((((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(3)))*x^2+(((1)*z^2+(-2))*z))*x : R), ((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-3)))*x^2+(((-1)*z^2+(2))*z) : R)]

theorem checked8 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state7 x z) = state8 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state7, state8] <;> ring

def state9 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((1)*x^2+((-1)*z+(-1)))*x : R), ((((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(3)))*x^2+(((1)*z^2+(-2))*z) : R), (((((1)*z+(-2))*z)*x^2+((((-2)*z+(2))*z+(4))*z+(-1)))*x^2+(((1)*z^2+(-3))*z^2+(1)) : R), (((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-4)))*x^2+(((-1)*z^2+(3))*z+(1)))*x : R)]

theorem checked9 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state8 x z) = state9 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state8, state9] <;> ring

def state10 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-3)))*x^2+(((-1)*z^2+(2))*z) : R), (((((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(4)))*x^2+(((1)*z^2+(-3))*z+(-1)))*x : R), (((((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(4)))*x^2+(((1)*z^2+(-3))*z+(-1)))*x : R), (((((-1)*z+(2))*x^2+(((3)*z+(-4))*z+(-4)))*x^2+((((-3)*z+(2))*z+(7))*z))*x^2+(((1)*z^2+(-3))*z^2+(1)) : R)]

theorem checked10 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state9 x z) = state10 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state9, state10] <;> ring

def state11 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-3)))*x^2+(((-1)*z^2+(2))*z))*x : R), (((((1)*z+(-2))*z)*x^2+((((-2)*z+(2))*z+(4))*z+(-1)))*x^2+(((1)*z^2+(-3))*z^2+(1)) : R), ((((((-1)*z+(4))*z+(-4))*x^2+((((3)*z+(-8))*z+(-1))*z+(10)))*x^2+(((((-3)*z+(4))*z+(9))*z+(-8))*z+(-5)))*x^2+((((1)*z^2+(-4))*z^2+(3))*z) : R), (((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-4)))*x^2+(((-1)*z^2+(3))*z+(1)))*x : R)]

theorem checked11 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state10 x z) = state11 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state10, state11] <;> ring

def state12 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((-1)*z+(2))*x^2+(((3)*z+(-4))*z+(-3)))*x^2+((((-3)*z+(2))*z+(6))*z+(-1)))*x^2+(((1)*z^2+(-3))*z^2+(1)) : R), (((((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(3)))*x^2+(((1)*z^2+(-2))*z))*x : R), (((((((-1)*z+(4))*z+(-4))*x^2+((((3)*z+(-8))*z+(-2))*z+(12)))*x^2+(((((-3)*z+(4))*z+(11))*z+(-10))*z+(-9)))*x^2+((((1)*z^2+(-5))*z^2+(6))*z+(1)))*x : R), ((((((1)*z+(-4))*z+(4))*x^2+((((-3)*z+(8))*z+(1))*z+(-10)))*x^2+(((((3)*z+(-4))*z+(-9))*z+(8))*z+(5)))*x^2+((((-1)*z^2+(4))*z^2+(-3))*z) : R)]

theorem checked12 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state11 x z) = state12 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state11, state12] <;> ring

def state13 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((-1)*z+(2))*x^2+(((3)*z+(-3))*z+(-5)))*x^2+(((-3)*z^2+(7))*z+(4)))*x^2+(((((1)*z+(1))*z+(-2))*z+(-3))*z+(-1)))*x : R), ((((((1)*z+(-3))*z+(2))*x^2+((((-3)*z+(6))*z+(3))*z+(-7)))*x^2+(((((3)*z+(-3))*z+(-9))*z+(6))*z+(5)))*x^2+((((-1)*z^2+(4))*z^2+(-3))*z) : R), (((((((-1)*z+(4))*z+(-4))*x^2+((((4)*z+(-12))*z+(2))*z+(12)))*x^2+(((((-6)*z+(12))*z+(13))*z+(-22))*z+(-9)))*x^2+((((((4)*z+(-4))*z+(-16))*z+(10))*z+(15))*z))*x^2+((((-1)*z^2+(5))*z^2+(-6))*z^2+(1)) : R), (((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-3)))*x^2+(((-1)*z^2+(2))*z))*x : R)]

theorem checked13 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state12 x z) = state13 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state12, state13] <;> ring

def state14 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((-1)*z+(3))*z+(-2))*x^2+((((3)*z+(-6))*z+(-3))*z+(7)))*x^2+(((((-3)*z+(3))*z+(9))*z+(-6))*z+(-5)))*x^2+((((1)*z^2+(-4))*z^2+(3))*z) : R), (((((((1)*z+(-4))*z+(4))*x^2+(((-3)*z+(9))*z^2+(-12)))*x^2+(((((3)*z+(-6))*z+(-9))*z+(13))*z+(9)))*x^2+((((((-1)*z+(1))*z+(5))*z+(-2))*z+(-6))*z+(-1)))*x : R), (((((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(3)))*x^2+(((1)*z^2+(-2))*z))*x : R), (((((((-1)*z+(4))*z+(-4))*x^2+((((4)*z+(-12))*z+(1))*z+(14)))*x^2+(((((-6)*z+(12))*z+(15))*z+(-24))*z+(-12)))*x^2+((((((4)*z+(-4))*z+(-17))*z+(10))*z+(17))*z))*x^2+((((-1)*z^2+(5))*z^2+(-6))*z^2+(1)) : R)]

theorem checked14 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state13 x z) = state14 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state13, state14] <;> ring

def state15 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-3)))*x^2+(((-1)*z^2+(2))*z+(1)))*x : R), (((((((1)*z+(-4))*z+(4))*x^2+((((-4)*z+(12))*z+(-1))*z+(-14)))*x^2+(((((6)*z+(-12))*z+(-15))*z+(24))*z+(12)))*x^2+((((((-4)*z+(4))*z+(17))*z+(-10))*z+(-17))*z))*x^2+((((1)*z^2+(-5))*z^2+(6))*z^2+(-1)) : R), ((((((((1)*z+(-5))*z+(8))*z+(-4))*x^2+(((((-4)*z+(15))*z+(-9))*z+(-17))*z+(14)))*x^2+((((((6)*z+(-15))*z+(-12))*z+(39))*z+(2))*z+(-16)))*x^2+(((((((-4)*z+(5))*z+(19))*z+(-18))*z+(-24))*z+(12))*z+(6)))*x^2+(((((1)*z^2+(-6))*z^2+(10))*z^2+(-4))*z) : R), ((((((((-1)*z+(4))*z+(-4))*x^2+((((4)*z+(-11))*z+(-3))*z+(18)))*x^2+(((((-6)*z+(9))*z+(24))*z+(-24))*z+(-24)))*x^2+((((((4)*z+(-1))*z+(-23))*z+(1))*z+(30))*z+(9)))*x^2+(((((((-1)*z+(-1))*z+(6))*z+(5))*z+(-8))*z+(-6))*z))*x : R)]

theorem checked15 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state14 x z) = state15 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state14, state15] <;> ring

def state16 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((-1)*z+(4))*z+(-4))*x^2+((((4)*z+(-12))*z+(1))*z+(14)))*x^2+(((((-6)*z+(12))*z+(15))*z+(-24))*z+(-12)))*x^2+((((((4)*z+(-4))*z+(-17))*z+(10))*z+(17))*z))*x^2+((((-1)*z^2+(5))*z^2+(-6))*z^2+(1)) : R), ((((((((1)*z+(-4))*z+(4))*x^2+((((-4)*z+(12))*z+(-1))*z+(-14)))*x^2+(((((6)*z+(-12))*z+(-15))*z+(23))*z+(14)))*x^2+((((((-4)*z+(4))*z+(17))*z+(-8))*z+(-19))*z+(-3)))*x^2+((((((1)*z^2+(-5))*z+(-1))*z+(6))*z+(2))*z))*x : R), ((((((((1)*z+(-4))*z+(4))*x^2+((((-4)*z+(11))*z+(3))*z+(-18)))*x^2+(((((6)*z+(-9))*z+(-24))*z+(24))*z+(24)))*x^2+((((((-4)*z+(1))*z+(23))*z+(-1))*z+(-30))*z+(-9)))*x^2+(((((((1)*z+(1))*z+(-6))*z+(-5))*z+(8))*z+(6))*z))*x : R), ((((((((-1)*z+(4))*z+(-4))*x^2+((((5)*z+(-16))*z+(5))*z+(14)))*x^2+(((((-10)*z+(24))*z+(15))*z+(-41))*z+(-10)))*x^2+((((((10)*z+(-16))*z+(-35))*z+(40))*z+(32))*z+(-7)))*x^2+(((((((-5)*z+(4))*z+(25))*z+(-13))*z+(-32))*z+(6))*z+(6)))*x^2+(((((1)*z^2+(-6))*z^2+(10))*z^2+(-4))*z) : R)]

theorem checked16 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state15 x z) = state16 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state15, state16] <;> ring

def state17 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((-1)*z+(4))*z+(-4))*x^2+((((4)*z+(-12))*z+(1))*z+(14)))*x^2+(((((-6)*z+(12))*z+(15))*z+(-23))*z+(-14)))*x^2+((((((4)*z+(-4))*z+(-17))*z+(8))*z+(19))*z+(3)))*x^2+((((((-1)*z^2+(5))*z+(1))*z+(-6))*z+(-2))*z))*x : R), ((((((((1)*z+(-4))*z+(4))*z)*x^2+((((-4)*z+(12))*z^2+(-18))*z+(4)))*x^2+((((((6)*z+(-12))*z+(-18))*z+(32))*z+(13))*z+(-10)))*x^2+(((((((-4)*z+(4))*z+(20))*z+(-14))*z+(-26))*z+(8))*z+(6)))*x^2+(((((1)*z^2+(-6))*z^2+(10))*z^2+(-4))*z) : R), (((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((5)*z+(-24))*z+(27))*z+(20))*z+(-36)))*x^2+((((((-10)*z+(36))*z+(-2))*z+(-92))*z+(38))*z+(52)))*x^2+(((((((10)*z+(-24))*z+(-36))*z+(92))*z+(38))*z+(-80))*z+(-24)))*x^2+((((((((-5)*z+(6))*z+(30))*z+(-28))*z+(-55))*z+(30))*z+(31))*z))*x^2+(((((1)*z^2+(-7))*z^2+(15))*z^2+(-10))*z^2+(1)) : R), ((((((((-1)*z+(4))*z+(-4))*x^2+((((4)*z+(-12))*z+(1))*z+(14)))*x^2+(((((-6)*z+(12))*z+(15))*z+(-23))*z+(-14)))*x^2+((((((4)*z+(-4))*z+(-17))*z+(8))*z+(19))*z+(3)))*x^2+((((((-1)*z^2+(5))*z+(1))*z+(-6))*z+(-2))*z))*x : R)]

theorem checked17 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state16 x z) = state17 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state16, state17] <;> ring

def state18 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((-1)*z+(4))*z+(-4))*x^2+((((5)*z+(-16))*z+(5))*z+(14)))*x^2+(((((-10)*z+(24))*z+(15))*z+(-41))*z+(-10)))*x^2+((((((10)*z+(-16))*z+(-35))*z+(40))*z+(32))*z+(-7)))*x^2+(((((((-5)*z+(4))*z+(25))*z+(-13))*z+(-32))*z+(6))*z+(6)))*x^2+(((((1)*z^2+(-6))*z^2+(10))*z^2+(-4))*z) : R), ((((((((1)*z+(-4))*z+(4))*x^2+((((-4)*z+(12))*z+(-1))*z+(-14)))*x^2+(((((6)*z+(-12))*z+(-15))*z+(23))*z+(14)))*x^2+((((((-4)*z+(4))*z+(17))*z+(-8))*z+(-19))*z+(-3)))*x^2+((((((1)*z^2+(-5))*z+(-1))*z+(6))*z+(2))*z))*x : R), ((((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((5)*z+(-24))*z+(26))*z+(24))*z+(-40)))*x^2+((((((-10)*z+(36))*z+(2))*z+(-104))*z+(39))*z+(66)))*x^2+(((((((10)*z+(-24))*z+(-42))*z+(104))*z+(53))*z+(-103))*z+(-38)))*x^2+((((((((-5)*z+(6))*z+(34))*z+(-32))*z+(-72))*z+(38))*z+(50))*z+(3)))*x^2+(((((((1)*z^2+(-8))*z^2+(20))*z+(1))*z+(-16))*z+(-2))*z+(1)))*x : R), (((((((((1)*z+(-6))*z+(12))*z+(-8))*x^2+(((((-5)*z+(24))*z+(-27))*z+(-20))*z+(36)))*x^2+((((((10)*z+(-36))*z+(2))*z+(92))*z+(-38))*z+(-52)))*x^2+(((((((-10)*z+(24))*z+(36))*z+(-92))*z+(-38))*z+(80))*z+(24)))*x^2+((((((((5)*z+(-6))*z+(-30))*z+(28))*z+(55))*z+(-30))*z+(-31))*z))*x^2+(((((-1)*z^2+(7))*z^2+(-15))*z^2+(10))*z^2+(-1)) : R)]

theorem checked18 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state17 x z) = state18 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state17, state18] <;> ring

def state19 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((-1)*z+(4))*z+(-4))*x^2+((((4)*z+(-11))*z+(-3))*z+(18)))*x^2+(((((-6)*z+(9))*z+(24))*z+(-24))*z+(-24)))*x^2+((((((4)*z+(-1))*z+(-23))*z+(1))*z+(30))*z+(9)))*x^2+(((((((-1)*z+(-1))*z+(6))*z+(5))*z+(-8))*z+(-6))*z))*x : R), (((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((5)*z+(-24))*z+(27))*z+(20))*z+(-36)))*x^2+((((((-10)*z+(36))*z+(-2))*z+(-92))*z+(38))*z+(52)))*x^2+(((((((10)*z+(-24))*z+(-36))*z+(92))*z+(38))*z+(-80))*z+(-24)))*x^2+((((((((-5)*z+(6))*z+(30))*z+(-28))*z+(-55))*z+(30))*z+(31))*z))*x^2+(((((1)*z^2+(-7))*z^2+(15))*z^2+(-10))*z^2+(1)) : R), ((((((((((-1)*z+(6))*z+(-12))*z+(8))*z)*x^2+((((((5)*z+(-24))*z+(26))*z+(24))*z+(-40))*z))*x^2+(((((((-10)*z+(36))*z+(2))*z+(-104))*z+(38))*z+(70))*z+(-4)))*x^2+((((((((10)*z+(-24))*z+(-42))*z+(104))*z+(56))*z+(-112))*z+(-37))*z+(10)))*x^2+(((((((((-5)*z+(6))*z+(34))*z+(-32))*z+(-75))*z+(44))*z+(57))*z+(-8))*z+(-6)))*x^2+((((((1)*z^2+(-8))*z^2+(21))*z^2+(-20))*z^2+(5))*z) : R), ((((((((((1)*z+(-6))*z+(12))*z+(-8))*x^2+(((((-5)*z+(24))*z+(-26))*z+(-24))*z+(40)))*x^2+((((((10)*z+(-36))*z+(-2))*z+(104))*z+(-39))*z+(-66)))*x^2+(((((((-10)*z+(24))*z+(42))*z+(-104))*z+(-53))*z+(103))*z+(38)))*x^2+((((((((5)*z+(-6))*z+(-34))*z+(32))*z+(72))*z+(-38))*z+(-50))*z+(-3)))*x^2+(((((((-1)*z^2+(8))*z^2+(-20))*z+(-1))*z+(16))*z+(2))*z+(-1)))*x : R)]

theorem checked19 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state18 x z) = state19 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state18, state19] <;> ring

def state20 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((((1)*z+(-6))*z+(12))*z+(-8))*x^2+(((((-5)*z+(24))*z+(-27))*z+(-20))*z+(36)))*x^2+((((((10)*z+(-36))*z+(2))*z+(92))*z+(-38))*z+(-52)))*x^2+(((((((-10)*z+(24))*z+(36))*z+(-92))*z+(-38))*z+(80))*z+(24)))*x^2+((((((((5)*z+(-6))*z+(-30))*z+(28))*z+(55))*z+(-30))*z+(-31))*z))*x^2+(((((-1)*z^2+(7))*z^2+(-15))*z^2+(10))*z^2+(-1)) : R), ((((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((5)*z+(-24))*z+(26))*z+(24))*z+(-40)))*x^2+((((((-10)*z+(36))*z+(2))*z+(-103))*z+(35))*z+(70)))*x^2+(((((((10)*z+(-24))*z+(-42))*z+(101))*z+(62))*z+(-104))*z+(-48)))*x^2+((((((((-5)*z+(6))*z+(34))*z+(-29))*z+(-78))*z+(31))*z+(61))*z+(9)))*x^2+((((((((1)*z^2+(-8))*z+(-1))*z+(21))*z+(5))*z+(-18))*z+(-6))*z+(1)))*x : R), ((((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((5)*z+(-24))*z+(26))*z+(24))*z+(-40)))*x^2+((((((-10)*z+(36))*z+(2))*z+(-104))*z+(39))*z+(66)))*x^2+(((((((10)*z+(-24))*z+(-42))*z+(104))*z+(53))*z+(-103))*z+(-38)))*x^2+((((((((-5)*z+(6))*z+(34))*z+(-32))*z+(-72))*z+(38))*z+(50))*z+(3)))*x^2+(((((((1)*z^2+(-8))*z^2+(20))*z+(1))*z+(-16))*z+(-2))*z+(1)))*x : R), ((((((((((1)*z+(-6))*z+(12))*z+(-8))*x^2+(((((-6)*z+(30))*z+(-38))*z+(-16))*z+(40)))*x^2+((((((15)*z+(-60))*z+(24))*z+(128))*z+(-79))*z+(-66)))*x^2+(((((((-20)*z+(60))*z+(44))*z+(-208))*z+(-15))*z+(173))*z+(34)))*x^2+((((((((15)*z+(-30))*z+(-76))*z+(136))*z+(128))*z+(-150))*z+(-87))*z+(7)))*x^2+(((((((((-6)*z+(6))*z+(42))*z+(-32))*z+(-95))*z+(43))*z+(73))*z+(-6))*z+(-7)))*x^2+((((((1)*z^2+(-8))*z^2+(21))*z^2+(-20))*z^2+(5))*z) : R)]

theorem checked20 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state19 x z) = state20 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state19, state20] <;> ring

def state21 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-3)))*x^2+(((-1)*z^2+(2))*z))*x : R), ((((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((6)*z+(-30))*z+(38))*z+(16))*z+(-40)))*x^2+((((((-15)*z+(60))*z+(-24))*z+(-128))*z+(79))*z+(66)))*x^2+(((((((20)*z+(-60))*z+(-44))*z+(208))*z+(15))*z+(-173))*z+(-34)))*x^2+((((((((-15)*z+(30))*z+(76))*z+(-136))*z+(-128))*z+(150))*z+(87))*z+(-7)))*x^2+(((((((((6)*z+(-6))*z+(-42))*z+(32))*z+(95))*z+(-43))*z+(-73))*z+(6))*z+(7)))*x^2+((((((-1)*z^2+(8))*z^2+(-21))*z^2+(20))*z^2+(-5))*z) : R), (((((((((((-1)*z+(7))*z+(-18))*z+(20))*z+(-8))*x^2+((((((6)*z+(-35))*z+(61))*z+(-4))*z+(-76))*z+(48)))*x^2+(((((((-15)*z+(70))*z+(-55))*z+(-154))*z+(209))*z+(51))*z+(-106)))*x^2+((((((((20)*z+(-70))*z+(-30))*z+(286))*z+(-88))*z+(-327))*z+(108))*z+(100)))*x^2+(((((((((-15)*z+(35))*z+(80))*z+(-194))*z+(-135))*z+(320))*z+(94))*z+(-148))*z+(-33)))*x^2+((((((((((6)*z+(-7))*z+(-47))*z+(46))*z+(126))*z+(-92))*z+(-133))*z+(54))*z+(44))*z+(-1)))*x^2+((((((-1)*z^2+(9))*z^2+(-28))*z^2+(35))*z^2+(-15))*z^2+(1)) : R), (((((((((((1)*z+(-6))*z+(12))*z+(-8))*x^2+(((((-6)*z+(29))*z+(-32))*z+(-28))*z+(48)))*x^2+(((((15)*z+(-55))*z^2+(154))*z+(-55))*z+(-106)))*x^2+(((((((-20)*z+(50))*z+(80))*z+(-206))*z+(-118))*z+(208))*z+(104)))*x^2+((((((((15)*z+(-20))*z+(-100))*z+(94))*z+(229))*z+(-88))*z+(-191))*z+(-41)))*x^2+(((((((((-6)*z+(1))*z+(48))*z+(2))*z+(-124))*z+(-35))*z+(104))*z+(55))*z+(2)))*x^2+((((((((((1)*z+(1))*z+(-8))*z+(-8))*z+(20))*z+(21))*z+(-15))*z+(-18))*z+(-1))*z+(1)))*x : R)]

theorem checked21 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state20 x z) = state21 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state20, state21] <;> ring

def state22 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((6)*z+(-30))*z+(38))*z+(16))*z+(-40)))*x^2+((((((-15)*z+(60))*z+(-24))*z+(-128))*z+(79))*z+(66)))*x^2+(((((((20)*z+(-60))*z+(-44))*z+(208))*z+(15))*z+(-174))*z+(-32)))*x^2+((((((((-15)*z+(30))*z+(76))*z+(-136))*z+(-128))*z+(152))*z+(85))*z+(-10)))*x^2+(((((((((6)*z+(-6))*z+(-42))*z+(32))*z+(95))*z+(-44))*z+(-73))*z+(8))*z+(7)))*x^2+((((((-1)*z^2+(8))*z^2+(-21))*z^2+(20))*z^2+(-5))*z) : R), (((((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(3)))*x^2+(((1)*z^2+(-2))*z))*x : R), ((((((((((((-1)*z+(8))*z+(-24))*z+(32))*z+(-16))*x^2+((((((6)*z+(-41))*z+(90))*z+(-36))*z+(-104))*z+(96)))*x^2+(((((((-15)*z+(85))*z+(-110))*z+(-154))*z+(363))*z+(-4))*z+(-212)))*x^2+((((((((20)*z+(-90))*z+(20))*z+(366))*z+(-294))*z+(-445))*z+(316))*z+(204)))*x^2+(((((((((-15)*z+(50))*z+(60))*z+(-294))*z+(-41))*z+(549))*z+(6))*z+(-339))*z+(-74)))*x^2+((((((((((6)*z+(-13))*z+(-46))*z+(94))*z+(128))*z+(-216))*z+(-168))*z+(158))*z+(99))*z+(1)))*x^2+(((((((((((-1)*z+(1))*z+(10))*z+(-8))*z+(-36))*z+(20))*z+(56))*z+(-15))*z+(-33))*z+(-1))*z+(2)))*x : R), (((((((((((1)*z+(-7))*z+(18))*z+(-20))*z+(8))*x^2+((((((-6)*z+(35))*z+(-61))*z+(4))*z+(76))*z+(-48)))*x^2+(((((((15)*z+(-70))*z+(55))*z+(154))*z+(-209))*z+(-51))*z+(106)))*x^2+((((((((-20)*z+(70))*z+(30))*z+(-286))*z+(88))*z+(327))*z+(-108))*z+(-100)))*x^2+(((((((((15)*z+(-35))*z+(-80))*z+(194))*z+(135))*z+(-320))*z+(-94))*z+(148))*z+(33)))*x^2+((((((((((-6)*z+(7))*z+(47))*z+(-46))*z+(-126))*z+(92))*z+(133))*z+(-54))*z+(-44))*z+(1)))*x^2+((((((1)*z^2+(-9))*z^2+(28))*z^2+(-35))*z^2+(15))*z^2+(-1)) : R)]

theorem checked22 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state21 x z) = state22 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state21, state22] <;> ring

def state23 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((6)*z+(-29))*z+(32))*z+(28))*z+(-48)))*x^2+(((((-15)*z+(55))*z^2+(-154))*z+(55))*z+(106)))*x^2+(((((((20)*z+(-50))*z+(-80))*z+(206))*z+(118))*z+(-209))*z+(-102)))*x^2+((((((((-15)*z+(20))*z+(100))*z+(-94))*z+(-229))*z+(91))*z+(187))*z+(38)))*x^2+(((((((((6)*z+(-1))*z+(-48))*z+(-2))*z+(124))*z+(32))*z+(-102))*z+(-50))*z+(-2)))*x^2+((((((((((-1)*z+(-1))*z+(8))*z+(8))*z+(-20))*z+(-20))*z+(15))*z+(16))*z+(1))*z+(-1)))*x : R), (((((((((((1)*z+(-7))*z+(18))*z+(-20))*z+(8))*x^2+((((((-6)*z+(35))*z+(-61))*z+(4))*z+(76))*z+(-48)))*x^2+(((((((15)*z+(-70))*z+(55))*z+(154))*z+(-209))*z+(-51))*z+(106)))*x^2+((((((((-20)*z+(70))*z+(30))*z+(-286))*z+(88))*z+(327))*z+(-107))*z+(-102)))*x^2+(((((((((15)*z+(-35))*z+(-80))*z+(194))*z+(135))*z+(-320))*z+(-96))*z+(150))*z+(36)))*x^2+((((((((((-6)*z+(7))*z+(47))*z+(-46))*z+(-126))*z+(92))*z+(134))*z+(-54))*z+(-46))*z+(1)))*x^2+((((((1)*z^2+(-9))*z^2+(28))*z^2+(-35))*z^2+(15))*z^2+(-1)) : R), ((((((((((((-1)*z+(8))*z+(-24))*z+(32))*z+(-16))*x^2+((((((7)*z+(-48))*z+(107))*z+(-50))*z+(-108))*z+(104)))*x^2+(((((((-21)*z+(120))*z+(-165))*z+(-180))*z+(477))*z+(-36))*z+(-252)))*x^2+((((((((35)*z+(-160))*z+(60))*z+(580))*z+(-527))*z+(-624))*z+(501))*z+(270)))*x^2+(((((((((-35)*z+(120))*z+(110))*z+(-640))*z+(3))*z+(1084))*z+(-87))*z+(-612))*z+(-108)))*x^2+((((((((((21)*z+(-48))*z+(-141))*z+(318))*z+(339))*z+(-672))*z+(-390))*z+(456))*z+(219))*z+(-6)))*x^2+(((((((((((-7)*z+(8))*z+(63))*z+(-60))*z+(-204))*z+(144))*z+(284))*z+(-112))*z+(-150))*z+(6))*z+(9)))*x^2+(((((((1)*z^2+(-10))*z^2+(36))*z^2+(-56))*z^2+(35))*z^2+(-6))*z) : R), (((((-1)*z+(2))*x^2+(((2)*z+(-2))*z+(-3)))*x^2+(((-1)*z^2+(2))*z))*x : R)]

theorem checked23 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state22 x z) = state23 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state22, state23] <;> ring

def state24 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((7)*z+(-36))*z+(50))*z+(8))*z+(-40)))*x^2+((((((-21)*z+(90))*z+(-61))*z+(-150))*z+(131))*z+(58)))*x^2+(((((((35)*z+(-120))*z+(-25))*z+(360))*z+(-91))*z+(-260))*z+(4)))*x^2+((((((((-35)*z+(90))*z+(130))*z+(-380))*z+(-141))*z+(418))*z+(80))*z+(-64)))*x^2+(((((((((21)*z+(-36))*z+(-128))*z+(192))*z+(259))*z+(-288))*z+(-198))*z+(100))*z+(34)))*x^2+((((((((((-7)*z+(6))*z+(55))*z+(-38))*z+(-146))*z+(72))*z+(149))*z+(-38))*z+(-45))*z))*x^2+((((((1)*z^2+(-9))*z^2+(28))*z^2+(-35))*z^2+(15))*z^2+(-1)) : R), (((((((((((1)*z+(-6))*z+(12))*z+(-8))*x^2+(((((-6)*z+(29))*z+(-32))*z+(-28))*z+(48)))*x^2+(((((15)*z+(-55))*z^2+(154))*z+(-55))*z+(-106)))*x^2+(((((((-20)*z+(50))*z+(80))*z+(-206))*z+(-118))*z+(209))*z+(102)))*x^2+((((((((15)*z+(-20))*z+(-100))*z+(94))*z+(229))*z+(-91))*z+(-187))*z+(-38)))*x^2+(((((((((-6)*z+(1))*z+(48))*z+(2))*z+(-124))*z+(-32))*z+(102))*z+(50))*z+(2)))*x^2+((((((((((1)*z+(1))*z+(-8))*z+(-8))*z+(20))*z+(20))*z+(-15))*z+(-16))*z+(-1))*z+(1)))*x : R), (((((((((((((-1)*z+(8))*z+(-24))*z+(32))*z+(-16))*x^2+((((((7)*z+(-48))*z+(107))*z+(-50))*z+(-108))*z+(104)))*x^2+(((((((-21)*z+(120))*z+(-165))*z+(-180))*z+(477))*z+(-36))*z+(-252)))*x^2+((((((((35)*z+(-160))*z+(60))*z+(580))*z+(-527))*z+(-624))*z+(501))*z+(270)))*x^2+(((((((((-35)*z+(120))*z+(110))*z+(-640))*z+(3))*z+(1084))*z+(-87))*z+(-612))*z+(-108)))*x^2+((((((((((21)*z+(-48))*z+(-141))*z+(318))*z+(339))*z+(-672))*z+(-390))*z+(456))*z+(218))*z+(-4)))*x^2+(((((((((((-7)*z+(8))*z+(63))*z+(-60))*z+(-204))*z+(144))*z+(284))*z+(-112))*z+(-148))*z+(4))*z+(6)))*x^2+(((((((1)*z^2+(-10))*z^2+(36))*z^2+(-56))*z^2+(34))*z^2+(-4))*z))*x : R), ((((((((((((1)*z+(-8))*z+(24))*z+(-32))*z+(16))*x^2+((((((-7)*z+(48))*z+(-107))*z+(50))*z+(108))*z+(-104)))*x^2+(((((((21)*z+(-120))*z+(165))*z+(180))*z+(-477))*z+(36))*z+(252)))*x^2+((((((((-35)*z+(160))*z+(-60))*z+(-580))*z+(527))*z+(624))*z+(-501))*z+(-270)))*x^2+(((((((((35)*z+(-120))*z+(-110))*z+(640))*z+(-3))*z+(-1084))*z+(87))*z+(612))*z+(108)))*x^2+((((((((((-21)*z+(48))*z+(141))*z+(-318))*z+(-339))*z+(672))*z+(390))*z+(-456))*z+(-219))*z+(6)))*x^2+(((((((((((7)*z+(-8))*z+(-63))*z+(60))*z+(204))*z+(-144))*z+(-284))*z+(112))*z+(150))*z+(-6))*z+(-9)))*x^2+(((((((-1)*z^2+(10))*z^2+(-36))*z^2+(56))*z^2+(-35))*z^2+(6))*z) : R)]

theorem checked24 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state23 x z) = state24 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state23, state24] <;> ring

def state25 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((((((-1)*z+(6))*z+(-12))*z+(8))*x^2+(((((6)*z+(-29))*z+(32))*z+(28))*z+(-48)))*x^2+(((((-15)*z+(55))*z^2+(-154))*z+(55))*z+(106)))*x^2+(((((((20)*z+(-50))*z+(-80))*z+(206))*z+(118))*z+(-209))*z+(-102)))*x^2+((((((((-15)*z+(20))*z+(100))*z+(-94))*z+(-229))*z+(91))*z+(187))*z+(38)))*x^2+(((((((((6)*z+(-1))*z+(-48))*z+(-2))*z+(124))*z+(32))*z+(-102))*z+(-50))*z+(-2)))*x^2+((((((((((-1)*z+(-1))*z+(8))*z+(8))*z+(-20))*z+(-20))*z+(15))*z+(16))*z+(1))*z+(-1)))*x : R), ((((((((((((-1)*z+(8))*z+(-24))*z+(32))*z+(-16))*x^2+((((((7)*z+(-48))*z+(107))*z+(-50))*z+(-108))*z+(104)))*x^2+(((((((-21)*z+(120))*z+(-165))*z+(-180))*z+(477))*z+(-36))*z+(-252)))*x^2+((((((((35)*z+(-160))*z+(60))*z+(580))*z+(-527))*z+(-624))*z+(501))*z+(270)))*x^2+(((((((((-35)*z+(120))*z+(110))*z+(-640))*z+(3))*z+(1084))*z+(-87))*z+(-612))*z+(-108)))*x^2+((((((((((21)*z+(-48))*z+(-141))*z+(318))*z+(339))*z+(-672))*z+(-390))*z+(456))*z+(219))*z+(-6)))*x^2+(((((((((((-7)*z+(8))*z+(63))*z+(-60))*z+(-204))*z+(144))*z+(284))*z+(-112))*z+(-150))*z+(6))*z+(9)))*x^2+(((((((1)*z^2+(-10))*z^2+(36))*z^2+(-56))*z^2+(35))*z^2+(-6))*z) : R), (((((((((((((-1)*z+(8))*z+(-24))*z+(32))*z+(-16))*z)*x^2+(((((((7)*z+(-48))*z+(106))*z+(-43))*z+(-126))*z+(124))*z+(-8)))*x^2+((((((((-21)*z+(120))*z+(-159))*z+(-215))*z+(538))*z+(-40))*z+(-328))*z+(48)))*x^2+(((((((((35)*z+(-160))*z+(45))*z+(650))*z+(-582))*z+(-778))*z+(710))*z+(321))*z+(-106)))*x^2+((((((((((-35)*z+(120))*z+(130))*z+(-710))*z+(-27))*z+(1370))*z+(-175))*z+(-939))*z+(-1))*z+(102)))*x^2+(((((((((((21)*z+(-48))*z+(-156))*z+(353))*z+(419))*z+(-866))*z+(-525))*z+(776))*z+(315))*z+(-156))*z+(-36)))*x^2+((((((((((((-7)*z+(8))*z+(69))*z+(-67))*z+(-251))*z+(190))*z+(410))*z+(-204))*z+(-284))*z+(60))*z+(55))*z+(-1)))*x^2+(((((((1)*z^2+(-11))*z^2+(45))*z^2+(-84))*z^2+(70))*z^2+(-21))*z^2+(1)) : R), (((((((((((((1)*z+(-8))*z+(24))*z+(-32))*z+(16))*x^2+((((((-7)*z+(48))*z+(-106))*z+(44))*z+(120))*z+(-112)))*x^2+(((((((21)*z+(-120))*z+(159))*z+(209))*z+(-509))*z+(8))*z+(300)))*x^2+((((((((-35)*z+(160))*z+(-45))*z+(-635))*z+(527))*z+(778))*z+(-556))*z+(-376)))*x^2+(((((((((35)*z+(-120))*z+(-130))*z+(690))*z+(77))*z+(-1290))*z+(-31))*z+(821))*z+(210)))*x^2+((((((((((-21)*z+(48))*z+(156))*z+(-338))*z+(-439))*z+(766))*z+(619))*z+(-547))*z+(-406))*z+(-32)))*x^2+(((((((((((7)*z+(-8))*z+(-69))*z+(61))*z+(252))*z+(-142))*z+(-408))*z+(80))*z+(252))*z+(44))*z+(-7)))*x^2+(((((((((((-1)*z^2+(11))*z+(1))*z+(-44))*z+(-8))*z+(76))*z+(20))*z+(-50))*z+(-16))*z+(5))*z+(1)))*x : R)]

theorem checked25 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state24 x z) = state25 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state24, state25] <;> ring

def state26 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((((((1)*z+(-8))*z+(24))*z+(-32))*z+(16))*x^2+((((((-7)*z+(48))*z+(-107))*z+(50))*z+(108))*z+(-104)))*x^2+(((((((21)*z+(-120))*z+(165))*z+(180))*z+(-477))*z+(36))*z+(252)))*x^2+((((((((-35)*z+(160))*z+(-60))*z+(-580))*z+(527))*z+(624))*z+(-501))*z+(-270)))*x^2+(((((((((35)*z+(-120))*z+(-110))*z+(640))*z+(-3))*z+(-1084))*z+(87))*z+(612))*z+(108)))*x^2+((((((((((-21)*z+(48))*z+(141))*z+(-318))*z+(-339))*z+(672))*z+(390))*z+(-456))*z+(-219))*z+(6)))*x^2+(((((((((((7)*z+(-8))*z+(-63))*z+(60))*z+(204))*z+(-144))*z+(-284))*z+(112))*z+(150))*z+(-6))*z+(-9)))*x^2+(((((((-1)*z^2+(10))*z^2+(-36))*z^2+(56))*z^2+(-35))*z^2+(6))*z) : R), (((((((((((((-1)*z+(8))*z+(-24))*z+(32))*z+(-16))*x^2+((((((7)*z+(-48))*z+(106))*z+(-44))*z+(-120))*z+(112)))*x^2+(((((((-21)*z+(120))*z+(-159))*z+(-209))*z+(509))*z+(-8))*z+(-300)))*x^2+((((((((35)*z+(-160))*z+(45))*z+(635))*z+(-527))*z+(-778))*z+(556))*z+(376)))*x^2+(((((((((-35)*z+(120))*z+(130))*z+(-690))*z+(-77))*z+(1290))*z+(31))*z+(-821))*z+(-210)))*x^2+((((((((((21)*z+(-48))*z+(-156))*z+(338))*z+(439))*z+(-766))*z+(-619))*z+(547))*z+(406))*z+(32)))*x^2+(((((((((((-7)*z+(8))*z+(69))*z+(-61))*z+(-252))*z+(142))*z+(408))*z+(-80))*z+(-252))*z+(-44))*z+(7)))*x^2+(((((((((((1)*z^2+(-11))*z+(-1))*z+(44))*z+(8))*z+(-76))*z+(-20))*z+(50))*z+(16))*z+(-5))*z+(-1)))*x : R), (((((((((((((-1)*z+(8))*z+(-24))*z+(32))*z+(-16))*x^2+((((((7)*z+(-48))*z+(106))*z+(-44))*z+(-120))*z+(112)))*x^2+(((((((-21)*z+(120))*z+(-159))*z+(-209))*z+(509))*z+(-8))*z+(-300)))*x^2+((((((((35)*z+(-160))*z+(45))*z+(635))*z+(-527))*z+(-778))*z+(556))*z+(376)))*x^2+(((((((((-35)*z+(120))*z+(130))*z+(-690))*z+(-77))*z+(1290))*z+(31))*z+(-821))*z+(-210)))*x^2+((((((((((21)*z+(-48))*z+(-156))*z+(338))*z+(439))*z+(-766))*z+(-619))*z+(547))*z+(406))*z+(32)))*x^2+(((((((((((-7)*z+(8))*z+(69))*z+(-61))*z+(-252))*z+(142))*z+(408))*z+(-80))*z+(-252))*z+(-44))*z+(7)))*x^2+(((((((((((1)*z^2+(-11))*z+(-1))*z+(44))*z+(8))*z+(-76))*z+(-20))*z+(50))*z+(16))*z+(-5))*z+(-1)))*x : R), (((((((((((((1)*z+(-8))*z+(24))*z+(-32))*z+(16))*x^2+((((((-8)*z+(56))*z+(-130))*z+(76))*z+(104))*z+(-112)))*x^2+(((((((28)*z+(-168))*z+(265))*z+(166))*z+(-635))*z+(132))*z+(292)))*x^2+((((((((-56)*z+(280))*z+(-204))*z+(-850))*z+(1065))*z+(738))*z+(-884))*z+(-328)))*x^2+(((((((((70)*z+(-280))*z+(-85))*z+(1340))*z+(-505))*z+(-2068))*z+(679))*z+(1142))*z+(104)))*x^2+((((((((((-56)*z+(168))*z+(286))*z+(-1048))*z+(-466))*z+(2136))*z+(444))*z+(-1486))*z+(-407))*z+(70)))*x^2+(((((((((((28)*z+(-56))*z+(-225))*z+(414))*z+(671))*z+(-1008))*z+(-933))*z+(856))*z+(567))*z+(-112))*z+(-43)))*x^2+((((((((((((-8)*z+(8))*z+(80))*z+(-66))*z+(-295))*z+(182))*z+(486))*z+(-184))*z+(-334))*z+(44))*z+(60))*z))*x^2+(((((((1)*z^2+(-11))*z^2+(45))*z^2+(-84))*z^2+(70))*z^2+(-21))*z^2+(1)) : R)]

theorem checked26 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state25 x z) = state26 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state25, state26] <;> ring

theorem step_tail {R : Type*} [CommRing R] (x z : R)
    (a : Bool × Bool) (w : List (Bool × Bool)) (c d : Coeff R)
    (hc : coefficients x x z w=c) (hd : step x x z a c=d) :
    coefficients x x z (a::w)=d := by
  rw [coefficients, hc]
  exact hd

theorem suffix0 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [] = state0 x z := rfl

theorem suffix1 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true)] = state1 x z := by
  exact step_tail x z (false, true) [] (state0 x z) (state1 x z)
    (suffix0 x z) (checked1 x z)

theorem suffix2 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, true)] = state2 x z := by
  exact step_tail x z (true, false) [(false, true)] (state1 x z) (state2 x z)
    (suffix1 x z) (checked2 x z)

theorem suffix3 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, false), (false, true)] = state3 x z := by
  exact step_tail x z (false, false) [(true, false), (false, true)] (state2 x z) (state3 x z)
    (suffix2 x z) (checked3 x z)

theorem suffix4 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, false), (true, false), (false, true)] = state4 x z := by
  exact step_tail x z (true, true) [(false, false), (true, false), (false, true)] (state3 x z) (state4 x z)
    (suffix3 x z) (checked4 x z)

theorem suffix5 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, true), (false, false), (true, false), (false, true)] = state5 x z := by
  exact step_tail x z (false, false) [(true, true), (false, false), (true, false), (false, true)] (state4 x z) (state5 x z)
    (suffix4 x z) (checked5 x z)

theorem suffix6 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state6 x z := by
  exact step_tail x z (true, false) [(false, false), (true, true), (false, false), (true, false), (false, true)] (state5 x z) (state6 x z)
    (suffix5 x z) (checked6 x z)

theorem suffix7 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state7 x z := by
  exact step_tail x z (false, true) [(true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state6 x z) (state7 x z)
    (suffix6 x z) (checked7 x z)

theorem suffix8 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state8 x z := by
  exact step_tail x z (true, false) [(false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state7 x z) (state8 x z)
    (suffix7 x z) (checked8 x z)

theorem suffix9 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state9 x z := by
  exact step_tail x z (false, false) [(true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state8 x z) (state9 x z)
    (suffix8 x z) (checked9 x z)

theorem suffix10 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state10 x z := by
  exact step_tail x z (true, true) [(false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state9 x z) (state10 x z)
    (suffix9 x z) (checked10 x z)

theorem suffix11 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state11 x z := by
  exact step_tail x z (false, true) [(true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state10 x z) (state11 x z)
    (suffix10 x z) (checked11 x z)

theorem suffix12 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state12 x z := by
  exact step_tail x z (true, false) [(false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state11 x z) (state12 x z)
    (suffix11 x z) (checked12 x z)

theorem suffix13 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state13 x z := by
  exact step_tail x z (false, true) [(true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state12 x z) (state13 x z)
    (suffix12 x z) (checked13 x z)

theorem suffix14 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state14 x z := by
  exact step_tail x z (true, true) [(false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state13 x z) (state14 x z)
    (suffix13 x z) (checked14 x z)

theorem suffix15 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state15 x z := by
  exact step_tail x z (false, false) [(true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state14 x z) (state15 x z)
    (suffix14 x z) (checked15 x z)

theorem suffix16 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state16 x z := by
  exact step_tail x z (true, true) [(false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state15 x z) (state16 x z)
    (suffix15 x z) (checked16 x z)

theorem suffix17 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state17 x z := by
  exact step_tail x z (false, true) [(true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state16 x z) (state17 x z)
    (suffix16 x z) (checked17 x z)

theorem suffix18 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state18 x z := by
  exact step_tail x z (true, false) [(false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state17 x z) (state18 x z)
    (suffix17 x z) (checked18 x z)

theorem suffix19 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state19 x z := by
  exact step_tail x z (false, false) [(true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state18 x z) (state19 x z)
    (suffix18 x z) (checked19 x z)

theorem suffix20 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state20 x z := by
  exact step_tail x z (true, true) [(false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state19 x z) (state20 x z)
    (suffix19 x z) (checked20 x z)

theorem suffix21 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state21 x z := by
  exact step_tail x z (false, false) [(true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state20 x z) (state21 x z)
    (suffix20 x z) (checked21 x z)

theorem suffix22 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state22 x z := by
  exact step_tail x z (true, false) [(false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state21 x z) (state22 x z)
    (suffix21 x z) (checked22 x z)

theorem suffix23 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state23 x z := by
  exact step_tail x z (false, true) [(true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state22 x z) (state23 x z)
    (suffix22 x z) (checked23 x z)

theorem suffix24 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state24 x z := by
  exact step_tail x z (true, false) [(false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state23 x z) (state24 x z)
    (suffix23 x z) (checked24 x z)

theorem suffix25 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state25 x z := by
  exact step_tail x z (false, false) [(true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state24 x z) (state25 x z)
    (suffix24 x z) (checked25 x z)

theorem suffix26 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] = state26 x z := by
  exact step_tail x z (true, true) [(false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] (state25 x z) (state26 x z)
    (suffix25 x z) (checked26 x z)

theorem normal_checked {R : Type*} [CommRing R] (x z : R) :
    normal 27 17 x z = state26 x z := by
  have hw : signedWord (schubertWord 27 17) = [(true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true), (true, true), (false, false), (true, true), (false, true), (true, false), (false, true), (true, true), (false, false), (true, false), (false, true), (true, false), (false, false), (true, true), (false, false), (true, false), (false, true)] := by decide +kernel
  rw [normal, hw]
  exact suffix26 x z

theorem normal_symmetric {R : Type*} [CommRing R] (x z : R) :
    normal 27 17 x z 1 = normal 27 17 x z 2 := by rw [normal_checked]; rfl

def phi {R : Type*} [CommRing R] (x z : R) : R :=
  (((((((((((((1)*z+(-10))*z+(40))*z+(-80))*z+(80))*z+(-32))*x^2+(((((((-8)*z+(71))*z+(-233))*z+(304))*z+(8))*z+(-368))*z+(240)))*x^2+((((((((28)*z+(-217))*z+(546))*z+(-210))*z+(-1117))*z+(1326))*z+(260))*z+(-696)))*x^2+(((((((((-56)*z+(371))*z+(-623))*z+(-721))*z+(2715))*z+(-674))*z+(-2877))*z+(1148))*z+(956)))*x^2+((((((((((70)*z+(-385))*z+(280))*z+(1715))*z+(-2595))*z+(-2220))*z+(4564))*z+(1118))*z+(-2360))*z+(-584)))*x^2+(((((((((((-56)*z+(245))*z+(105))*z+(-1610))*z+(810))*z+(3681))*z+(-2461))*z+(-3633))*z+(1713))*z+(1495))*z+(70)))*x^2+((((((((((((28)*z+(-91))*z+(-182))*z+(756))*z+(337))*z+(-2249))*z+(-122))*z+(2869))*z+(21))*z+(-1387))*z+(-194))*z+(56)))*x^2+(((((((((((((-8)*z+(17))*z+(79))*z+(-165))*z+(-293))*z+(581))*z+(516))*z+(-890))*z+(-454))*z+(540))*z+(182))*z+(-71))*z+(-10)))*x^2+((((((((((((((1)*z+(-1))*z+(-12))*z+(11))*z+(55))*z+(-45))*z+(-120))*z+(84))*z+(126))*z+(-70))*z+(-56))*z+(21))*z+(7))*z+(-1))

theorem equation_eq {R : Type*} [CommRing R] (x z : R) :
    SchubertTrace.equation 27 17 x z = phi x z := by
  simp [SchubertTrace.equation, normal_checked, state26, phi]; ring

def factor0 {R : Type*} [CommRing R] (x z : R) : R :=
  (((1)*z+(-2))*x^2+(((-2)*z+(2))*z+(4)))*x^2+(((1)*z^2+(-3))*z+(-1))

def factor1 {R : Type*} [CommRing R] (x z : R) : R :=
  ((((((((((1)*z+(-8))*z+(24))*z+(-32))*z+(16))*x^2+((((((-6)*z+(41))*z+(-91))*z+(42))*z+(92))*z+(-88)))*x^2+(((((((15)*z+(-85))*z+(115))*z+(131))*z+(-343))*z+(40))*z+(164)))*x^2+((((((((-20)*z+(90))*z+(-30))*z+(-334))*z+(315))*z+(321))*z+(-297))*z+(-106)))*x^2+(((((((((15)*z+(-50))*z+(-50))*z+(276))*z+(-22))*z+(-448))*z+(110))*z+(213))*z+(-2)))*x^2+((((((((((-6)*z+(13))*z+(41))*z+(-92))*z+(-85))*z+(202))*z+(55))*z+(-141))*z+(-9))*z+(14)))*x^2+(((((((((((1)*z+(-1))*z+(-9))*z+(9))*z+(27))*z+(-27))*z+(-30))*z+(30))*z+(9))*z+(-10))*z+(1))

theorem factorization {R : Type*} [CommRing R] (x z : R) :
    phi x z = (factor0 x z)^1 * (factor1 x z)^1 := by
  simp only [phi, factor0, factor1]; ring

theorem phi_at_two {R : Type*} [CommRing R] (x : R) : phi x 2=1 := by
  simp only [phi]; ring

theorem full_trace_set {K : Type*} [Field K] [IsAlgClosed K] (x z : K) :
    (∃ ρ : Presentations.SchubertGroup 27 17 →* SL2 K,
      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧
      Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*
        (ρ (PresentedGroup.of false) : Mat K))=z) ↔
      phi x z=0 ∨ z=x^2-2 := by
  simpa only [equation_eq] using SchubertTrace.character_trace_set 27 17 normal_symmetric x z

theorem trefoil_parabolic_point_rejected : phi (2:ℚ) 1 ≠ 0 := by
  norm_num [phi]

end JonesRec.Character.Curves.K811
#print axioms JonesRec.Character.Curves.K811.normal_symmetric
#print axioms JonesRec.Character.Curves.K811.equation_eq
#print axioms JonesRec.Character.Curves.K811.factorization

#print axioms JonesRec.Character.Curves.K811.full_trace_set