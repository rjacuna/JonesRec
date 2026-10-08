import JonesRec.Character.SchubertTrace

/-! Generated full trace equation. Every polynomial transition is checked. -/
set_option maxHeartbeats 4000000
set_option maxRecDepth 8000

namespace JonesRec.Character.Curves.K96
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
  ![(0 : R), (0 : R), (0 : R), (1 : R)]

theorem checked2 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state1 x z) = state2 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state1, state2] <;> ring

def state3 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((-1)*x : R), (1 : R), ((1)*z : R), (0 : R)]

theorem checked3 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state2 x z) = state3 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state2, state3] <;> ring

def state4 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(-1 : R), (0 : R), (0 : R), ((1)*z : R)]

theorem checked4 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state3 x z) = state4 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state3, state4] <;> ring

def state5 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((-1)*z)*x : R), ((1)*z : R), ((1)*z^2+(-1) : R), (0 : R)]

theorem checked5 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state4 x z) = state5 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state4, state5] <;> ring

def state6 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((-1)*z)*x^2+((1)*z) : R), (((1)*z)*x : R), (((1)*z^2+(-1))*x : R), ((-1)*z^2+(1) : R)]

theorem checked6 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state5 x z) = state6 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state5, state6] <;> ring

def state7 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((-1)*z+(1))*z)*x : R), ((1)*z^2+(-1) : R), (((1)*z^2+(-2))*z : R), ((((-1)*z+(1))*z+(1))*x : R)]

theorem checked7 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state6 x z) = state7 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state6, state7] <;> ring

def state8 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((-1)*z+(1))*z)*x^2+((1)*z^2+(-1)) : R), ((((1)*z+(-1))*z)*x : R), (((((1)*z+(-1))*z+(-1))*z+(1))*x : R), (((-1)*z^2+(2))*z : R)]

theorem checked8 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state7 x z) = state8 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state7, state8] <;> ring

def state9 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((-1)*z+(1))*z+(1))*z)*x : R), (((1)*z^2+(-2))*z : R), (((1)*z^2+(-3))*z^2+(1) : R), (((((-1)*z+(1))*z+(1))*z)*x : R)]

theorem checked9 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state8 x z) = state9 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state8, state9] <;> ring

def state10 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((-1)*z+(1))*z+(1))*z)*x^2+(((1)*z^2+(-2))*z) : R), (((((1)*z+(-1))*z+(-1))*z)*x : R), ((((((1)*z+(-1))*z+(-2))*z+(1))*z+(1))*x : R), (((-1)*z^2+(3))*z^2+(-1) : R)]

theorem checked10 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state9 x z) = state10 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state9, state10] <;> ring

def state11 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((-1)*z+(1))*z+(1))*z)*x^2+((((1)*z^2+(-2))*z+(-1))*z))*x : R), (((((1)*z+(-1))*z+(-1))*z)*x^2+(((-1)*z^2+(3))*z^2+(-1)) : R), ((((((1)*z+(-1))*z+(-2))*z+(1))*z+(1))*x^2+((((-1)*z^2+(4))*z^2+(-3))*z) : R), (((((-1)*z+(1))*z+(1))*z)*x : R)]

theorem checked11 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state10 x z) = state11 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state10, state11] <;> ring

def state12 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((-1)*z+(1))*z+(1))*z)*x^2+(((1)*z^2+(-3))*z^2+(1)) : R), ((((1)*z+(-1))*z+(-1))*x : R), (((((1)*z+(-1))*z+(-1))*z)*x : R), ((((((1)*z+(-2))*z+(-1))*z+(2))*z+(1))*x^2+((((-1)*z^2+(4))*z^2+(-3))*z) : R)]

theorem checked12 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state11 x z) = state12 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state11, state12] <;> ring

def state13 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((-1)*z+(2))*z^2+(-1))*z)*x^2+((((1)*z^2+(-4))*z^2+(3))*z))*x : R), (((((1)*z+(-2))*z^2+(1))*z)*x^2+((((-1)*z^2+(4))*z^2+(-3))*z) : R), ((((((1)*z+(-2))*z+(-1))*z+(3))*z^2+(-1))*x^2+((((-1)*z^2+(5))*z^2+(-6))*z^2+(1)) : R), ((((-1)*z+(1))*z+(1))*x : R)]

theorem checked13 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state12 x z) = state13 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state12, state13] <;> ring

def state14 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((-1)*z+(2))*z^2+(-1))*z)*x^2+((((1)*z^2+(-4))*z^2+(3))*z) : R), (0 : R), ((((1)*z+(-1))*z+(-1))*x : R), (((((((1)*z+(-2))*z+(-1))*z+(2))*z+(1))*z)*x^2+((((-1)*z^2+(5))*z^2+(-6))*z^2+(1)) : R)]

theorem checked14 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state13 x z) = state14 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state13, state14] <;> ring

def state15 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((-1)*z+(2))*z+(1))*z+(-2))*z+(-1))*z)*x^2+(((((1)*z^2+(-5))*z^2+(5))*z+(1))*z))*x : R), (((((((1)*z+(-2))*z+(-1))*z+(2))*z+(1))*z)*x^2+((((-1)*z^2+(5))*z^2+(-6))*z^2+(1)) : R), ((((((((1)*z+(-2))*z+(-2))*z+(4))*z+(2))*z+(-2))*z+(-1))*x^2+(((((-1)*z^2+(6))*z^2+(-10))*z^2+(4))*z) : R), (0 : R)]

theorem checked15 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state14 x z) = state15 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state14, state15] <;> ring

def state16 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((-1)*z+(2))*z+(1))*z+(-2))*z+(-1))*z)*x^2+((((1)*z^2+(-5))*z^2+(6))*z^2+(-1)) : R), ((((-1)*z+(1))*z+(1))*x : R), (0 : R), ((((((((1)*z+(-2))*z+(-2))*z+(4))*z+(2))*z+(-2))*z+(-1))*x^2+(((((-1)*z^2+(6))*z^2+(-10))*z^2+(4))*z) : R)]

theorem checked16 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state15 x z) = state16 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state15, state16] <;> ring

def state17 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((1)*z+(-3))*z^2+(5))*z+(-1))*z+(-2))*z)*x^2+((((((((-1)*z+(1))*z+(6))*z+(-5))*z+(-9))*z+(5))*z+(3))*z+(-1)))*x : R), ((((((((-1)*z+(2))*z+(2))*z+(-4))*z+(-2))*z+(2))*z+(1))*x^2+(((((1)*z^2+(-6))*z^2+(10))*z^2+(-4))*z) : R), (((((((((-1)*z+(2))*z+(3))*z+(-6))*z+(-3))*z+(5))*z+(1))*z+(-1))*x^2+(((((1)*z^2+(-7))*z^2+(15))*z^2+(-10))*z^2+(1)) : R), (((((((((1)*z+(-2))*z+(-2))*z+(4))*z+(2))*z+(-2))*z+(-1))*x^2+((((((-1)*z^2+(6))*z^2+(-10))*z+(-1))*z+(5))*z+(1)))*x : R)]

theorem checked17 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state16 x z) = state17 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state16, state17] <;> ring

def state18 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((1)*z+(-3))*z^2+(5))*z+(-1))*z+(-2))*z)*x^2+(((((((-1)*z^2+(8))*z+(-3))*z+(-13))*z+(3))*z+(5))*z))*x^2+(((((1)*z^2+(-6))*z^2+(10))*z^2+(-4))*z) : R), ((((((((-1)*z+(3))*z^2+(-5))*z+(1))*z+(2))*z)*x^2+((((((((1)*z+(-1))*z+(-6))*z+(5))*z+(9))*z+(-5))*z+(-3))*z+(1)))*x : R), ((((((((((-1)*z+(3))*z+(1))*z+(-8))*z+(1))*z+(7))*z+(-1))*z+(-2))*x^2+(((((((((1)*z+(-1))*z+(-7))*z+(6))*z+(15))*z+(-10))*z+(-11))*z+(5))*z+(2)))*x : R), (((((((((1)*z+(-2))*z+(-3))*z+(6))*z+(3))*z+(-5))*z+(-1))*z+(1))*x^2+(((((-1)*z^2+(7))*z^2+(-15))*z^2+(10))*z^2+(-1)) : R)]

theorem checked18 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state17 x z) = state18 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state17, state18] <;> ring

def state19 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((1)*z+(-3))*z^2+(5))*z+(-1))*z+(-2))*z^2)*x^2+((((((((-1)*z+(1))*z+(6))*z+(-5))*z+(-9))*z+(5))*z+(2))*z^2+(1)))*x : R), (((((((((-1)*z+(2))*z+(3))*z+(-6))*z+(-3))*z+(5))*z+(1))*z+(-1))*x^2+(((((1)*z^2+(-7))*z^2+(15))*z^2+(-10))*z^2+(1)) : R), ((((((((((-1)*z+(2))*z+(4))*z+(-8))*z+(-5))*z+(9))*z+(3))*z+(-3))*z+(-1))*x^2+((((((1)*z^2+(-8))*z^2+(21))*z^2+(-20))*z^2+(5))*z) : R), (((((((((1)*z+(-3))*z^2+(6))*z+(-2))*z+(-4))*z+(1))*z+(1))*x^2+(((((((((-1)*z+(1))*z+(6))*z+(-6))*z+(-10))*z+(9))*z+(5))*z+(-3))*z))*x : R)]

theorem checked19 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state18 x z) = state19 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state18, state19] <;> ring

def state20 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((1)*z+(-3))*z^2+(5))*z+(-1))*z+(-2))*z^2)*x^2+((((((((-1)*z^2+(8))*z+(-2))*z+(-15))*z+(2))*z+(7))*z+(1))*z))*x^2+(((((1)*z^2+(-7))*z^2+(15))*z^2+(-10))*z^2+(1)) : R), ((((((((-1)*z+(3))*z^2+(-5))*z+(1))*z+(2))*z^2)*x^2+((((((((1)*z+(-1))*z+(-6))*z+(5))*z+(9))*z+(-5))*z+(-2))*z^2+(-1)))*x : R), (((((((((((-1)*z+(3))*z+(1))*z+(-8))*z+(1))*z+(7))*z+(-1))*z+(-2))*z)*x^2+((((((((((1)*z+(-1))*z+(-7))*z+(6))*z+(15))*z+(-10))*z+(-11))*z+(5))*z+(2))*z))*x : R), ((((((((((1)*z+(-2))*z+(-4))*z+(8))*z+(5))*z+(-9))*z+(-3))*z+(3))*z+(1))*x^2+((((((-1)*z^2+(8))*z^2+(-21))*z^2+(20))*z^2+(-5))*z) : R)]

theorem checked20 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, false) (state19 x z) = state20 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state19, state20] <;> ring

def state21 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((((((1)*z+(-3))*z+(-1))*z+(8))*z+(-1))*z+(-7))*z+(1))*z+(2))*z)*x^2+((((((((((-1)*z+(1))*z+(7))*z+(-6))*z+(-15))*z+(10))*z+(11))*z+(-5))*z+(-2))*z+(1)))*x : R), ((((((((((-1)*z+(2))*z+(4))*z+(-8))*z+(-5))*z+(9))*z+(3))*z+(-3))*z+(-1))*x^2+((((((1)*z^2+(-8))*z^2+(21))*z^2+(-20))*z^2+(5))*z) : R), (((((((((((-1)*z+(2))*z+(5))*z+(-10))*z+(-8))*z+(15))*z+(6))*z+(-8))*z+(-2))*z+(1))*x^2+((((((1)*z^2+(-9))*z^2+(28))*z^2+(-35))*z^2+(15))*z^2+(-1)) : R), ((((((((((1)*z+(-3))*z+(-1))*z+(8))*z^2+(-8))*z+(-1))*z+(3))*z+(1))*x^2+((((((((((-1)*z+(1))*z+(7))*z+(-6))*z+(-16))*z+(9))*z+(15))*z+(-2))*z+(-5))*z+(-1)))*x : R)]

theorem checked21 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, false) (state20 x z) = state21 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state20, state21] <;> ring

def state22 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((((1)*z+(-2))*z+(-4))*z+(8))*z+(5))*z+(-9))*z+(-3))*z+(3))*z+(1))*x^2+((((((-1)*z^2+(8))*z^2+(-21))*z^2+(20))*z^2+(-5))*z) : R), (((((((((-1)*z+(3))*z^2+(-6))*z+(2))*z+(4))*z+(-1))*z+(-1))*x^2+(((((((((1)*z+(-1))*z+(-6))*z+(6))*z+(10))*z+(-9))*z+(-5))*z+(3))*z+(1)))*x : R), ((((((((((-1)*z+(3))*z+(1))*z+(-8))*z^2+(8))*z+(1))*z+(-3))*z+(-1))*x^2+((((((((((1)*z+(-1))*z+(-7))*z+(6))*z+(16))*z+(-9))*z+(-15))*z+(2))*z+(5))*z+(1)))*x : R), ((((((((((1)*z+(-3))*z+(-1))*z+(8))*z^2+(-8))*z+(-1))*z+(3))*z+(1))*x^2+((((((((((-2)*z+(3))*z+(12))*z+(-16))*z+(-24))*z+(24))*z+(21))*z+(-10))*z+(-7))*z))*x^2+((((((1)*z^2+(-9))*z^2+(28))*z^2+(-35))*z^2+(15))*z^2+(-1)) : R)]

theorem checked22 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state21 x z) = state22 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state21, state22] <;> ring

def state23 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((((((-1)*z+(4))*z+(-2))*z+(-8))*z+(6))*z+(6))*z+(-3))*z+(-2))*z)*x^2+((((((((((2)*z+(-4))*z+(-11))*z+(21))*z+(20))*z+(-32))*z+(-16))*z+(13))*z+(6))*z))*x^2+((((((((((-1)*z^2+(9))*z+(1))*z+(-28))*z+(-6))*z+(35))*z+(10))*z+(-14))*z+(-4))*z))*x : R), (((((((((((1)*z+(-4))*z+(2))*z+(8))*z+(-6))*z+(-6))*z+(3))*z+(2))*z)*x^2+((((((((((-2)*z+(4))*z+(11))*z+(-22))*z+(-18))*z+(34))*z+(12))*z+(-15))*z+(-4))*z+(1)))*x^2+((((((1)*z^2+(-9))*z^2+(28))*z^2+(-35))*z^2+(15))*z^2+(-1)) : R), ((((((((((((1)*z+(-4))*z+(1))*z+(12))*z+(-8))*z+(-14))*z+(9))*z+(8))*z+(-3))*z+(-2))*x^2+(((((((((((-2)*z+(4))*z+(13))*z+(-26))*z+(-28))*z+(54))*z+(27))*z+(-43))*z+(-13))*z+(11))*z+(3)))*x^2+(((((((1)*z^2+(-10))*z^2+(36))*z^2+(-56))*z^2+(35))*z^2+(-6))*z) : R), (((((((((1)*z+(-3))*z^2+(6))*z+(-2))*z+(-4))*z+(1))*z+(1))*x^2+(((((((((-1)*z+(1))*z+(6))*z+(-6))*z+(-10))*z+(9))*z+(5))*z+(-3))*z+(-1)))*x : R)]

theorem checked23 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state22 x z) = state23 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state22, state23] <;> ring

def state24 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((((((-1)*z+(4))*z+(-2))*z+(-8))*z+(6))*z+(6))*z+(-3))*z+(-2))*z)*x^2+((((((((((2)*z+(-4))*z+(-11))*z+(22))*z+(18))*z+(-34))*z+(-12))*z+(15))*z+(4))*z+(-1)))*x^2+((((((-1)*z^2+(9))*z^2+(-28))*z^2+(35))*z^2+(-15))*z^2+(1)) : R), (((((((((-1)*z+(2))*z+(2))*z+(-4))*z+(-2))*z+(2))*z+(1))*x^2+((((((1)*z^2+(-6))*z^2+(10))*z+(1))*z+(-4))*z+(-1)))*x : R), (((((((((-1)*z+(3))*z^2+(-6))*z+(2))*z+(4))*z+(-1))*z+(-1))*x^2+(((((((((1)*z+(-1))*z+(-6))*z+(6))*z+(10))*z+(-9))*z+(-5))*z+(3))*z+(1)))*x : R), ((((((((((((1)*z+(-4))*z+(2))*z+(9))*z+(-8))*z+(-8))*z+(7))*z+(4))*z+(-2))*z+(-1))*x^2+(((((((((((-2)*z+(4))*z+(12))*z+(-25))*z+(-22))*z+(48))*z+(17))*z+(-34))*z+(-8))*z+(8))*z+(2)))*x^2+(((((((1)*z^2+(-10))*z^2+(36))*z^2+(-56))*z^2+(35))*z^2+(-6))*z) : R)]

theorem checked24 {R : Type*} [CommRing R] (x z : R) :
    step x x z (true, true) (state23 x z) = state24 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state23, state24] <;> ring

def state25 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![((((((((((((-1)*z+(4))*z+(-2))*z+(-8))*z+(6))*z+(6))*z+(-3))*z+(-2))*z^2)*x^2+(((((((((((2)*z+(-4))*z+(-12))*z+(24))*z+(21))*z+(-40))*z+(-15))*z+(20))*z+(5))*z+(-2))*z))*x^2+((((((((-1)*z^2+(10))*z^2+(-35))*z^2+(50))*z^2+(-25))*z+(1))*z+(2))*z+(-1)))*x : R), (((((((((((1)*z+(-4))*z+(2))*z+(8))*z+(-6))*z+(-6))*z+(3))*z+(2))*z^2)*x^2+(((((((((((-2)*z+(4))*z+(12))*z+(-24))*z+(-22))*z+(42))*z+(17))*z+(-24))*z+(-7))*z+(4))*z+(1)))*x^2+(((((((1)*z^2+(-10))*z^2+(36))*z^2+(-56))*z^2+(35))*z^2+(-6))*z) : R), (((((((((((((1)*z+(-4))*z+(1))*z+(12))*z+(-8))*z+(-14))*z+(9))*z+(8))*z+(-3))*z+(-2))*z)*x^2+((((((((((((-2)*z+(4))*z+(14))*z+(-28))*z+(-33))*z+(64))*z+(35))*z+(-58))*z+(-19))*z+(19))*z+(5))*z+(-1)))*x^2+(((((((1)*z^2+(-11))*z^2+(45))*z^2+(-84))*z^2+(70))*z^2+(-21))*z^2+(1)) : R), (((((((((1)*z+(-2))*z+(-2))*z+(4))*z+(2))*z+(-2))*z+(-1))*x^2+((((((-1)*z^2+(6))*z^2+(-10))*z+(-1))*z+(4))*z+(1)))*x : R)]

theorem checked25 {R : Type*} [CommRing R] (x z : R) :
    step x x z (false, true) (state24 x z) = state25 x z := by
  ext i; fin_cases i <;>
    dsimp [step, leftA, leftB, state24, state25] <;> ring

def state26 {R : Type*} [CommRing R] (x z : R) : Coeff R :=
  ![(((((((((((-1)*z+(4))*z+(-2))*z+(-8))*z+(6))*z+(6))*z+(-3))*z+(-2))*z^2)*x^2+(((((((((((2)*z+(-4))*z+(-12))*z+(24))*z+(22))*z+(-42))*z+(-17))*z+(24))*z+(7))*z+(-4))*z+(-1)))*x^2+(((((((-1)*z^2+(10))*z^2+(-36))*z^2+(56))*z^2+(-35))*z^2+(6))*z) : R), (((((((((-1)*z+(2))*z+(2))*z+(-4))*z+(-2))*z+(2))*z+(1))*x^2+((((((1)*z^2+(-6))*z^2+(10))*z+(1))*z+(-4))*z+(-1)))*x : R), (((((((((-1)*z+(2))*z+(2))*z+(-4))*z+(-2))*z+(2))*z+(1))*x^2+((((((1)*z^2+(-6))*z^2+(10))*z+(1))*z+(-4))*z+(-1)))*x : R), (((((((((((((1)*z+(-4))*z+(1))*z+(12))*z+(-7))*z+(-16))*z+(7))*z+(12))*z+(-1))*z+(-4))*z+(-1))*x^2+((((((((((((-2)*z+(4))*z+(14))*z+(-28))*z+(-34))*z+(64))*z+(41))*z+(-58))*z+(-29))*z+(18))*z+(9))*z))*x^2+(((((((1)*z^2+(-11))*z^2+(45))*z^2+(-84))*z^2+(70))*z^2+(-21))*z^2+(1)) : R)]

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
    coefficients x x z [(true, true), (false, true)] = state2 x z := by
  exact step_tail x z (true, true) [(false, true)] (state1 x z) (state2 x z)
    (suffix1 x z) (checked2 x z)

theorem suffix3 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, true), (false, true)] = state3 x z := by
  exact step_tail x z (false, true) [(true, true), (false, true)] (state2 x z) (state3 x z)
    (suffix2 x z) (checked3 x z)

theorem suffix4 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, true), (true, true), (false, true)] = state4 x z := by
  exact step_tail x z (true, true) [(false, true), (true, true), (false, true)] (state3 x z) (state4 x z)
    (suffix3 x z) (checked4 x z)

theorem suffix5 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, true), (false, true), (true, true), (false, true)] = state5 x z := by
  exact step_tail x z (false, true) [(true, true), (false, true), (true, true), (false, true)] (state4 x z) (state5 x z)
    (suffix4 x z) (checked5 x z)

theorem suffix6 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state6 x z := by
  exact step_tail x z (true, false) [(false, true), (true, true), (false, true), (true, true), (false, true)] (state5 x z) (state6 x z)
    (suffix5 x z) (checked6 x z)

theorem suffix7 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state7 x z := by
  exact step_tail x z (false, false) [(true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state6 x z) (state7 x z)
    (suffix6 x z) (checked7 x z)

theorem suffix8 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state8 x z := by
  exact step_tail x z (true, false) [(false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state7 x z) (state8 x z)
    (suffix7 x z) (checked8 x z)

theorem suffix9 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state9 x z := by
  exact step_tail x z (false, false) [(true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state8 x z) (state9 x z)
    (suffix8 x z) (checked9 x z)

theorem suffix10 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state10 x z := by
  exact step_tail x z (true, false) [(false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state9 x z) (state10 x z)
    (suffix9 x z) (checked10 x z)

theorem suffix11 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state11 x z := by
  exact step_tail x z (false, true) [(true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state10 x z) (state11 x z)
    (suffix10 x z) (checked11 x z)

theorem suffix12 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state12 x z := by
  exact step_tail x z (true, true) [(false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state11 x z) (state12 x z)
    (suffix11 x z) (checked12 x z)

theorem suffix13 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state13 x z := by
  exact step_tail x z (false, true) [(true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state12 x z) (state13 x z)
    (suffix12 x z) (checked13 x z)

theorem suffix14 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state14 x z := by
  exact step_tail x z (true, true) [(false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state13 x z) (state14 x z)
    (suffix13 x z) (checked14 x z)

theorem suffix15 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state15 x z := by
  exact step_tail x z (false, true) [(true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state14 x z) (state15 x z)
    (suffix14 x z) (checked15 x z)

theorem suffix16 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state16 x z := by
  exact step_tail x z (true, true) [(false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state15 x z) (state16 x z)
    (suffix15 x z) (checked16 x z)

theorem suffix17 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state17 x z := by
  exact step_tail x z (false, false) [(true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state16 x z) (state17 x z)
    (suffix16 x z) (checked17 x z)

theorem suffix18 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state18 x z := by
  exact step_tail x z (true, false) [(false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state17 x z) (state18 x z)
    (suffix17 x z) (checked18 x z)

theorem suffix19 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state19 x z := by
  exact step_tail x z (false, false) [(true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state18 x z) (state19 x z)
    (suffix18 x z) (checked19 x z)

theorem suffix20 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state20 x z := by
  exact step_tail x z (true, false) [(false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state19 x z) (state20 x z)
    (suffix19 x z) (checked20 x z)

theorem suffix21 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state21 x z := by
  exact step_tail x z (false, false) [(true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state20 x z) (state21 x z)
    (suffix20 x z) (checked21 x z)

theorem suffix22 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state22 x z := by
  exact step_tail x z (true, true) [(false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state21 x z) (state22 x z)
    (suffix21 x z) (checked22 x z)

theorem suffix23 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state23 x z := by
  exact step_tail x z (false, true) [(true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state22 x z) (state23 x z)
    (suffix22 x z) (checked23 x z)

theorem suffix24 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, true), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state24 x z := by
  exact step_tail x z (true, true) [(false, true), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state23 x z) (state24 x z)
    (suffix23 x z) (checked24 x z)

theorem suffix25 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(false, true), (true, true), (false, true), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state25 x z := by
  exact step_tail x z (false, true) [(true, true), (false, true), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state24 x z) (state25 x z)
    (suffix24 x z) (checked25 x z)

theorem suffix26 {R : Type*} [CommRing R] (x z : R) :
    coefficients x x z [(true, true), (false, true), (true, true), (false, true), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] = state26 x z := by
  exact step_tail x z (true, true) [(false, true), (true, true), (false, true), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] (state25 x z) (state26 x z)
    (suffix25 x z) (checked26 x z)

theorem normal_checked {R : Type*} [CommRing R] (x z : R) :
    normal 27 5 x z = state26 x z := by
  have hw : signedWord (schubertWord 27 5) = [(true, true), (false, true), (true, true), (false, true), (true, true), (false, false), (true, false), (false, false), (true, false), (false, false), (true, true), (false, true), (true, true), (false, true), (true, true), (false, true), (true, false), (false, false), (true, false), (false, false), (true, false), (false, true), (true, true), (false, true), (true, true), (false, true)] := by decide +kernel
  rw [normal, hw]
  exact suffix26 x z

theorem normal_symmetric {R : Type*} [CommRing R] (x z : R) :
    normal 27 5 x z 1 = normal 27 5 x z 2 := by rw [normal_checked]; rfl

def phi {R : Type*} [CommRing R] (x z : R) : R :=
  (((((((((((((1)*z+(-5))*z+(4))*z+(15))*z+(-21))*z+(-18))*z+(31))*z+(13))*z+(-20))*z+(-7))*z+(5))*z+(2))*x^2+(((((((((((((-2)*z+(6))*z+(12))*z+(-46))*z+(-18))*z+(123))*z+(-1))*z+(-147))*z+(12))*z+(81))*z+(-1))*z+(-17))*z+(-2)))*x^2+((((((((((((((1)*z+(-1))*z+(-12))*z+(11))*z+(55))*z+(-45))*z+(-120))*z+(84))*z+(126))*z+(-70))*z+(-56))*z+(21))*z+(7))*z+(-1))

theorem equation_eq {R : Type*} [CommRing R] (x z : R) :
    SchubertTrace.equation 27 5 x z = phi x z := by
  simp [SchubertTrace.equation, normal_checked, state26, phi]; ring

def factor0 {R : Type*} [CommRing R] (x z : R) : R :=
  (1)*z+(-1)

def factor1 {R : Type*} [CommRing R] (x z : R) : R :=
  ((((((((((1)*z+(-4))*z^2+(15))*z+(-6))*z+(-24))*z+(7))*z+(20))*z^2+(-7))*z+(-2))*x^2+((((((((((((-2)*z+(4))*z+(16))*z+(-30))*z+(-48))*z+(75))*z+(74))*z+(-73))*z+(-61))*z+(20))*z+(19))*z+(2)))*x^2+((((((((((((1)*z^2+(-12))*z+(-1))*z+(54))*z+(9))*z+(-111))*z+(-27))*z+(99))*z+(29))*z+(-27))*z+(-6))*z+(1))

theorem factorization {R : Type*} [CommRing R] (x z : R) :
    phi x z = (factor0 x z)^1 * (factor1 x z)^1 := by
  simp only [phi, factor0, factor1]; ring

theorem phi_at_two {R : Type*} [CommRing R] (x : R) : phi x 2=1 := by
  simp only [phi]; ring

theorem full_trace_set {K : Type*} [Field K] [IsAlgClosed K] (x z : K) :
    (∃ ρ : Presentations.SchubertGroup 27 5 →* SL2 K,
      Matrix.trace (ρ (PresentedGroup.of true) : Mat K)=x ∧
      Matrix.trace ((ρ (PresentedGroup.of true) : Mat K)*
        (ρ (PresentedGroup.of false) : Mat K))=z) ↔
      phi x z=0 ∨ z=x^2-2 := by
  simpa only [equation_eq] using SchubertTrace.character_trace_set 27 5 normal_symmetric x z

theorem trefoil_line {R : Type*} [CommRing R] (x : R) : phi x 1=0 := by
  simp only [phi]; ring

end JonesRec.Character.Curves.K96
#print axioms JonesRec.Character.Curves.K96.normal_symmetric
#print axioms JonesRec.Character.Curves.K96.equation_eq
#print axioms JonesRec.Character.Curves.K96.factorization

#print axioms JonesRec.Character.Curves.K96.full_trace_set