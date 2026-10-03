import JonesRec.Holonomic.BornDiagonalCompact811
import JonesRec.Holonomic.TerminalOriginalScalar811.Point

namespace JonesRec.Holonomic.BornDiagonalLiteral811
open TerminalFirstRecipes811 TerminalFirstGuards811 SecondSourceTerminalSource811 BornDiagonalCompact811
open Recon.PolynomialCircuit
open scoped Matrix BigOperators
noncomputable section
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

def rawnumerator0 (v N Y : K) : K := (1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (2 : K)*v^12*N^4 + (1 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (2 : K)*v^16*N^6 + (-2 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (-1 : K)*v^22*N^8 + (-2 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (-1 : K)*v^26*N^10 + (1 : K)*v^28*N^14 + (1 : K)*v^32*N^16

def numerator0 (v N : K) : K := rawnumerator0 v N (N^2)

def rawdenominator0 (v N Y : K) : K := (1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^26*N^14 + (1 : K)*v^28*N^14 + (1 : K)*v^28*N^16 + (1 : K)*v^30*N^16 + (-2 : K)*v^32*N^18 + (-1 : K)*v^34*N^18 + (1 : K)*v^36*N^20

def denominator0 (v N : K) : K := rawdenominator0 v N (N^2)

theorem denominator0_factor (v N : K) : denominator0 v N = N^10 * v^20 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) := by
  unfold denominator0 rawdenominator0
  ring

def value0 (v N : K) : K := numerator0 v N / denominator0 v N

def rawnumerator1 (v N Y : K) : K := (1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-2 : K)*v^10*N^6 + (2 : K)*v^12*N^4 + (1 : K)*v^12*N^6 + (1 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (-1 : K)*v^14*N^8 + (2 : K)*v^16*N^6 + (2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (-2 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (4 : K)*v^20*N^10 + (-1 : K)*v^22*N^8 + (-2 : K)*v^22*N^10 + (-2 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (2 : K)*v^24*N^12 + (-1 : K)*v^26*N^10 + (-1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (1 : K)*v^28*N^14 + (-2 : K)*v^30*N^14 + (1 : K)*v^32*N^14 + (1 : K)*v^32*N^16 + (-1 : K)*v^34*N^16

def numerator1 (v N : K) : K := rawnumerator1 v N (N^2)

def rawdenominator1 (v N Y : K) : K := (1 : K)*v^24*N^12 + (-1 : K)*v^26*N^14 + (-2 : K)*v^28*N^14 + (1 : K)*v^30*N^16 + (1 : K)*v^32*N^16 + (1 : K)*v^32*N^18 + (1 : K)*v^34*N^18 + (-2 : K)*v^36*N^20 + (-1 : K)*v^38*N^20 + (1 : K)*v^40*N^22

def denominator1 (v N : K) : K := rawdenominator1 v N (N^2)

theorem denominator1_factor (v N : K) : denominator1 v N = N^12 * v^24 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) := by
  unfold denominator1 rawdenominator1
  ring

def value1 (v N : K) : K := numerator1 v N / denominator1 v N

def rawnumerator2 (v N Y : K) : K := (-1 : K) + (1 : K)*v^2 + (-1 : K)*v^4*N^2 + (1 : K)*v^6*N^2 + (1 : K)*v^6*N^4 + (-1 : K)*v^8*N^4 + (-1 : K)*v^8*N^6 + (2 : K)*v^10*N^4 + (2 : K)*v^10*N^6 + (-2 : K)*v^12*N^4 + (-1 : K)*v^12*N^6 + (-1 : K)*v^12*N^8 + (2 : K)*v^14*N^6 + (1 : K)*v^14*N^8 + (-2 : K)*v^16*N^6 + (-2 : K)*v^16*N^8 + (2 : K)*v^18*N^8 + (2 : K)*v^18*N^10 + (-1 : K)*v^20*N^8 + (-4 : K)*v^20*N^10 + (1 : K)*v^22*N^8 + (2 : K)*v^22*N^10 + (2 : K)*v^22*N^12 + (-1 : K)*v^24*N^10 + (-2 : K)*v^24*N^12 + (1 : K)*v^26*N^10 + (1 : K)*v^26*N^12 + (-1 : K)*v^28*N^12 + (-1 : K)*v^28*N^14 + (2 : K)*v^30*N^14 + (-1 : K)*v^32*N^14 + (-1 : K)*v^32*N^16 + (1 : K)*v^34*N^16

def numerator2 (v N : K) : K := rawnumerator2 v N (N^2)

def rawdenominator2 (v N Y : K) : K := (-1 : K)*v^20*N^10 + (1 : K)*v^22*N^12 + (2 : K)*v^24*N^12 + (-1 : K)*v^28*N^14 + (-2 : K)*v^28*N^16 + (-3 : K)*v^30*N^16 + (3 : K)*v^32*N^18 + (2 : K)*v^34*N^18 + (1 : K)*v^34*N^20 + (-2 : K)*v^38*N^22 + (-1 : K)*v^40*N^22 + (1 : K)*v^42*N^24

def denominator2 (v N : K) : K := rawdenominator2 v N (N^2)

theorem denominator2_factor (v N : K) : denominator2 v N = N^10 * v^20 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^2 * (v^3*N^2 + 1)^2 := by
  unfold denominator2 rawdenominator2
  ring

def value2 (v N : K) : K := numerator2 v N / denominator2 v N

def rawnumerator3 (v N Y : K) : K := (-1 : K) + (1 : K)*v^2 + (-1 : K)*v^4*N^2 + (1 : K)*v^6*N^2 + (1 : K)*v^6*N^4 + (-1 : K)*v^8*N^4 + (-1 : K)*v^8*N^6 + (2 : K)*v^10*N^4 + (2 : K)*v^10*N^6 + (-2 : K)*v^12*N^4 + (-1 : K)*v^12*N^6 + (-1 : K)*v^12*N^8 + (2 : K)*v^14*N^6 + (1 : K)*v^14*N^8 + (-2 : K)*v^16*N^6 + (-2 : K)*v^16*N^8 + (2 : K)*v^18*N^8 + (2 : K)*v^18*N^10 + (-1 : K)*v^20*N^8 + (-4 : K)*v^20*N^10 + (1 : K)*v^22*N^8 + (2 : K)*v^22*N^10 + (2 : K)*v^22*N^12 + (-1 : K)*v^24*N^10 + (-2 : K)*v^24*N^12 + (1 : K)*v^26*N^10 + (1 : K)*v^26*N^12 + (-1 : K)*v^28*N^12 + (-1 : K)*v^28*N^14 + (2 : K)*v^30*N^14 + (-1 : K)*v^32*N^14 + (-1 : K)*v^32*N^16 + (1 : K)*v^34*N^16

def numerator3 (v N : K) : K := rawnumerator3 v N (N^2)

def rawdenominator3 (v N Y : K) : K := (-1 : K)*v^24*N^12 + (1 : K)*v^26*N^14 + (2 : K)*v^28*N^14 + (-1 : K)*v^30*N^16 + (-1 : K)*v^32*N^16 + (-1 : K)*v^32*N^18 + (-1 : K)*v^34*N^18 + (2 : K)*v^36*N^20 + (1 : K)*v^38*N^20 + (-1 : K)*v^40*N^22

def denominator3 (v N : K) : K := rawdenominator3 v N (N^2)

theorem denominator3_factor (v N : K) : denominator3 v N = (-1) * N^12 * v^24 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) := by
  unfold denominator3 rawdenominator3
  ring

def value3 (v N : K) : K := numerator3 v N / denominator3 v N

def rawnumerator4 (v N Y : K) : K := (1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-1 : K)*v^10*N^6 + (-1 : K)*v^10*N^8 + (2 : K)*v^12*N^4 + (1 : K)*v^12*N^6 + (1 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (-1 : K)*v^14*N^10 + (2 : K)*v^16*N^6 + (2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (-2 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (2 : K)*v^20*N^10 + (2 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-2 : K)*v^22*N^10 + (-2 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (2 : K)*v^24*N^14 + (-1 : K)*v^26*N^10 + (-1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (1 : K)*v^28*N^14 + (-1 : K)*v^30*N^14 + (-1 : K)*v^30*N^16 + (1 : K)*v^32*N^14 + (1 : K)*v^32*N^16 + (-1 : K)*v^34*N^18

def numerator4 (v N : K) : K := rawnumerator4 v N (N^2)

def rawdenominator4 (v N Y : K) : K := (1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^28*N^14 + (2 : K)*v^28*N^16 + (3 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^34*N^20 + (2 : K)*v^38*N^22 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^24

def denominator4 (v N : K) : K := rawdenominator4 v N (N^2)

theorem denominator4_factor (v N : K) : denominator4 v N = (-1) * N^10 * v^20 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^2 * (v^3*N^2 + 1)^2 := by
  unfold denominator4 rawdenominator4
  ring

def value4 (v N : K) : K := numerator4 v N / denominator4 v N

def rawnumerator5 (v N Y : K) : K := (1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-2 : K)*v^10*N^6 + (2 : K)*v^12*N^4 + (1 : K)*v^12*N^6 + (1 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (-1 : K)*v^14*N^8 + (2 : K)*v^16*N^6 + (2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (-2 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (4 : K)*v^20*N^10 + (-1 : K)*v^22*N^8 + (-2 : K)*v^22*N^10 + (-2 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (2 : K)*v^24*N^12 + (-1 : K)*v^26*N^10 + (-1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (1 : K)*v^28*N^14 + (-2 : K)*v^30*N^14 + (1 : K)*v^32*N^14 + (1 : K)*v^32*N^16 + (-1 : K)*v^34*N^16

def numerator5 (v N : K) : K := rawnumerator5 v N (N^2)

def rawdenominator5 (v N Y : K) : K := (1 : K)*v^24*N^12 + (-1 : K)*v^26*N^14 + (-2 : K)*v^28*N^14 + (1 : K)*v^30*N^16 + (1 : K)*v^32*N^16 + (1 : K)*v^32*N^18 + (1 : K)*v^34*N^18 + (-2 : K)*v^36*N^20 + (-1 : K)*v^38*N^20 + (1 : K)*v^40*N^22

def denominator5 (v N : K) : K := rawdenominator5 v N (N^2)

theorem denominator5_factor (v N : K) : denominator5 v N = N^12 * v^24 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) := by
  unfold denominator5 rawdenominator5
  ring

def value5 (v N : K) : K := numerator5 v N / denominator5 v N

def rawnumerator6 (v N Y : K) : K := (1 : K) + (-1 : K)*N^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^4*N^4 + (-2 : K)*v^10*N^4 + (2 : K)*v^10*N^6 + (-2 : K)*v^14*N^6 + (2 : K)*v^14*N^8 + (1 : K)*v^20*N^8 + (-1 : K)*v^20*N^10 + (1 : K)*v^24*N^10 + (-1 : K)*v^24*N^12

def numerator6 (v N : K) : K := rawnumerator6 v N (N^2)

def rawdenominator6 (v N Y : K) : K := (1 : K)*v^12*N^4 + (-1 : K)*v^14*N^6 + (-1 : K)*v^16*N^6 + (-1 : K)*v^18*N^8 + (2 : K)*v^20*N^10 + (2 : K)*v^22*N^10 + (-1 : K)*v^24*N^12 + (-1 : K)*v^26*N^14 + (-1 : K)*v^28*N^14 + (1 : K)*v^30*N^16

def denominator6 (v N : K) : K := rawdenominator6 v N (N^2)

theorem denominator6_factor (v N : K) : denominator6 v N = N^4 * v^12 * (v*N - 1) * (v*N + 1) * (v^2*N - 1) * (v^2*N + 1) * (v^3*N^2 - 1)^2 * (v^3*N^2 + 1)^2 := by
  unfold denominator6 rawdenominator6
  ring

def value6 (v N : K) : K := numerator6 v N / denominator6 v N

def rawnumerator7 (v N Y : K) : K := (1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-2 : K)*v^6*N^4 + (2 : K)*v^8*N^4 + (1 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-3 : K)*v^10*N^6 + (-1 : K)*v^10*N^8 + (2 : K)*v^12*N^4 + (2 : K)*v^12*N^6 + (3 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (-2 : K)*v^14*N^8 + (-1 : K)*v^14*N^10 + (2 : K)*v^16*N^6 + (4 : K)*v^16*N^8 + (2 : K)*v^16*N^10 + (-4 : K)*v^18*N^8 + (-3 : K)*v^18*N^10 + (1 : K)*v^20*N^8 + (6 : K)*v^20*N^10 + (2 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-4 : K)*v^22*N^10 + (-6 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (4 : K)*v^24*N^12 + (2 : K)*v^24*N^14 + (-1 : K)*v^26*N^10 + (-2 : K)*v^26*N^12 + (-4 : K)*v^26*N^14 + (2 : K)*v^28*N^12 + (3 : K)*v^28*N^14 + (-3 : K)*v^30*N^14 + (-1 : K)*v^30*N^16 + (2 : K)*v^32*N^14 + (3 : K)*v^32*N^16 + (-2 : K)*v^34*N^16 + (-1 : K)*v^34*N^18 + (2 : K)*v^36*N^18 + (-1 : K)*v^38*N^18

def numerator7 (v N : K) : K := rawnumerator7 v N (N^2)

def rawdenominator7 (v N Y : K) : K := (1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (-1 : K)*v^26*N^14 + (1 : K)*v^28*N^14 + (3 : K)*v^28*N^16 + (5 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-3 : K)*v^34*N^18 + (-3 : K)*v^34*N^20 + (-3 : K)*v^36*N^20 + (5 : K)*v^38*N^22 + (3 : K)*v^40*N^22 + (1 : K)*v^40*N^24 + (-1 : K)*v^42*N^24 + (-2 : K)*v^44*N^26 + (-1 : K)*v^46*N^26 + (1 : K)*v^48*N^28

def denominator7 (v N : K) : K := rawdenominator7 v N (N^2)

theorem denominator7_factor (v N : K) : denominator7 v N = N^10 * v^20 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^3 * (v^3*N^2 + 1)^3 := by
  unfold denominator7 rawdenominator7
  ring

def value7 (v N : K) : K := numerator7 v N / denominator7 v N

def rawnumerator8 (v N Y : K) : K := (-1 : K) + (1 : K)*v^2 + (-1 : K)*v^4*N^2 + (1 : K)*v^6*N^2 + (1 : K)*v^6*N^4 + (-1 : K)*v^8*N^4 + (-1 : K)*v^8*N^6 + (2 : K)*v^10*N^4 + (2 : K)*v^10*N^6 + (-2 : K)*v^12*N^4 + (-1 : K)*v^12*N^6 + (-1 : K)*v^12*N^8 + (2 : K)*v^14*N^6 + (1 : K)*v^14*N^8 + (-2 : K)*v^16*N^6 + (-2 : K)*v^16*N^8 + (2 : K)*v^18*N^8 + (2 : K)*v^18*N^10 + (-1 : K)*v^20*N^8 + (-4 : K)*v^20*N^10 + (1 : K)*v^22*N^8 + (2 : K)*v^22*N^10 + (2 : K)*v^22*N^12 + (-1 : K)*v^24*N^10 + (-2 : K)*v^24*N^12 + (1 : K)*v^26*N^10 + (1 : K)*v^26*N^12 + (-1 : K)*v^28*N^12 + (-1 : K)*v^28*N^14 + (2 : K)*v^30*N^14 + (-1 : K)*v^32*N^14 + (-1 : K)*v^32*N^16 + (1 : K)*v^34*N^16

def numerator8 (v N : K) : K := rawnumerator8 v N (N^2)

def rawdenominator8 (v N Y : K) : K := (-1 : K)*v^24*N^12 + (1 : K)*v^26*N^14 + (2 : K)*v^28*N^14 + (-1 : K)*v^30*N^16 + (-1 : K)*v^32*N^16 + (-1 : K)*v^32*N^18 + (-1 : K)*v^34*N^18 + (2 : K)*v^36*N^20 + (1 : K)*v^38*N^20 + (-1 : K)*v^40*N^22

def denominator8 (v N : K) : K := rawdenominator8 v N (N^2)

theorem denominator8_factor (v N : K) : denominator8 v N = (-1) * N^12 * v^24 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) := by
  unfold denominator8 rawdenominator8
  ring

def value8 (v N : K) : K := numerator8 v N / denominator8 v N

def rawnumerator9 (v N Y : K) : K := (1 : K) + (-1 : K)*v^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (-2 : K)*v^10*N^4 + (2 : K)*v^12*N^4 + (-2 : K)*v^14*N^6 + (2 : K)*v^16*N^6 + (1 : K)*v^20*N^8 + (-1 : K)*v^22*N^8 + (1 : K)*v^24*N^10 + (-1 : K)*v^26*N^10

def numerator9 (v N : K) : K := rawnumerator9 v N (N^2)

def rawdenominator9 (v N Y : K) : K := (-1 : K)*v^12*N^2 + (1 : K)*v^14*N^4 + (3 : K)*v^18*N^6 + (-3 : K)*v^20*N^8 + (-3 : K)*v^24*N^10 + (3 : K)*v^26*N^12 + (1 : K)*v^30*N^14 + (-1 : K)*v^32*N^16

def denominator9 (v N : K) : K := rawdenominator9 v N (N^2)

theorem denominator9_factor (v N : K) : denominator9 v N = (-1) * N^2 * v^12 * (v*N - 1) * (v*N + 1) * (v^3*N^2 - 1)^3 * (v^3*N^2 + 1)^3 := by
  unfold denominator9 rawdenominator9
  ring

def value9 (v N : K) : K := numerator9 v N / denominator9 v N

def rawnumerator10 (v N Y : K) : K := (-1 : K) + (2 : K)*v^2 + (-1 : K)*v^4 + (-1 : K)*v^4*N^2 + (2 : K)*v^6*N^2 + (-1 : K)*v^8*N^2 + (2 : K)*v^10*N^4 + (-4 : K)*v^12*N^4 + (2 : K)*v^14*N^4 + (2 : K)*v^14*N^6 + (-4 : K)*v^16*N^6 + (2 : K)*v^18*N^6 + (-1 : K)*v^20*N^8 + (2 : K)*v^22*N^8 + (-1 : K)*v^24*N^8 + (-1 : K)*v^24*N^10 + (2 : K)*v^26*N^10 + (-1 : K)*v^28*N^10

def numerator10 (v N : K) : K := rawnumerator10 v N (N^2)

def rawdenominator10 (v N Y : K) : K := (1 : K)*v^15*N^6 + (-1 : K)*v^17*N^8 + (-2 : K)*v^19*N^8 + (1 : K)*v^23*N^10 + (2 : K)*v^23*N^12 + (3 : K)*v^25*N^12 + (-3 : K)*v^27*N^14 + (-2 : K)*v^29*N^14 + (-1 : K)*v^29*N^16 + (2 : K)*v^33*N^18 + (1 : K)*v^35*N^18 + (-1 : K)*v^37*N^20

def denominator10 (v N : K) : K := rawdenominator10 v N (N^2)

theorem denominator10_factor (v N : K) : denominator10 v N = (-1) * N^6 * v^15 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^2 * (v^3*N^2 + 1)^2 := by
  unfold denominator10 rawdenominator10
  ring

def value10 (v N : K) : K := numerator10 v N / denominator10 v N

def originalRow (v N : K) : Fin 11 → K := ![value0 v N,value1 v N,value2 v N,value3 v N,value4 v N,value5 v N,value6 v N,value7 v N,value8 v N,value9 v N,value10 v N]

def gnumerator66 (v N : K) : K := (1 : K) + (-1 : K)*v^2

def gdenominator66 (v N : K) : K := (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (1 : K)*v^8*N^4

theorem gdenominator66_factor (v N : K) : gdenominator66 v N = N^2 * v^4 * (v^4*N^2 - v^2 + 1) := by
  unfold gdenominator66
  ring

def gvalue66 (v N : K) : K := gnumerator66 v N / gdenominator66 v N

theorem gvalue66_binding (v N : K) : gvalue66 v N = originalValue v N 1 66 := by
  change gnumerator66 v N / gdenominator66 v N =
    eval ![v,N,1] originalNumerator66 / eval ![v,N,1] originalDenominator66
  congr 1 <;>
    norm_num [gnumerator66,gdenominator66,
      originalNumerator66,originalDenominator66,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,eval] <;> ring

def gnumerator67 (v N : K) : K := (-1 : K) + (1 : K)*N^2 + (1 : K)*v^2 + (-1 : K)*v^2*N^2 + (-1 : K)*v^6*N^2 + (2 : K)*v^6*N^4 + (-1 : K)*v^6*N^6 + (1 : K)*v^8*N^4 + (-1 : K)*v^8*N^6 + (-1 : K)*v^10*N^6 + (1 : K)*v^10*N^8

def gdenominator67 (v N : K) : K := (1 : K)*v^2 + (-1 : K)*v^2*N^2 + (-1 : K)*v^4 + (2 : K)*v^6*N^2 + (-3 : K)*v^8*N^4 + (1 : K)*v^8*N^6 + (1 : K)*v^10*N^4 + (1 : K)*v^10*N^6 + (-2 : K)*v^12*N^6 + (2 : K)*v^14*N^8 + (-1 : K)*v^16*N^10

theorem gdenominator67_factor (v N : K) : gdenominator67 v N = (-1) * v^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) * (v^4*N^2 - v^2 + 1) * (v^4*N^4 - v^2*N^2 - N^2 + 1) := by
  unfold gdenominator67
  ring

def gvalue67 (v N : K) : K := gnumerator67 v N / gdenominator67 v N

theorem gvalue67_binding (v N : K) : gvalue67 v N = originalValue v N 1 67 := by
  change gnumerator67 v N / gdenominator67 v N =
    eval ![v,N,1] originalNumerator67 / eval ![v,N,1] originalDenominator67
  congr 1 <;>
    norm_num [gnumerator67,gdenominator67,
      originalNumerator67,originalDenominator67,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,eval] <;> ring

def gnumerator68 (v N : K) : K := (-1 : K)*v^7*N^8 + (2 : K)*v^9*N^8 + (1 : K)*v^9*N^10 + (-1 : K)*v^11*N^8 + (-2 : K)*v^11*N^10 + (1 : K)*v^13*N^10

def gdenominator68 (v N : K) : K := (1 : K) + (-1 : K)*N^2 + (-1 : K)*v^2 + (1 : K)*v^2*N^2 + (-1 : K)*v^2*N^4 + (1 : K)*v^4*N^2 + (-2 : K)*v^6*N^4 + (2 : K)*v^6*N^6 + (2 : K)*v^8*N^4 + (-3 : K)*v^8*N^6 + (2 : K)*v^8*N^8 + (-2 : K)*v^10*N^6 + (1 : K)*v^10*N^8 + (1 : K)*v^12*N^8 + (-1 : K)*v^12*N^10 + (-1 : K)*v^14*N^8 + (3 : K)*v^14*N^10 + (-1 : K)*v^14*N^12 + (1 : K)*v^16*N^10 + (-2 : K)*v^16*N^12 + (-1 : K)*v^20*N^14 + (1 : K)*v^22*N^16

theorem gdenominator68_factor (v N : K) : gdenominator68 v N = (v^2*N^2 + 1) * (v^3*N^2 - 1)^2 * (v^3*N^2 + 1)^2 * (v^4*N^2 - v^2 + 1) * (v^4*N^4 - v^2*N^2 - N^2 + 1) := by
  unfold gdenominator68
  ring

def gvalue68 (v N : K) : K := gnumerator68 v N / gdenominator68 v N

theorem gvalue68_binding (v N : K) : gvalue68 v N = originalValue v N 1 68 := by
  change gnumerator68 v N / gdenominator68 v N =
    eval ![v,N,1] originalNumerator68 / eval ![v,N,1] originalDenominator68
  congr 1 <;>
    norm_num [gnumerator68,gdenominator68,
      originalNumerator68,originalDenominator68,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,eval] <;> ring

def gnumerator69 (v N : K) : K := (-1 : K) + (1 : K)*N^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^4*N^4

def gdenominator69 (v N : K) : K := (-1 : K)*v^2 + (1 : K)*v^2*N^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^4

theorem gdenominator69_factor (v N : K) : gdenominator69 v N = (-1) * v^2 * (v^4*N^4 - v^2*N^2 - N^2 + 1) := by
  unfold gdenominator69
  ring

def gvalue69 (v N : K) : K := gnumerator69 v N / gdenominator69 v N

theorem gvalue69_binding (v N : K) : gvalue69 v N = originalValue v N 1 69 := by
  change gnumerator69 v N / gdenominator69 v N =
    eval ![v,N,1] originalNumerator69 / eval ![v,N,1] originalDenominator69
  congr 1 <;>
    norm_num [gnumerator69,gdenominator69,
      originalNumerator69,originalDenominator69,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,eval] <;> ring

def gnumerator70 (v N : K) : K := (-1 : K)*v^7*N^8 + (2 : K)*v^9*N^8 + (-1 : K)*v^11*N^8

def gdenominator70 (v N : K) : K := (-1 : K) + (1 : K)*N^2 + (1 : K)*v^2*N^4 + (1 : K)*v^6*N^4 + (-2 : K)*v^6*N^6 + (-1 : K)*v^8*N^8 + (1 : K)*v^12*N^10

theorem gdenominator70_factor (v N : K) : gdenominator70 v N = (v^2*N^2 + 1) * (v^3*N^2 - 1) * (v^3*N^2 + 1) * (v^4*N^4 - v^2*N^2 - N^2 + 1) := by
  unfold gdenominator70
  ring

def gvalue70 (v N : K) : K := gnumerator70 v N / gdenominator70 v N

theorem gvalue70_binding (v N : K) : gvalue70 v N = originalValue v N 1 70 := by
  change gnumerator70 v N / gdenominator70 v N =
    eval ![v,N,1] originalNumerator70 / eval ![v,N,1] originalDenominator70
  congr 1 <;>
    norm_num [gnumerator70,gdenominator70,
      originalNumerator70,originalDenominator70,Matrix.cons_val,Matrix.cons_val_zero,Matrix.cons_val_succ,Matrix.head_cons,Matrix.tail_cons,eval] <;> ring

def mnumerator0 (v N : K) : K := (-1 : K) + (1 : K)*v^2 + (-1 : K)*v^2*N^2 + (-1 : K)*v^4*N^2 + (1 : K)*v^6*N^2 + (-2 : K)*v^6*N^4 + (2 : K)*v^10*N^4 + (-1 : K)*v^10*N^6 + (-2 : K)*v^12*N^4 + (2 : K)*v^12*N^6 + (2 : K)*v^14*N^6 + (-2 : K)*v^16*N^6 + (4 : K)*v^16*N^8 + (-1 : K)*v^20*N^8 + (2 : K)*v^20*N^10 + (1 : K)*v^22*N^8 + (-1 : K)*v^22*N^10 + (-1 : K)*v^24*N^10 + (1 : K)*v^26*N^10 + (-2 : K)*v^26*N^12 + (-1 : K)*v^30*N^14

def mdenominator0 (v N : K) : K := (-1 : K)*v^20*N^10 + (1 : K)*v^22*N^12 + (2 : K)*v^24*N^12 + (-1 : K)*v^26*N^14 + (-1 : K)*v^28*N^14 + (-1 : K)*v^28*N^16 + (-1 : K)*v^30*N^16 + (2 : K)*v^32*N^18 + (1 : K)*v^34*N^18 + (-1 : K)*v^36*N^20

theorem mdenominator0_factor (v N : K) : mdenominator0 v N = (-1) * N^10 * v^20 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1) * (v^3*N^2 + 1) := by
  unfold mdenominator0
  ring

def multiplier0 (v N : K) : K := mnumerator0 v N / mdenominator0 v N

def mnumerator1 (v N : K) : K := (1 : K) + (-1 : K)*v^2 + (1 : K)*v^2*N^2 + (1 : K)*v^4*N^2 + (-1 : K)*v^6*N^2 + (1 : K)*v^6*N^4 + (1 : K)*v^8*N^4 + (-2 : K)*v^8*N^6 + (-2 : K)*v^10*N^4 + (-1 : K)*v^10*N^8 + (2 : K)*v^12*N^4 + (-1 : K)*v^12*N^6 + (-2 : K)*v^12*N^8 + (-2 : K)*v^14*N^6 + (2 : K)*v^16*N^6 + (-2 : K)*v^16*N^8 + (-2 : K)*v^18*N^8 + (4 : K)*v^18*N^10 + (1 : K)*v^18*N^12 + (1 : K)*v^20*N^8 + (2 : K)*v^20*N^12 + (-1 : K)*v^22*N^8 + (-1 : K)*v^22*N^10 + (4 : K)*v^22*N^12 + (1 : K)*v^24*N^10 + (-1 : K)*v^26*N^10 + (1 : K)*v^26*N^12 + (1 : K)*v^28*N^12 + (-2 : K)*v^28*N^14 + (-2 : K)*v^28*N^16 + (-1 : K)*v^30*N^16 + (1 : K)*v^32*N^14 + (-2 : K)*v^32*N^16 + (1 : K)*v^38*N^20

def mdenominator1 (v N : K) : K := (1 : K)*v^20*N^10 + (-1 : K)*v^22*N^12 + (-2 : K)*v^24*N^12 + (1 : K)*v^28*N^14 + (2 : K)*v^28*N^16 + (3 : K)*v^30*N^16 + (-3 : K)*v^32*N^18 + (-2 : K)*v^34*N^18 + (-1 : K)*v^34*N^20 + (2 : K)*v^38*N^22 + (1 : K)*v^40*N^22 + (-1 : K)*v^42*N^24

theorem mdenominator1_factor (v N : K) : mdenominator1 v N = (-1) * N^10 * v^20 * (v*N - 1) * (v*N + 1) * (v^2*N - 1)^2 * (v^2*N + 1)^2 * (v^3*N^2 - 1)^2 * (v^3*N^2 + 1)^2 := by
  unfold mdenominator1
  ring

def multiplier1 (v N : K) : K := mnumerator1 v N / mdenominator1 v N

def multipliers (v N : K) : Fin 2 → K := ![multiplier0 v N,multiplier1 v N]
def prefixRational (v N : K) : Fin 8 → K := ![
 -(v^6*N^4-1)/(v^5*N^4*(v^2-1)),(v^6*N^4-1)/(v^9*N^6),0,
 -(v^6*N^4-1)/(v^5*N^4*(v^2-1)),(v^6*N^4-1)/(v^9*N^6),0,0,
 v^2*N^2*(v^2-1)/(v^6*N^4-1)]
def compactG (v N : K) : Matrix (Fin 2) (Fin 8) K := ![
 ![1,gvalue66 v N,0,0,gvalue66 v N,gvalue67 v N,0,gvalue68 v N],
 ![0,0,0,1,0,gvalue69 v N,0,gvalue70 v N]]

end
end JonesRec.Holonomic.BornDiagonalLiteral811
