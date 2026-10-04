import JonesRec.Skein.K811Color2MovingPoleSecondProjectionGuards811
import JonesRec.Recon.PolynomialCircuit
namespace JonesRec.Skein.K811Color2MovingPoleSecondProjectionData811
open Recon.PolynomialCircuit K811Color2MovingPoleSecondProjectionGuards811
open scoped BigOperators
noncomputable section
variable {K : Type*} [Field K] [Algebra ℚ K]
set_option autoImplicit false
set_option maxRecDepth 20000
def powers0 : Fin 11 → ℕ := ![3,4,1,1,1,1,0,0,0,0,0]
def denominator0 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers0 a)
theorem denominator0_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator0 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers0 (1 : K) (by norm_num)
def powers1 : Fin 11 → ℕ := ![7,6,1,1,1,1,0,0,0,0,0]
def denominator1 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers1 a)
theorem denominator1_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator1 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers1 (1 : K) (by norm_num)
def powers2 : Fin 11 → ℕ := ![3,4,1,1,2,2,1,0,0,0,0]
def denominator2 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers2 a)
theorem denominator2_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator2 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers2 (1 : K) (by norm_num)
def powers3 : Fin 11 → ℕ := ![7,6,1,1,1,1,1,0,0,0,0]
def denominator3 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers3 a)
theorem denominator3_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator3 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers3 (1 : K) (by norm_num)
def powers4 : Fin 11 → ℕ := ![0,0,0,0,2,2,1,0,0,0,0]
def denominator4 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers4 a)
theorem denominator4_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator4 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers4 (1 : K) (by norm_num)
def powers5 : Fin 11 → ℕ := ![7,6,1,1,1,1,0,1,1,1,0]
def denominator5 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers5 a)
theorem denominator5_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator5 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers5 (1 : K) (by norm_num)
def powers6 : Fin 11 → ℕ := ![11,8,1,1,0,0,0,1,1,1,0]
def denominator6 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers6 a)
theorem denominator6_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator6 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers6 (1 : K) (by norm_num)
def powers7 : Fin 11 → ℕ := ![7,6,1,1,2,2,1,1,1,1,0]
def denominator7 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers7 a)
theorem denominator7_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator7 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers7 (1 : K) (by norm_num)
def powers8 : Fin 11 → ℕ := ![11,8,1,1,1,1,1,1,1,1,0]
def denominator8 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers8 a)
theorem denominator8_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator8 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers8 (1 : K) (by norm_num)
def powers9 : Fin 11 → ℕ := ![1,0,0,0,2,2,1,1,1,1,0]
def denominator9 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers9 a)
theorem denominator9_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator9 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers9 (1 : K) (by norm_num)
def powers10 : Fin 11 → ℕ := ![8,4,1,1,3,3,1,1,1,1,0]
def denominator10 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers10 a)
theorem denominator10_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator10 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers10 (1 : K) (by norm_num)
def powers11 : Fin 11 → ℕ := ![3,2,1,1,1,1,0,1,1,1,0]
def denominator11 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers11 a)
theorem denominator11_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator11 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers11 (1 : K) (by norm_num)
def powers12 : Fin 11 → ℕ := ![9,6,1,1,2,2,0,1,1,1,0]
def denominator12 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers12 a)
theorem denominator12_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator12 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers12 (1 : K) (by norm_num)
def powers13 : Fin 11 → ℕ := ![7,4,1,1,1,1,0,1,1,1,0]
def denominator13 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers13 a)
theorem denominator13_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator13 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers13 (1 : K) (by norm_num)
def powers14 : Fin 11 → ℕ := ![13,8,0,0,2,2,0,1,1,1,0]
def denominator14 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers14 a)
theorem denominator14_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator14 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers14 (1 : K) (by norm_num)
def powers15 : Fin 11 → ℕ := ![5,4,1,1,2,2,0,1,1,1,1]
def denominator15 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers15 a)
theorem denominator15_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator15 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers15 (1 : K) (by norm_num)
def powers16 : Fin 11 → ℕ := ![9,6,1,1,1,1,0,1,1,1,1]
def denominator16 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers16 a)
theorem denominator16_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator16 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers16 (1 : K) (by norm_num)
def powers17 : Fin 11 → ℕ := ![3,2,1,1,2,2,1,1,1,1,0]
def denominator17 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers17 a)
theorem denominator17_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator17 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers17 (1 : K) (by norm_num)
def powers18 : Fin 11 → ℕ := ![9,6,1,1,3,3,1,1,1,1,0]
def denominator18 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers18 a)
theorem denominator18_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator18 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers18 (1 : K) (by norm_num)
def powers19 : Fin 11 → ℕ := ![7,4,1,1,1,1,1,1,1,1,0]
def denominator19 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers19 a)
theorem denominator19_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator19 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers19 (1 : K) (by norm_num)
def powers20 : Fin 11 → ℕ := ![13,8,0,0,2,2,1,1,1,1,0]
def denominator20 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers20 a)
theorem denominator20_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator20 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers20 (1 : K) (by norm_num)
def powers21 : Fin 11 → ℕ := ![0,0,0,0,2,2,1,1,1,1,0]
def denominator21 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers21 a)
theorem denominator21_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator21 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers21 (1 : K) (by norm_num)
def powers22 : Fin 11 → ℕ := ![5,0,0,0,3,3,1,1,1,1,0]
def denominator22 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers22 a)
theorem denominator22_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator22 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers22 (1 : K) (by norm_num)
def powers23 : Fin 11 → ℕ := ![5,4,1,1,3,3,1,1,1,1,1]
def denominator23 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers23 a)
theorem denominator23_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator23 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers23 (1 : K) (by norm_num)
def powers24 : Fin 11 → ℕ := ![9,6,1,1,2,2,1,1,1,1,1]
def denominator24 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers24 a)
theorem denominator24_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator24 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers24 (1 : K) (by norm_num)
def powers25 : Fin 11 → ℕ := ![0,0,0,0,3,3,1,1,1,1,1]
def denominator25 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers25 a)
theorem denominator25_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator25 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers25 (1 : K) (by norm_num)
def powers26 : Fin 11 → ℕ := ![6,2,1,1,4,4,1,1,1,1,1]
def denominator26 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers26 a)
theorem denominator26_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator26 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers26 (1 : K) (by norm_num)
def powers27 : Fin 11 → ℕ := ![5,2,1,1,1,1,0,1,0,0,0]
def denominator27 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers27 a)
theorem denominator27_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator27 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers27 (1 : K) (by norm_num)
def powers28 : Fin 11 → ℕ := ![11,6,0,0,2,2,0,1,0,0,0]
def denominator28 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers28 a)
theorem denominator28_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator28 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers28 (1 : K) (by norm_num)
def powers29 : Fin 11 → ℕ := ![9,4,0,0,1,1,0,1,0,0,0]
def denominator29 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers29 a)
theorem denominator29_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator29 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers29 (1 : K) (by norm_num)
def powers30 : Fin 11 → ℕ := ![15,8,0,0,2,2,0,1,0,0,0]
def denominator30 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers30 a)
theorem denominator30_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator30 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers30 (1 : K) (by norm_num)
def powers31 : Fin 11 → ℕ := ![7,4,0,0,2,2,0,1,0,0,1]
def denominator31 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers31 a)
theorem denominator31_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator31 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers31 (1 : K) (by norm_num)
def powers32 : Fin 11 → ℕ := ![7,4,0,0,2,2,0,1,1,1,0]
def denominator32 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers32 a)
theorem denominator32_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator32 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers32 (1 : K) (by norm_num)
def powers33 : Fin 11 → ℕ := ![11,6,0,0,1,1,0,1,0,0,1]
def denominator33 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers33 a)
theorem denominator33_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator33 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers33 (1 : K) (by norm_num)
def powers34 : Fin 11 → ℕ := ![11,6,0,0,1,1,0,1,1,1,0]
def denominator34 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers34 a)
theorem denominator34_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator34 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers34 (1 : K) (by norm_num)
def powers35 : Fin 11 → ℕ := ![5,2,1,1,2,2,1,1,0,0,0]
def denominator35 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers35 a)
theorem denominator35_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator35 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers35 (1 : K) (by norm_num)
def powers36 : Fin 11 → ℕ := ![11,6,0,0,3,3,1,1,0,0,0]
def denominator36 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers36 a)
theorem denominator36_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator36 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers36 (1 : K) (by norm_num)
def powers37 : Fin 11 → ℕ := ![0,0,0,0,2,2,1,1,0,0,0]
def denominator37 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers37 a)
theorem denominator37_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator37 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers37 (1 : K) (by norm_num)
def powers38 : Fin 11 → ℕ := ![7,0,0,0,3,3,1,1,0,0,0]
def denominator38 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers38 a)
theorem denominator38_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator38 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers38 (1 : K) (by norm_num)
def powers39 : Fin 11 → ℕ := ![7,4,0,0,3,3,1,1,0,0,1]
def denominator39 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers39 a)
theorem denominator39_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator39 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers39 (1 : K) (by norm_num)
def powers40 : Fin 11 → ℕ := ![7,4,0,0,3,3,1,1,1,1,0]
def denominator40 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers40 a)
theorem denominator40_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator40 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers40 (1 : K) (by norm_num)
def powers41 : Fin 11 → ℕ := ![11,6,0,0,2,2,1,1,0,0,1]
def denominator41 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers41 a)
theorem denominator41_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator41 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers41 (1 : K) (by norm_num)
def powers42 : Fin 11 → ℕ := ![11,6,0,0,2,2,1,1,1,1,0]
def denominator42 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers42 a)
theorem denominator42_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator42 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers42 (1 : K) (by norm_num)
def powers43 : Fin 11 → ℕ := ![1,0,0,0,3,3,1,1,0,0,1]
def denominator43 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers43 a)
theorem denominator43_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator43 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers43 (1 : K) (by norm_num)
def powers44 : Fin 11 → ℕ := ![1,0,0,0,3,3,1,1,1,1,0]
def denominator44 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers44 a)
theorem denominator44_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator44 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers44 (1 : K) (by norm_num)
def powers45 : Fin 11 → ℕ := ![8,2,0,0,4,4,1,1,0,0,1]
def denominator45 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers45 a)
theorem denominator45_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator45 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers45 (1 : K) (by norm_num)
def powers46 : Fin 11 → ℕ := ![8,2,0,0,4,4,1,1,1,1,0]
def denominator46 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers46 a)
theorem denominator46_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator46 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers46 (1 : K) (by norm_num)
def powers47 : Fin 11 → ℕ := ![0,0,0,0,0,0,0,0,0,0,0]
def denominator47 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers47 a)
theorem denominator47_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator47 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers47 (1 : K) (by norm_num)
def powers48 : Fin 11 → ℕ := ![1,4,1,1,2,2,0,0,0,0,1]
def denominator48 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers48 a)
theorem denominator48_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator48 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers48 (1 : K) (by norm_num)
def powers49 : Fin 11 → ℕ := ![1,4,2,2,3,3,0,1,3,3,1]
def denominator49 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers49 a)
theorem denominator49_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator49 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers49 (1 : K) (by norm_num)
def powers50 : Fin 11 → ℕ := ![5,6,1,1,1,1,0,0,0,0,1]
def denominator50 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers50 a)
theorem denominator50_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator50 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers50 (1 : K) (by norm_num)
def powers51 : Fin 11 → ℕ := ![5,6,2,2,2,2,0,1,3,3,1]
def denominator51 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers51 a)
theorem denominator51_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator51 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers51 (1 : K) (by norm_num)
def powers52 : Fin 11 → ℕ := ![1,4,1,1,3,3,1,0,0,0,1]
def denominator52 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers52 a)
theorem denominator52_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator52 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers52 (1 : K) (by norm_num)
def powers53 : Fin 11 → ℕ := ![1,4,2,2,4,4,1,1,3,3,1]
def denominator53 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers53 a)
theorem denominator53_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator53 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers53 (1 : K) (by norm_num)
def powers54 : Fin 11 → ℕ := ![5,6,1,1,2,2,1,0,0,0,1]
def denominator54 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers54 a)
theorem denominator54_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator54 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers54 (1 : K) (by norm_num)
def powers55 : Fin 11 → ℕ := ![5,6,2,2,3,3,1,1,3,3,1]
def denominator55 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers55 a)
theorem denominator55_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator55 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers55 (1 : K) (by norm_num)
def powers56 : Fin 11 → ℕ := ![0,0,0,0,3,3,1,0,0,0,1]
def denominator56 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers56 a)
theorem denominator56_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator56 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers56 (1 : K) (by norm_num)
def powers57 : Fin 11 → ℕ := ![0,0,1,1,4,4,1,1,3,3,1]
def denominator57 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers57 a)
theorem denominator57_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator57 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers57 (1 : K) (by norm_num)
def powers58 : Fin 11 → ℕ := ![2,2,1,1,4,4,1,0,0,0,1]
def denominator58 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers58 a)
theorem denominator58_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator58 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers58 (1 : K) (by norm_num)
def powers59 : Fin 11 → ℕ := ![2,2,2,2,5,5,1,1,3,3,1]
def denominator59 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers59 a)
theorem denominator59_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator59 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers59 (1 : K) (by norm_num)
def powers60 : Fin 11 → ℕ := ![1,2,1,1,1,1,0,0,0,0,0]
def denominator60 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers60 a)
theorem denominator60_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator60 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers60 (1 : K) (by norm_num)
def powers61 : Fin 11 → ℕ := ![5,4,1,1,1,1,0,0,0,0,0]
def denominator61 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers61 a)
theorem denominator61_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator61 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers61 (1 : K) (by norm_num)
def powers62 : Fin 11 → ℕ := ![0,0,2,2,3,3,0,1,3,3,1]
def denominator62 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers62 a)
theorem denominator62_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator62 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers62 (1 : K) (by norm_num)
def powers63 : Fin 11 → ℕ := ![1,2,2,2,2,2,0,1,3,3,1]
def denominator63 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers63 a)
theorem denominator63_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator63 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers63 (1 : K) (by norm_num)
def powers64 : Fin 11 → ℕ := ![1,2,1,1,2,2,1,0,0,0,0]
def denominator64 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers64 a)
theorem denominator64_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator64 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers64 (1 : K) (by norm_num)
def powers65 : Fin 11 → ℕ := ![5,4,1,1,1,1,1,0,0,0,0]
def denominator65 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers65 a)
theorem denominator65_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator65 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers65 (1 : K) (by norm_num)
def powers66 : Fin 11 → ℕ := ![0,0,2,2,4,4,1,1,3,3,1]
def denominator66 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers66 a)
theorem denominator66_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator66 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers66 (1 : K) (by norm_num)
def powers67 : Fin 11 → ℕ := ![1,2,2,2,3,3,1,1,3,3,1]
def denominator67 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers67 a)
theorem denominator67_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator67 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers67 (1 : K) (by norm_num)
def powers68 : Fin 11 → ℕ := ![0,0,2,2,5,5,1,1,3,3,1]
def denominator68 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers68 a)
theorem denominator68_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator68 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers68 (1 : K) (by norm_num)
def powers69 : Fin 11 → ℕ := ![1,4,1,1,3,3,0,1,1,1,1]
def denominator69 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers69 a)
theorem denominator69_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator69 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers69 (1 : K) (by norm_num)
def powers70 : Fin 11 → ℕ := ![5,6,1,1,2,2,0,1,1,1,1]
def denominator70 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers70 a)
theorem denominator70_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator70 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers70 (1 : K) (by norm_num)
def powers71 : Fin 11 → ℕ := ![1,0,0,0,2,2,1,0,0,0,0]
def denominator71 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers71 a)
theorem denominator71_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator71 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers71 (1 : K) (by norm_num)
def powers72 : Fin 11 → ℕ := ![1,4,1,1,4,4,1,1,1,1,1]
def denominator72 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers72 a)
theorem denominator72_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator72 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers72 (1 : K) (by norm_num)
def powers73 : Fin 11 → ℕ := ![5,6,1,1,3,3,1,1,1,1,1]
def denominator73 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers73 a)
theorem denominator73_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator73 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers73 (1 : K) (by norm_num)
def powers74 : Fin 11 → ℕ := ![0,0,0,0,4,4,1,1,1,1,1]
def denominator74 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers74 a)
theorem denominator74_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator74 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers74 (1 : K) (by norm_num)
def powers75 : Fin 11 → ℕ := ![2,2,1,1,5,5,1,1,1,1,1]
def denominator75 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers75 a)
theorem denominator75_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator75 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers75 (1 : K) (by norm_num)
def powers76 : Fin 11 → ℕ := ![5,4,1,1,1,1,0,0,1,1,0]
def denominator76 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers76 a)
theorem denominator76_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator76 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers76 (1 : K) (by norm_num)
def powers77 : Fin 11 → ℕ := ![9,6,1,1,1,1,0,0,1,1,0]
def denominator77 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers77 a)
theorem denominator77_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator77 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers77 (1 : K) (by norm_num)
def powers78 : Fin 11 → ℕ := ![0,0,1,1,2,2,0,0,1,1,1]
def denominator78 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers78 a)
theorem denominator78_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator78 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers78 (1 : K) (by norm_num)
def powers79 : Fin 11 → ℕ := ![1,2,2,2,3,3,0,1,2,2,1]
def denominator79 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers79 a)
theorem denominator79_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator79 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers79 (1 : K) (by norm_num)
def powers80 : Fin 11 → ℕ := ![3,2,1,1,1,1,0,0,1,1,1]
def denominator80 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers80 a)
theorem denominator80_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator80 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers80 (1 : K) (by norm_num)
def powers81 : Fin 11 → ℕ := ![5,4,2,2,2,2,0,1,2,2,1]
def denominator81 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers81 a)
theorem denominator81_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator81 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers81 (1 : K) (by norm_num)
def powers82 : Fin 11 → ℕ := ![5,4,1,1,2,2,1,0,1,1,0]
def denominator82 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers82 a)
theorem denominator82_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator82 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers82 (1 : K) (by norm_num)
def powers83 : Fin 11 → ℕ := ![9,6,1,1,1,1,1,0,1,1,0]
def denominator83 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers83 a)
theorem denominator83_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator83 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers83 (1 : K) (by norm_num)
def powers84 : Fin 11 → ℕ := ![1,0,0,0,2,2,1,0,1,1,0]
def denominator84 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers84 a)
theorem denominator84_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator84 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers84 (1 : K) (by norm_num)
def powers85 : Fin 11 → ℕ := ![0,0,1,1,3,3,1,0,1,1,1]
def denominator85 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers85 a)
theorem denominator85_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator85 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers85 (1 : K) (by norm_num)
def powers86 : Fin 11 → ℕ := ![1,2,2,2,4,4,1,1,2,2,1]
def denominator86 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers86 a)
theorem denominator86_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator86 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers86 (1 : K) (by norm_num)
def powers87 : Fin 11 → ℕ := ![3,2,1,1,2,2,1,0,1,1,1]
def denominator87 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers87 a)
theorem denominator87_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator87 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers87 (1 : K) (by norm_num)
def powers88 : Fin 11 → ℕ := ![5,4,2,2,3,3,1,1,2,2,1]
def denominator88 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers88 a)
theorem denominator88_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator88 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers88 (1 : K) (by norm_num)
def powers89 : Fin 11 → ℕ := ![0,0,0,0,3,3,1,0,1,1,1]
def denominator89 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers89 a)
theorem denominator89_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator89 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers89 (1 : K) (by norm_num)
def powers90 : Fin 11 → ℕ := ![0,0,1,1,4,4,1,1,2,2,1]
def denominator90 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers90 a)
theorem denominator90_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator90 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers90 (1 : K) (by norm_num)
def powers91 : Fin 11 → ℕ := ![0,0,1,1,4,4,1,0,1,1,1]
def denominator91 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers91 a)
theorem denominator91_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator91 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers91 (1 : K) (by norm_num)
def powers92 : Fin 11 → ℕ := ![2,0,2,2,5,5,1,1,2,2,1]
def denominator92 (v N Z : K) : K := (1 : K)*(∏ a : Fin 11, factors v N Z a ^ powers92 a)
theorem denominator92_ne (v : K) (hv : Transcendental ℚ v) (n k3 : ℕ) :
    denominator92 v (v^n) ((v^k3)^2)≠0 :=
  actual_product_ne v hv n k3 powers92 (1 : K) (by norm_num)
end
end JonesRec.Skein.K811Color2MovingPoleSecondProjectionData811
