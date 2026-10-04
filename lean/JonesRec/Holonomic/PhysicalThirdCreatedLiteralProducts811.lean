import Mathlib

-- Literal source SHA256 2a4a41326cd5c818d0a5349861be2ad3ca4d738de9db27e07d4fdca7de4dd6ff
namespace JonesRec.Holonomic.PhysicalThirdCreatedLiteralProducts811
variable {K : Type*} [Field K]
set_option maxHeartbeats 4000000
def numerator3 (v N Y : K) : K :=
  (-1 : K) * Y^1 + (1 : K) * v^2 * Y^1 + (1 : K) * v^2 * N^2 + (1 : K) * v^2 * N^2 * Y^1 + (-1 : K) * v^4 * N^2 + (-1 : K) * v^4 * N^2 * Y^1 + (-1 : K) * v^4 * N^4 + (1 : K) * v^6 * N^4

def denominator3 (v N Y : K) : K :=
  (1 : K) * v^9 * N^6 + (-1 : K) * v^13 * N^8 + (-1 : K) * v^13 * N^8 * Y^1 + (1 : K) * v^17 * N^10 * Y^1

def numerator100 (v N Y : K) : K :=
  (-1 : K) * v^13 * N^6 * Y^1 + (1 : K) * v^15 * N^6 * Y^1 + (1 : K) * v^17 * N^8 + (1 : K) * v^17 * N^8 * Y^1 + (-1 : K) * v^19 * N^8 + (-1 : K) * v^19 * N^8 * Y^1 + (-1 : K) * v^21 * N^10 + (1 : K) * v^23 * N^10

def denominator100 (v N Y : K) : K :=
  (-1 : K) + (-1 : K) * v^4 * N^2 + (1 : K) * v^4 * N^2 * Y^1 + (1 : K) * v^8 * N^4 * Y^1 + (2 : K) * v^10 * N^4 + (2 : K) * v^14 * N^6 + (-2 : K) * v^14 * N^6 * Y^1 + (-2 : K) * v^18 * N^8 * Y^1 + (-1 : K) * v^20 * N^8 + (-1 : K) * v^24 * N^10 + (1 : K) * v^24 * N^10 * Y^1 + (1 : K) * v^28 * N^12 * Y^1

def numerator102 (v N Y : K) : K :=
  (-1 : K) * Y^1 + (1 : K) * v^2 * N^2 + (1 : K) * v^2 * N^2 * Y^1 + (-1 : K) * v^4 * N^2 * Y^1 + (-1 : K) * v^4 * N^4 + (1 : K) * v^6 * N^4 + (1 : K) * v^6 * N^4 * Y^1 + (-1 : K) * v^8 * N^6 + (2 : K) * v^10 * N^4 * Y^1 + (-2 : K) * v^12 * N^6 + (-2 : K) * v^12 * N^6 * Y^1 + (2 : K) * v^14 * N^6 * Y^1 + (2 : K) * v^14 * N^8 + (-2 : K) * v^16 * N^8 + (-2 : K) * v^16 * N^8 * Y^1 + (2 : K) * v^18 * N^10 + (-1 : K) * v^20 * N^8 * Y^1 + (1 : K) * v^22 * N^10 + (1 : K) * v^22 * N^10 * Y^1 + (-1 : K) * v^24 * N^10 * Y^1 + (-1 : K) * v^24 * N^12 + (1 : K) * v^26 * N^12 + (1 : K) * v^26 * N^12 * Y^1 + (-1 : K) * v^28 * N^14

def denominator102 (v N Y : K) : K :=
  (1 : K) * v^22 * N^12 * Y^1 + (-1 : K) * v^26 * N^14 + (-2 : K) * v^26 * N^14 * Y^1 + (2 : K) * v^30 * N^16 + (1 : K) * v^30 * N^16 * Y^1 + (-1 : K) * v^34 * N^18

def numerator103 (v N Y : K) : K :=
  (1 : K) * Y^1 + (-1 : K) * v^2 * Y^1 + (-1 : K) * v^2 * N^2 + (-1 : K) * v^2 * N^2 * Y^1 + (1 : K) * v^4 * N^2 + (2 : K) * v^4 * N^2 * Y^1 + (1 : K) * v^4 * N^4 + (-1 : K) * v^6 * N^2 * Y^1 + (-2 : K) * v^6 * N^4 + (-1 : K) * v^6 * N^4 * Y^1 + (1 : K) * v^8 * N^4 + (1 : K) * v^8 * N^4 * Y^1 + (1 : K) * v^8 * N^6 + (-2 : K) * v^10 * N^4 * Y^1 + (-1 : K) * v^10 * N^6 + (2 : K) * v^12 * N^4 * Y^1 + (2 : K) * v^12 * N^6 + (2 : K) * v^12 * N^6 * Y^1 + (-2 : K) * v^14 * N^6 + (-4 : K) * v^14 * N^6 * Y^1 + (-2 : K) * v^14 * N^8 + (2 : K) * v^16 * N^6 * Y^1 + (4 : K) * v^16 * N^8 + (2 : K) * v^16 * N^8 * Y^1 + (-2 : K) * v^18 * N^8 + (-2 : K) * v^18 * N^8 * Y^1 + (-2 : K) * v^18 * N^10 + (1 : K) * v^20 * N^8 * Y^1 + (2 : K) * v^20 * N^10 + (-1 : K) * v^22 * N^8 * Y^1 + (-1 : K) * v^22 * N^10 + (-1 : K) * v^22 * N^10 * Y^1 + (1 : K) * v^24 * N^10 + (2 : K) * v^24 * N^10 * Y^1 + (1 : K) * v^24 * N^12 + (-1 : K) * v^26 * N^10 * Y^1 + (-2 : K) * v^26 * N^12 + (-1 : K) * v^26 * N^12 * Y^1 + (1 : K) * v^28 * N^12 + (1 : K) * v^28 * N^12 * Y^1 + (1 : K) * v^28 * N^14 + (-1 : K) * v^30 * N^14

def denominator103 (v N Y : K) : K :=
  (1 : K) * v^13 * N^6 * Y^1 + (-1 : K) * v^17 * N^8 + (-2 : K) * v^17 * N^8 * Y^1 + (-2 : K) * v^19 * N^10 * Y^1 + (2 : K) * v^21 * N^10 + (1 : K) * v^21 * N^10 * Y^1 + (2 : K) * v^23 * N^12 + (4 : K) * v^23 * N^12 * Y^1 + (-1 : K) * v^25 * N^12 + (1 : K) * v^25 * N^14 * Y^1 + (-4 : K) * v^27 * N^14 + (-2 : K) * v^27 * N^14 * Y^1 + (-1 : K) * v^29 * N^16 + (-2 : K) * v^29 * N^16 * Y^1 + (2 : K) * v^31 * N^16 + (2 : K) * v^33 * N^18 + (1 : K) * v^33 * N^18 * Y^1 + (-1 : K) * v^37 * N^20

def numerator105 (v N Y : K) : K :=
  (1 : K) * Y^1 + (-2 : K) * v^2 * Y^1 + (-1 : K) * v^2 * N^2 + (-1 : K) * v^2 * N^2 * Y^1 + (1 : K) * v^4 * Y^1 + (2 : K) * v^4 * N^2 + (2 : K) * v^4 * N^2 * Y^1 + (1 : K) * v^4 * N^4 + (-1 : K) * v^6 * N^2 + (-1 : K) * v^6 * N^2 * Y^1 + (-2 : K) * v^6 * N^4 + (1 : K) * v^8 * N^4

def denominator105 (v N Y : K) : K :=
  (1 : K) + (-1 : K) * v^4 * N^2 + (-1 : K) * v^4 * N^2 * Y^1 + (-2 : K) * v^6 * N^4 + (1 : K) * v^8 * N^4 * Y^1 + (2 : K) * v^10 * N^6 + (2 : K) * v^10 * N^6 * Y^1 + (1 : K) * v^12 * N^8 + (-2 : K) * v^14 * N^8 * Y^1 + (-1 : K) * v^16 * N^10 + (-1 : K) * v^16 * N^10 * Y^1 + (1 : K) * v^20 * N^12 * Y^1

theorem product3 (v N Y : K)
    (ho : denominator3 v N Y ≠ 0)
    (he : denominator100 v N Y ≠ 0)
    (hb : denominator102 v N Y ≠ 0) :
    numerator3 v N Y / denominator3 v N Y =
      (numerator100 v N Y / denominator100 v N Y) *
      (numerator102 v N Y / denominator102 v N Y) := by
  field_simp [ho, he, hb]
  unfold numerator3 denominator3 numerator100 denominator100 numerator102 denominator102
  ring

#print axioms product3
theorem product105 (v N Y : K)
    (ho : denominator105 v N Y ≠ 0)
    (he : denominator100 v N Y ≠ 0)
    (hb : denominator103 v N Y ≠ 0) :
    numerator105 v N Y / denominator105 v N Y =
      (numerator100 v N Y / denominator100 v N Y) *
      (numerator103 v N Y / denominator103 v N Y) := by
  field_simp [ho, he, hb]
  unfold numerator105 denominator105 numerator100 denominator100 numerator103 denominator103
  ring

#print axioms product105
end JonesRec.Holonomic.PhysicalThirdCreatedLiteralProducts811
