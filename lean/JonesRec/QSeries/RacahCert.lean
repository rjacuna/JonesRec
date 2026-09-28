import JonesRec.QSeries.Basic

/-!
# The three-term recurrence of Racah's sum: the certificate identity

`lean/certificates/README.md`, part (1).  Racah's sum for the tetrahedron `tet(n, 2p-n, 2a, n, n, 2b)` is
`S(a) = Σ_k F(a, k)`, `F = (-1)^k [k+1]! Π rf(k - A_i) Π rf(B_j - k)` with `A = (n+a, p+a, p+b, n+b)`,
`B = (p+a+b, n+a+b, n+p)`, and for `a ≥ 1` it satisfies

    x(b) S(a) = α'(a) S(a+1) + β'(a) S(a) + γ'(a) S(a-1),        x(b) = v^{2b+1} + v^{-2b-1},

because `x F(a) - α' F(a+1) - β' F(a) - γ' F(a-1) = G(k+1) - G(k)`.  The certificate `G` found by
`lean/certificates/zeilsym.sage` factors: it is `κ q(v^k) / v^{2k}` times the summand with its `A3` and `A4` slots
shifted down by one and its `B1`, `B2` slots shifted up by one, where `q` is a quartic in `v^k` (`racQa + racQb`,
exported verbatim) and `κ = N P Vb² (v - v⁻¹)² / racWd`.  Every term then shares the factor `[k-A3+1][k-A4+1]`,
and what is left is the rational identity `racah_scalar`, in the atoms `X = v^k`, `N = v^n`, `P = v^p`, `Va = v^a`,
`Vb = v^b`.
-/

namespace JonesRec
namespace QSeries

variable {K : Type*} [Field K]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Half of the certificate quartic (`lean/certificates/zeilsym.sage`, exported verbatim). -/
noncomputable def racQa (v N P Va Vb T : K) : K :=
  (-v ^ 10 * N ^ 4 * P ^ 4 * Va ^ 8 * Vb ^ 4)
  + (v ^ 8 * N ^ 4 * P ^ 2 * Va ^ 10 * Vb ^ 4)
  + (v ^ 8 * N ^ 2 * P ^ 4 * Va ^ 10 * Vb ^ 4)
  + (-v ^ 8 * N ^ 4 * P ^ 4 * Va ^ 6 * Vb ^ 4)
  + (-v ^ 8 * N ^ 2 * P ^ 2 * Va ^ 8 * Vb ^ 4 * T ^ 2)
  + (-v ^ 6 * N ^ 4 * P ^ 2 * Va ^ 10 * Vb ^ 2)
  + (-v ^ 6 * N ^ 2 * P ^ 4 * Va ^ 10 * Vb ^ 2)
  + (v ^ 6 * N ^ 4 * P ^ 2 * Va ^ 8 * Vb ^ 4)
  + (v ^ 6 * N ^ 2 * P ^ 4 * Va ^ 8 * Vb ^ 4)
  + (v ^ 8 * N ^ 4 * P ^ 2 * Va ^ 6 * Vb ^ 2 * T ^ 2)
  + (v ^ 8 * N ^ 2 * P ^ 4 * Va ^ 6 * Vb ^ 2 * T ^ 2)
  + (-v ^ 6 * N ^ 2 * P ^ 2 * Va ^ 8 * Vb ^ 4)
  + (v ^ 8 * N ^ 2 * P ^ 2 * Va ^ 4 * Vb ^ 4 * T ^ 2)
  + (-v ^ 6 * N ^ 2 * P ^ 2 * Va ^ 6 * Vb ^ 4 * T ^ 2)
  + (v ^ 6 * N ^ 4 * P ^ 2 * Va ^ 6 * Vb ^ 2)
  + (v ^ 6 * N ^ 2 * P ^ 4 * Va ^ 6 * Vb ^ 2)
  + (v ^ 6 * N ^ 4 * P ^ 2 * Va ^ 4 * Vb ^ 2 * T ^ 2)
  + (v ^ 6 * N ^ 2 * P ^ 4 * Va ^ 4 * Vb ^ 2 * T ^ 2)
  + (-v ^ 4 * N ^ 2 * P ^ 2 * Va ^ 6 * Vb ^ 4)
  + (v ^ 4 * N ^ 2 * P ^ 2 * Va ^ 8 * T ^ 2)
  + (-v ^ 6 * N ^ 4 * Va ^ 4 * Vb ^ 2 * T ^ 2)
  + (-2 * v ^ 6 * N ^ 2 * P ^ 2 * Va ^ 4 * Vb ^ 2 * T ^ 2)
  + (-v ^ 6 * P ^ 4 * Va ^ 4 * Vb ^ 2 * T ^ 2)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
/-- Half of the certificate quartic (`lean/certificates/zeilsym.sage`, exported verbatim). -/
noncomputable def racQb (v N P Va Vb T : K) : K :=
  (-v ^ 4 * N ^ 4 * Va ^ 6 * Vb ^ 2 * T ^ 2)
  + (-2 * v ^ 4 * N ^ 2 * P ^ 2 * Va ^ 6 * Vb ^ 2 * T ^ 2)
  + (-v ^ 4 * P ^ 4 * Va ^ 6 * Vb ^ 2 * T ^ 2)
  + (v ^ 6 * N ^ 2 * P ^ 2 * Va ^ 2 * Vb ^ 4 * T ^ 2)
  + (-v ^ 6 * N ^ 2 * P ^ 2 * Va ^ 4 * T ^ 4)
  + (v ^ 4 * N ^ 2 * Va ^ 6 * Vb ^ 2 * T ^ 2)
  + (v ^ 4 * P ^ 2 * Va ^ 6 * Vb ^ 2 * T ^ 2)
  + (v ^ 4 * N ^ 2 * Va ^ 4 * Vb ^ 2 * T ^ 4)
  + (v ^ 4 * P ^ 2 * Va ^ 4 * Vb ^ 2 * T ^ 4)
  + (-v ^ 4 * N ^ 2 * P ^ 2 * Va ^ 4 * T ^ 2)
  + (v ^ 2 * N ^ 2 * P ^ 2 * Va ^ 6 * T ^ 2)
  + (-v ^ 4 * N ^ 2 * P ^ 2 * Va ^ 2 * T ^ 4)
  + (v ^ 2 * N ^ 2 * Va ^ 4 * Vb ^ 2 * T ^ 2)
  + (v ^ 2 * P ^ 2 * Va ^ 4 * Vb ^ 2 * T ^ 2)
  + (v ^ 4 * N ^ 2 * Va ^ 2 * T ^ 4)
  + (v ^ 4 * P ^ 2 * Va ^ 2 * T ^ 4)
  + (-v ^ 4 * N ^ 2 * Vb ^ 2 * T ^ 4)
  + (-v ^ 4 * P ^ 2 * Vb ^ 2 * T ^ 4)
  + (-v ^ 2 * N ^ 2 * P ^ 2 * Va ^ 2 * T ^ 2)
  + (-v ^ 2 * Va ^ 4 * T ^ 4)
  + (v ^ 2 * N ^ 2 * T ^ 4)
  + (v ^ 2 * P ^ 2 * T ^ 4)
  + (-Va ^ 2 * T ^ 4)

/-- The certificate denominator. -/
noncomputable def racWd (v N P Va Vb : K) : K := (-v ^ 9 * N ^ 3 * P ^ 3 * Va ^ 10 * Vb ^ 4 + 2 * v ^ 7 * N ^ 3 * P ^ 3 * Va ^ 10 * Vb ^ 4 + v ^ 9 * N ^ 3 * P ^ 3 * Va ^ 6 * Vb ^ 4 - v ^ 7 * N ^ 3 * P ^ 3 * Va ^ 8 * Vb ^ 4 - v ^ 5 * N ^ 3 * P ^ 3 * Va ^ 10 * Vb ^ 4 - v ^ 7 * N ^ 3 * P ^ 3 * Va ^ 6 * Vb ^ 4 + 2 * v ^ 5 * N ^ 3 * P ^ 3 * Va ^ 8 * Vb ^ 4 + v ^ 7 * N ^ 3 * P ^ 3 * Va ^ 4 * Vb ^ 4 - v ^ 5 * N ^ 3 * P ^ 3 * Va ^ 6 * Vb ^ 4 - v ^ 3 * N ^ 3 * P ^ 3 * Va ^ 8 * Vb ^ 4 - v ^ 7 * N ^ 3 * P ^ 3 * Va ^ 2 * Vb ^ 4 - v ^ 5 * N ^ 3 * P ^ 3 * Va ^ 4 * Vb ^ 4 + v ^ 3 * N ^ 3 * P ^ 3 * Va ^ 6 * Vb ^ 4 + 2 * v ^ 5 * N ^ 3 * P ^ 3 * Va ^ 2 * Vb ^ 4 - v ^ 3 * N ^ 3 * P ^ 3 * Va ^ 4 * Vb ^ 4 - v ^ 5 * N ^ 3 * P ^ 3 * Vb ^ 4 - v ^ 3 * N ^ 3 * P ^ 3 * Va ^ 2 * Vb ^ 4 + v * N ^ 3 * P ^ 3 * Va ^ 4 * Vb ^ 4 + 2 * v ^ 3 * N ^ 3 * P ^ 3 * Vb ^ 4 - v * N ^ 3 * P ^ 3 * Vb ^ 4)
/-- The certificate quartic. -/
noncomputable def racQ (v N P Va Vb T : K) : K := racQa v N P Va Vb T + racQb v N P Va Vb T

/-- `x(b) = v^{2b+1} + v^{-2b-1}`, the Casimir eigenvalue of the column. -/
noncomputable def racX (v Vb : K) : K := v * Vb ^ 2 + (v * Vb ^ 2)⁻¹

/-- `α'(a) = (v - v⁻¹)² [a+1]² [a+1+p-n] [a+1+n-p] / ([2a+1] [2a+2])`. -/
noncomputable def racAl (v N P Va : K) : K :=
  (v - v⁻¹) ^ 2 * Q v (v * Va) ^ 2 * Q v (v * Va * P / N) * Q v (v * Va * N / P) / (Q v (v * Va ^ 2) * Q v (v ^ 2 * Va ^ 2))

/-- `β'(a) = {n-p} {p+1} {n+1} / ({a} {a+1})`, with `{m} = v^m + v^{-m}`. -/
noncomputable def racBe (v N P Va : K) : K :=
  (N / P + P / N) * (v * P + (v * P)⁻¹) * (v * N + (v * N)⁻¹) / ((Va + Va⁻¹) * (v * Va + (v * Va)⁻¹))

/-- `γ'(a) = (v - v⁻¹)² [n+a+1] [p+a+1] [n-a+1] [p-a+1] / ([2a] [2a+1])`. -/
noncomputable def racGa (v N P Va : K) : K :=
  (v - v⁻¹) ^ 2 * Q v (v * N * Va) * Q v (v * P * Va) * Q v (v * N / Va) * Q v (v * P / Va) / (Q v (Va ^ 2) * Q v (v * Va ^ 2))

/-- The certificate's constant `κ = N P Vb² (v - v⁻¹)² / racWd`. -/
noncomputable def racKappa (v N P Va Vb : K) : K := N * P * Vb ^ 2 * (v - v⁻¹) ^ 2 / racWd v N P Va Vb

/-- The four products of q-integers the telescoping's terms carry, besides their coefficients. -/
noncomputable def racT1 (v N P Va Vb X : K) : K :=
  Q v (v * X / (N * Va)) * Q v (v * X / (P * Va)) * Q v (v * (P * Va * Vb) / X) * Q v (v * (N * Va * Vb) / X)
noncomputable def racT2 (v N P Va X : K) : K :=
  Q v (X / (N * Va)) * Q v (v * X / (N * Va)) * Q v (X / (P * Va)) * Q v (v * X / (P * Va))
noncomputable def racT3 (v N P Va Vb X : K) : K :=
  Q v ((P * Va * Vb) / X) * Q v (v * (P * Va * Vb) / X) * Q v ((N * Va * Vb) / X) * Q v (v * (N * Va * Vb) / X)
noncomputable def racT4 (v N P Va Vb X : K) : K :=
  Q v (v ^ 2 * X) * Q v (v * (P * Va * Vb) / X) * Q v (v * (N * Va * Vb) / X) * Q v ((N * P) / X)
noncomputable def racT5 (v N P Va Vb X : K) : K :=
  Q v (v * X / (N * Va)) * Q v (v * X / (P * Va)) * Q v (X / (P * Vb)) * Q v (X / (N * Vb))

/-- The numerators of `α'`, `β'`, `γ'`, `κ`: each coefficient is its numerator over a product of q-integers. -/
noncomputable def nAl (v N P Va : K) : K :=
  (v - v⁻¹) ^ 2 * Q v (v * Va) ^ 2 * Q v (v * Va * P / N) * Q v (v * Va * N / P)
noncomputable def nBe (v N P : K) : K := (N / P + P / N) * (v * P + (v * P)⁻¹) * (v * N + (v * N)⁻¹)
noncomputable def nGa (v N P Va : K) : K :=
  (v - v⁻¹) ^ 2 * Q v (v * N * Va) * Q v (v * P * Va) * Q v (v * N / Va) * Q v (v * P / Va)
noncomputable def nKa (v N P Vb : K) : K := N * P * Vb ^ 2 * (v - v⁻¹) ^ 2
/-- `{a}{a+1}`, the denominator of `β'`. -/
noncomputable def dBe (v Va : K) : K := (Va + Va⁻¹) * (v * Va + (v * Va)⁻¹)

set_option maxRecDepth 200000 in
set_option maxHeartbeats 0 in
/-- **The telescoping with its coefficients' denominators cleared**: multiplied through by
`[2a][2a+1][2a+2] · {a}{a+1} · racWd`, every remaining denominator is an atom or `v - v⁻¹`, and `ring` decides it. -/
theorem racah_cleared (v N P Va Vb X : K) (hv : v ≠ 0) (hN : N ≠ 0) (hP : P ≠ 0) (hVa : Va ≠ 0) (hVb : Vb ≠ 0)
    (hX : X ≠ 0) (hd : v - v⁻¹ ≠ 0) :
    Q v (Va ^ 2) * Q v (v * Va ^ 2) * Q v (v ^ 2 * Va ^ 2) * dBe v Va * racWd v N P Va Vb * racX v Vb
        * racT1 v N P Va Vb X
      - nBe v N P * (Q v (Va ^ 2) * Q v (v * Va ^ 2) * Q v (v ^ 2 * Va ^ 2)) * racWd v N P Va Vb * racT1 v N P Va Vb X
      - nAl v N P Va * Q v (Va ^ 2) * dBe v Va * racWd v N P Va Vb * racT2 v N P Va X
      - nGa v N P Va * Q v (v ^ 2 * Va ^ 2) * dBe v Va * racWd v N P Va Vb * racT3 v N P Va Vb X
    = -(nKa v N P Vb * (Q v (Va ^ 2) * Q v (v * Va ^ 2) * Q v (v ^ 2 * Va ^ 2)) * dBe v Va)
        * racQ v N P Va Vb (v * X) / (v * X) ^ 2 * racT4 v N P Va Vb X
      - nKa v N P Vb * (Q v (Va ^ 2) * Q v (v * Va ^ 2) * Q v (v ^ 2 * Va ^ 2)) * dBe v Va
        * racQ v N P Va Vb X / X ^ 2 * racT5 v N P Va Vb X := by
  have hd' : v ^ 2 - 1 ≠ 0 := by intro h; apply hd; field_simp; linear_combination h
  unfold dBe racX nAl nBe nGa nKa racT1 racT2 racT3 racT4 racT5 Q
  unfold racQ racQa racQb racWd
  field_simp
  ring

/-- **The telescoping, normalised**: `(x - β') T1 - α' T2 - γ' T3 = -κ q(vX)/(vX)² T4 - κ q(X)/X² T5`.  From the
cleared form: with every compound expression an atom, dividing out the coefficients' denominators is a small
rational identity. -/
theorem racah_scalar (v N P Va Vb X : K) (hv : v ≠ 0) (hN : N ≠ 0) (hP : P ≠ 0) (hVa : Va ≠ 0) (hVb : Vb ≠ 0)
    (hX : X ≠ 0) (hd : v - v⁻¹ ≠ 0) (hWd : racWd v N P Va Vb ≠ 0)
    (h2a : Q v (Va ^ 2) ≠ 0) (h2a1 : Q v (v * Va ^ 2) ≠ 0) (h2a2 : Q v (v ^ 2 * Va ^ 2) ≠ 0)
    (hba : Va + Va⁻¹ ≠ 0) (hba1 : v * Va + (v * Va)⁻¹ ≠ 0) :
    (racX v Vb - racBe v N P Va) * racT1 v N P Va Vb X - racAl v N P Va * racT2 v N P Va X
      - racGa v N P Va * racT3 v N P Va Vb X
    = -racKappa v N P Va Vb * racQ v N P Va Vb (v * X) / (v * X) ^ 2 * racT4 v N P Va Vb X
      - racKappa v N P Va Vb * racQ v N P Va Vb X / X ^ 2 * racT5 v N P Va Vb X := by
  have key := racah_cleared v N P Va Vb X hv hN hP hVa hVb hX hd
  have hdb : dBe v Va ≠ 0 := mul_ne_zero hba hba1
  have eAl : racAl v N P Va = nAl v N P Va / (Q v (v * Va ^ 2) * Q v (v ^ 2 * Va ^ 2)) := rfl
  have eGa : racGa v N P Va = nGa v N P Va / (Q v (Va ^ 2) * Q v (v * Va ^ 2)) := rfl
  have eBe : racBe v N P Va = nBe v N P / dBe v Va := rfl
  have eKa : racKappa v N P Va Vb = nKa v N P Vb / racWd v N P Va Vb := rfl
  rw [eAl, eGa, eBe, eKa]
  generalize Q v (Va ^ 2) = q0 at key h2a ⊢
  generalize Q v (v * Va ^ 2) = q1 at key h2a1 ⊢
  generalize Q v (v ^ 2 * Va ^ 2) = q2 at key h2a2 ⊢
  generalize dBe v Va = db at key hdb ⊢
  generalize racWd v N P Va Vb = wd at key hWd ⊢
  generalize racX v Vb = x at key ⊢
  generalize nAl v N P Va = na at key ⊢
  generalize nBe v N P = nb at key ⊢
  generalize nGa v N P Va = ng at key ⊢
  generalize nKa v N P Vb = nk at key ⊢
  generalize racT1 v N P Va Vb X = t1 at key ⊢
  generalize racT2 v N P Va X = t2 at key ⊢
  generalize racT3 v N P Va Vb X = t3 at key ⊢
  generalize racT4 v N P Va Vb X = t4 at key ⊢
  generalize racT5 v N P Va Vb X = t5 at key ⊢
  generalize racQ v N P Va Vb (v * X) = r4 at key ⊢
  generalize racQ v N P Va Vb X = r5 at key ⊢
  field_simp
  field_simp at key
  linear_combination key

end QSeries
end JonesRec

#print axioms JonesRec.QSeries.racah_scalar
