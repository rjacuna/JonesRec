# Layer 4a: the explicit 6j table is orthogonal (O) and q-Racah polynomial (P)

`Engine/Tridiagonal.lean` proves `Tridiag` (layer 5) from `SixJFacts` = (O) + (P). This directory holds the
mathematics and computer-algebra certificates for proving `SixJFacts` about the engine's **explicit** formulas
(`Engine.theta`, `Engine.tet`, `Engine.recouple`) by q-series algebra alone. No diagram model is involved; that is
layer 4b.

Every identity below was found and checked in Sage (the `.sage` files; run them with `sage file.sage` from this
directory). In Lean, each is a polynomial identity checked by `ring` after clearing `v - v⁻¹`.

## Status: all of it is in Lean (v1.10.0)

| here | Lean |
| --- | --- |
| Racah's sum, `U = f g S` | `QSeries/Racah.lean` (`racF`, `racS`), `Engine/SixJTable.lean` (`tet_eq`, `entry_eq`) |
| (1) the recurrence and its certificate | `QSeries/RacahCert.lean` (`racah_cleared`, `racah_scalar`), `Racah.lean` (`racah_rec`, `racah_rec0`) |
| (P) | `Engine/SixJPoly.lean` (`racS_poly`, `sixj_poly`) |
| (2) symmetrisation, `U² = λ I` | `Racah.lean` (`symm_scalar`, `symm_scalar0`), `Engine/SixJWeights.lean` (`symW`), `Engine/SixJOrth.lean`, `Engine/SixJFacts.lean` (`VV_scalar`) |
| (3) the `₆φ₅` sum and its WZ certificate | `QSeries/VWP.lean` (`wz_scalar`, `vwp_sum`), `SixJWeights.lean` (`lastrow_term`), `SixJFacts.lean` (`VV_last`) |
| (O), `SixJFacts` | `SixJFacts.lean` (`sixj_orth`, `sixjFacts_of_generic`, `sixjRec_eq_generic`, `sixj_inverse_generic`) |

One difference of bookkeeping: the Lean proof keeps the constant `c = 1/([n]!³ [j]!)` of `f` outside the weights,
so its `λ` is `([n]!³ [j]!)²` and `c² λ = 1`; here `f` carries `c` and `λ = 1`. The genericity order used in Lean is
`6(2n + j) + 8`, looser than the bound below, to keep the arithmetic side conditions uniform across the files.

## Notation

* `v = A²`; `[m] = (v^m - v^-m) / (v - v^-1)` for `m ∈ ℤ`; `{m} = v^m + v^-m`.
* `rf m = 1/[m]!` for `m ≥ 0` and `0` for `m < 0`. For **every** `m ∈ ℤ`, `rf m = [m+1] · rf (m+1)`, given
  `[m+1] ≠ 0` when `m ≥ 0`. So factorial shifts are multiplications by q-integers, and a sum over `ℤ` needs no
  bounds.
* The table `U[c, e] = recouple n n c n j e = {n n c; n j e}`, with rows `c = 2a` and columns `e = 2b`, and
  `p = (n + j)/2`. The channels are `a, b ∈ [|n-p|, min(n, p)]`.

## Racah's sum, uniform in both regimes

`tet(n, j, c, n, n, e)` has faces `A = (n+a, p+a, p+b, n+b)` and `B = (p+a+b, n+a+b, n+p)`. Then

    S(a, b) = Σ_{k∈ℤ} F(a,b,k),
    F(a,b,k) = (-1)^k [k+1]! rf(k-A1) rf(k-A2) rf(k-A3) rf(k-A4) rf(B1-k) rf(B2-k) rf(B3-k),

and `U[2a, 2b] = f(a) g(b) S(a, b)`, where

    h(x) = [x]!² [p-n+x]! [n-p+x]! [p-x]! [n-x]!,
    f(a) = h(a) / ([2a]! [n]!³ [j]!),
    g(b) = h(b) Δ_{2b} / ([2b]! θ(n,j,2b) θ(n,n,2b)).

`S(a, b) = S(b, a)`, since `A` and `B` are swapped as sets. So `U = S · D` with `D = diag(normD)`: the tetrahedral
symmetry.

## (1) The three-term recurrence (`zeilsym.sage`, `recurrence_certificate.txt`)

    x(b) S(a,b) = α'(a) S(a+1,b) + β'(a) S(a,b) + γ'(a) S(a-1,b),     x(b) = v^{2b+1} + v^{-2b-1},
    α'(a) = (v-v⁻¹)² [a+1]² [a+1+p-n] [a+1+n-p] / ([2a+1] [2a+2])
    β'(a) = {n-p} {p+1} {n+1} / ({a} {a+1})                        (no dependence on the column)
    γ'(a) = (v-v⁻¹)² [n+a+1] [p+a+1] [n-a+1] [p-a+1] / ([2a] [2a+1])

The certificate is the telescoping `x F(a) - α' F(a+1) - β' F(a) - γ' F(a-1) = G(k+1) - G(k)` with

    G(k) = (Σ_{i ∈ {-4,-2,0,2,4}} c_i v^{ik}) · F(a,b,k) / ([B1+1-k] [B2+1-k]).

The coefficients `c_i` are listed in `recurrence_certificate.txt`. In `rf` form, `G` is `F` with its `B1` and `B2`
slots shifted up by one, so it involves no division. For `U` the coefficients are `α(a) = (v-v⁻¹)² [n-a] [p-a]` and
`γ(a) = (v-v⁻¹)² [a]² [a-n+p] [a+n-p] [n+a+1] [p+a+1] / ([2a-1] [2a]² [2a+1])`, and `β` is unchanged.
`checkS.sage` checks the conversion from `S` to `U`.

**(P)** follows by induction: `φ(e) = U[a_min, e]`, `P_0 = 1`, `P_{r+1} = ((X - β_r) P_r - γ_r P_{r-1}) / α_r`,
where `α_r ≠ 0` under genericity.

## (2) Symmetrisation, hence U² = λ I (`sym.sage`)

`normD(2a) · α(a) = normD(2a+2) · γ(a+1)`. So `D·T` is symmetric, where `T` is the tridiagonal matrix of the
recurrence, and with `U = S·D`:

* `U X = T U` (the recurrence), and `X U = U T` (the recurrence transposed through the symmetry of `S`);
* `U²` commutes with `X = diag(x(e))`, whose entries are distinct, so `U²` is diagonal;
* `U²` commutes with `T`, which is irreducible (`α ≠ 0`), so `U² = λ I`.

Because `normG = 1/normD`, the inverse relation (O) is exactly `U² = I`.

## (3) λ = 1: a terminating very-well-poised 6φ5 (`vwp.sage`, `wz.sage`, `wzsym.sage`)

In the last row `a = m = min(n, p)`, Racah's sum is the single term `k = n + p`, in both regimes. The prefactors
collapse, `(fg)(b) = (-1)^{n+p} [2b+1] [b]!² [b+g]! [b-g]! [p-b]! [n-b]! / ([n+b+1]! [p+b+1]!)` with
`g = |n-p|`, and `λ = (U²)[m, m] = 1` becomes

    Σ_{b=g}^{min(n,p)} [2b+1] [b+g]! / ([n+b+1]! [p+b+1]! [n-b]! [p-b]! [b-g]!)
        = [g]! [n+p-g]! / ([n]! [p]! [n-g]! [p-g]! [n+p+1]!),

which holds for **independent** `n, p, g` (`vwp.sage`). The WZ certificate for the shift `n → n+1` (`wzsym.sage`,
`wz_certificate.txt`), with `X = v^b`, `N = v^n`, `P = v^p` and `Gv = v^g`:

    R(b) = N (-Gv² X⁻³ + (v²P²Gv² + Gv² + 1) X⁻¹ - (v²P²Gv² + v²P² + 1) X + v²P² X³)
           / ((v-v⁻¹)² (Gv² - v²N²P²) [2b+1] [n+1-b]),

and `F(n+1,b) - F(n,b) = R(b+1)F(n,b+1) - R(b)F(n,b)`, where `F` is the summand divided by the right-hand side.
The base case `n = g` is a single term. Substituting `g = |n-p|` gives `λ = 1` exactly.

## Genericity

All of this is identities of rational functions of `v`, specialised at a point where the divisors used are
nonzero: `[k] ≠ 0` for `1 ≤ k ≤ 2n + 2j + 4`. That is the engine's own `order_ok` condition on its evaluation
points. The same bound also makes the Casimir eigenvalues `x(e)` distinct.
