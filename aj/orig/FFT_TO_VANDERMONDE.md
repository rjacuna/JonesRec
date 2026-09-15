# Recovering integer operator coefficients: replacing the FFT with a Vandermonde solve

This note explains a method for the last step of the AJ‑reconstruction (see
[AHAT_FROM_A.md](AHAT_FROM_A.md)): once the *shape* of the quantum A‑polynomial
$\hat A_K$ is known — its order, its $M$‑degree ($Q$‑degree), and its Newton‑polygon
support — recover the actual **integer Laurent‑polynomial coefficients** $u_{i,j}(q)$.

The natural idea is an **inverse FFT**. For the colored Jones it fails for a sharp,
structural reason, and the fix is to replace the FFT by an **exact Vandermonde solve
over a finite field**. The two are the same algorithm — evaluate, solve per point,
interpolate — but one is floating‑point over roots of unity and the other is exact over
$\mathbb F_p$.

---

## 1. The common skeleton: evaluate → solve → interpolate

Both methods start from the same observation. After a cheap **filter** pins down the
support (the nonzero $(M\text{-power},\text{shift})$ cells) and a normalization cell, the
operator specialized at a single point $q=g$ is a plain vector of numbers: solve the
per‑point nullspace

$$\sum_{\text{cells }(a,b)} \hat u_{a,b}(g)\;g^{\,na}\,J(n{+}b)\big|_{q=g} \;=\;0
\qquad(n=1,2,\dots)$$

for $\hat u(g)$ (a $1$‑dimensional kernel; there is **no $q$‑band** in this system — the
coefficients are numbers). Do this at *many* points $g$, then **interpolate** each cell's
sequence $\{\hat u_{a,b}(g)\}$ back to the polynomial $u_{a,b}(q)$.

The only difference between "FFT" and "Vandermonde" is **which points $g$** and **how you
interpolate**:

| | evaluation points | per‑point solve | interpolation (inverse map) | coefficient lift |
|---|---|---|---|---|
| **FFT** | $g=r\,\omega_b$, $\omega_b=e^{2\pi i b/B}$ (roots of unity $\times$ radius $r$) | complex SVD nullspace | inverse FFT of $\{u(r\omega_b)\}$ gives $\{c_e r^e\}$; divide by $r^e$ | **round** to nearest integer |
| **Vandermonde** | $g\in\mathbb F_p$ of full multiplicative order | exact $\mathbb F_p$ nullspace | solve the Vandermonde system $\sum_e c_e\,g^e=u(g)$ | **symmetric lift / rational reconstruction / CRT** |

They are the *same* transform: evaluating $u(q)=\sum_e c_e q^e$ at $B$ equally‑spaced
points on a circle is a DFT, so its inverse is an FFT; evaluating at arbitrary points is a
Vandermonde system, whose inverse is a Vandermonde solve. The FFT is just the special,
fast case where the points are roots of unity.

---

## 2. Why the FFT (floating point) fails for the colored Jones

The FFT is elegant and $O(B\log B)$, but it inherits two floating‑point diseases from the
fact that $\deg_q J_K(n)\sim c\,n^2$ (quadratic in the color):

1. **Cancellation near the unit circle.** Computing $J_K(n)|_q$ (via
   $\sum_k C(k)\sigma_k(n)$, the only way to reach the ~$170$ colors the operator needs)
   is a long alternating sum. At $|q|\approx1$ the terms are comparable and nearly cancel,
   so the result has only a few correct digits — the per‑point nullspace dissolves.
2. **Overflow away from the unit circle.** Moving $|q|=r$ off $1$ to break the
   cancellation makes $|J(n)|_q\sim r^{\pm n^2}$ blow up: for the ~$170$ colors needed,
   $|J|$ exceeds $10^{308}$ once $|r-1|\gtrsim0.01$.

These are **mutually exclusive**, and a radius sweep proves there is no escape (measured on
$6_2$, order 6, $Q$‑degree 31, 164 cells, $N_{\text{use}}=170$):

```
 r ≤ 0.95        →  OVERFLOW    (|J| > 10^308)
 r ∈ [0.98,1.01] →  no overflow, SVD gap ~0.6–0.7  (cancellation, no clean nullspace)
 r ≥ 1.02        →  OVERFLOW    (|J| > 10^308)
```

The usable annulus is too close to $1$ to break the cancellation, and everything past it
overflows. This is a **hard wall set by the $n^2$ degree**, not a tuning failure.
Extended‑exponent floats (MPFR) push the overflow boundary out — but that is just slow
exact arithmetic, at which point $\mathbb F_p$ is the clean choice.

*(For small, low‑degree operators the FFT is fine — this failure is specific to
high‑degree sequences like the colored Jones with a large operator.)*

---

## 3. The Vandermonde replacement (exact, over $\mathbb F_p$)

Specialize $q=g$ for a number $g\in\mathbb F_p$ instead of a root of unity. Everything
that broke in floating point becomes trivial:

* **No cancellation, no overflow.** $J_K(n)|_{q=g}$ is computed by the same
  $C$‑recurrence, but in exact modular arithmetic — the alternating sum is exact and there
  is no magnitude to overflow.
* **Clean nullspace.** The per‑point kernel is exactly $1$‑dimensional; the $M$‑degree and
  Newton polygon fall out of exact rank computations (this is the cheap *filter* step).
* **Inverse transform = Vandermonde solve.** With points $g_1,\dots,g_K$ and values
  $u(g_i)$, recover $u(q)=\sum_e c_e q^e$ by solving $V c = u$, $V_{i,e}=g_i^{\,e}$ — the
  exact analogue of the inverse FFT. Use $K>$ (Laurent span) points; over‑determination
  makes it robust.

### Practical details that matter

* **Full‑order points.** Draw $g=g_0^{\,m}$ with $m$ coprime to $p-1$ ($g_0$ a generator),
  so every point has order $p-1$. Otherwise $\sigma_k(n)|_g$ can hit $0$ (a collision
  $g^n+g^{-n}=g^j+g^{-j}$), dividing by zero.
* **Scale normalization.** Each per‑point kernel is defined only up to a scalar. Divide by
  the value at a **monomial corner cell** $u_{\mathrm{ref}}$ (a Newton‑polygon vertex with
  a single $q$‑power) — the ratios $u_{a,b}/u_{\mathrm{ref}}$ are then genuine Laurent
  polynomials (not rational functions), consistent across all points, and interpolatable.
* **Lifting the coefficients — the crux for large operators.** The interpolated
  coefficients are elements of $\mathbb F_p$; turn them back into integers/rationals:
  * **symmetric lift** if $|c|<\sqrt{p/2}$ (small operators, e.g. $5_2$: coeffs $\sim1$–$10$);
  * **rational reconstruction** if the normalization introduced a denominator
    (ref coefficient $c_{\mathrm{ref}}\ne\pm1$): recover $a/b\bmod p$;
  * **CRT over several primes** when the coefficients are genuinely huge. A single
    $2^{31}$ prime reconstructs $|c|<3\times10^4$; a $2^{61}$ prime, $|c|<10^9$; if even
    that fails, combine $k$ primes to a modulus $M=\prod p_i$ and reconstruct up to
    $\sqrt{M/2}$. **$6_2$'s coefficients exceed $10^9$**, so it needs CRT — which the FFT
    could never reach, since doubles cap out near $10^{15}$ *with* clean conditioning,
    which we don't have.

---

## 4. Recipe

```
# --- filter (cheap, exact F_p): shape ---
pick prime p, generator g0
compute j(n) = J_K(n)|_{q=g}  for one g of full order   # via C-recurrence, exact
find smallest M-degree D with a nonzero kernel          # clean rank jump = Q-degree
read nonzero (a,b) cells of the null vector             # Newton-polygon support
choose ref = a monomial corner cell

# --- recover coefficients (Vandermonde) ---
for each of K points g_i (full order):
    j_i(n) = J_K(n)|_{q=g_i}
    v_i = nullspace of [ g_i^{na} j_i(n+b) ] over support cells   # exact F_p
    normalize v_i /= v_i[ref]                                     # ratios u/u_ref
for each cell:
    solve Vandermonde  V c = { v_i[cell] }  for the Laurent poly u_cell/u_ref
    lift c to integers:  symmetric lift  ->  rational reconstruction  ->  CRT
clear the common denominator  ->  primitive integer operator
validate: exact annihilation of cached J  (and it must be NONZERO — a zero
          operator annihilates trivially; check term count before trusting/persisting)
```

---

## 5. Summary

The FFT and the Vandermonde solve are the same evaluate–solve–interpolate algorithm; the
FFT is the fast special case over roots of unity. For the colored Jones the FFT is
defeated by the quadratic $q$‑degree (cancellation near $|q|=1$, overflow away from it) and
by coefficients too large for double precision. Replacing the roots of unity with
finite‑field points and the inverse FFT with an exact Vandermonde solve removes every one
of those problems — no conditioning, no overflow, no rounding — and the only remaining
work is an integer‑lifting step (symmetric lift → rational reconstruction → CRT) whose cost
scales gracefully with the coefficient size.

**Guard rail:** a zero operator passes annihilation vacuously — always check the
reconstructed operator is nonzero (right term count) before believing or persisting it.
