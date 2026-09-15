# Reconstructing the quantum A‑polynomial $\hat A_K$ from the classical $A_K$

This document describes the **AJ‑reconstruction procedure**: a method that takes a
knot's *classical* A‑polynomial $A_K(M,L)$ (which is tabulated, e.g. in the Culler
database) plus a modest number of colored‑Jones values $J_K(n)$, and produces the
*quantum* A‑polynomial $\hat A_K$ — the $q$‑difference operator that annihilates the
colored Jones function.

It was validated end‑to‑end on **5₂** (a knot whose $\hat A$ we did **not** previously
have): the reconstructed operator annihilates $J_{5_2}$, satisfies AJ, and correctly
*predicts* new colored‑Jones values (matching Levitt to the term).

---

## 1. Background

The **AJ conjecture** relates the quantum and classical A‑polynomials. Writing the
quantum operator as $\hat A_K \in K[\,q^n\,]\langle E\rangle$ with $E$ the shift
$n \mapsto n+1$ and $K = \mathbb Q(q)$, its classical limit factors as

$$
\hat A_K\big|_{q=1}\;(\,q^n \to M^2,\; q^n E \to L\,)\;=\;
\mathrm{content}(M^2)\,\cdot\,(L-1)\,\cdot\,A_K(M,L).
$$

* the $(L-1)$ comes from the **abelian** branch of $\pi_1$;
* $A_K$ is the **nonabelian** (geometric) classical A‑polynomial;
* $\mathrm{content}(M^2)$ is an extra factor in $M$ only that the classical $A_K$ does
  **not** determine. On the knots computed so far it has come out cyclotomic,
  $(M^2-1)^a(M^2+1)^b$ — but that is an **observation on a handful of small knots, not a
  theorem**. (Heuristically the quantum integers $[n]$ and the $\sigma_k$ normalizations
  shed factors that degenerate to $(M^2-1)$‑type terms at $q=1$; nothing forbids
  $\Phi_3(M^2)=M^4{+}M^2{+}1$, $\Phi_4(M^2)=M^4{+}1$, or a non‑cyclotomic factor at a
  larger knot.) The solver leaves the content a **free** polynomial and factors the
  result — it does not assume the shape.

This is exactly what makes the reconstruction non‑trivial: $A_K$ pins almost all of
$\hat A_K$, but not the content. We recover the content (and the full $q$‑deformation)
from a few honest colored‑Jones values.

### Key degree bookkeeping

| quantity | value |
|---|---|
| **order** of $\hat A_K$ (top power of $E$) | $1 + \deg_L A_K^{\,\mathrm{nonab}}$ |
| **$Q$‑degree** of $\hat A_K$ (top power of $q^n$) | $\deg_{M^2} A_K \;+\; \deg \mathrm{content}$ |

So $A_K$ fixes the order exactly and the $Q$‑degree *up to the content degree*. The
content degree is the one integer we discover numerically.

---

## 2. The ansatz

Look for integer‑coefficient Laurent polynomials $u_{a,b}(q)$ such that

$$
\sum_{a,b} u_{a,b}(q)\, q^{\,n a}\, J_K(n+b) \;=\; 0 \qquad\text{for all } n,
$$

which is $\hat A_K=\sum_{a,b}u_{a,b}(q)\,(q^n)^a E^b$ annihilating $J$. Concretely we
expand each $u_{a,b}(q)=\sum_e u_{a,b,e}\,q^e$ and solve for the **integer** unknowns
$u_{a,b,e}$. Three structural facts make this tractable:

1. **The order $b$ runs $0..\,\mathrm{order}$** — fixed by $A_K$.
2. **The $Q$‑power $a$ runs $0..\,Q\text{-degree}$** — fixed by $A_K$ once we know the
   content degree (found in step 4).
3. **The $q$‑band is narrow and centered.** For each cell $(a,b)$ the exponents $e$
   that occur cluster in a short two‑sided window centered near $2a$. We fit inside a
   generous band $e\in[2a-W,\,2a+W]$ and let the solve discover the true support.

**The classical coefficients are information, not just a check.** Specializing the
ansatz at $q=1$ gives $\hat A_K|_{q=1}=\sum_{a,b}u_{a,b}(1)\,M^{2a}L^b$, which must equal
the classical limit $\mathrm{content}(M^2)\,(L-1)\,A_K(M,L)$. So **every cell's constant
term is pinned**:

$$u_{a,b}(1)\;=\;\big[L^bM^{2a}\big]\,\Big(\mathrm{content}(M^2)\,(L-1)\,A_K\Big).$$

Each of these is a genuine linear constraint on the unknowns — it says
$\sum_e u_{a,b,e}=$ that coefficient — and feeding them to the solver **alongside** the
annihilation rows is the whole point of using $A_K$. $A_K$ fixes the $q=1$ slice; the
$J$ data then only has to pin the $q$‑*deformation* around it. That is why a handful of
colored‑Jones values is enough.

**Ghosts / phantoms** are exactly the cells whose pinned value is **0** — the classical
limit has no $L^bM^{2a}$ term — yet $u_{a,b}(q)\neq0$ (a purely quantum term that
vanishes at $q=1$). **Non‑ghost** cells satisfy $u_{a,b}(1)=$ the corresponding nonzero
coefficient. Because $\mathrm{content}$ is co‑determined, in practice the equivalent
constraint is imposed structurally: the $q=1$ slice must be **divisible by $(L-1)A_K$**
with a quotient (the content) depending on $M$ only. That $M$‑only divisibility is the
AJ *form* and is conjectural; the **shape** of the quotient is left free, not assumed.

---

## 3. Why evaluate / why exact arithmetic

The annihilation condition is one polynomial identity in $q$ per window. Turning it
into scalar equations can be done two ways:

* **Coefficient extraction (exact).** Treat each power of $q$ separately. Over a finite
  field $\mathbb F_p$ this gives an *exact* linear system — no conditioning issues,
  clean integer kernel dimensions. **This is the robust workhorse.**
* **Evaluation / FFT (numeric).** Plug in values of $q$ and solve numerically. Tempting
  because the unknowns are integers (so FFT + rounding recovers them), but it has a
  sharp pitfall ↓.

### The roots‑of‑unity trap (and how to avoid it)

The content factor $(M^2-1)^a(M^2+1)^b=\prod\Phi_d(q^n)$ **vanishes at roots of unity**.
Evaluating $q$ on the unit circle therefore lands on the content's zeros, the
annihilation rows become degenerate, and the smallest singular value **floors out
around $10^{-10}$** instead of dropping to machine zero — so you cannot cleanly tell a
true annihilator from an under‑determined system.

Fixes, in order of reliability:

1. **Exact $\mathbb F_p$** (coefficient extraction): no conditioning at all. Preferred.
2. **Column‑normalize** the numeric matrix before SVD — removes most of the
   degenerate‑row domination; even $r=1$ then separates annihilator ($\sim10^{-16}$)
   from non‑annihilator ($\sim10^{-9}$).
3. **Move the FFT circle off the unit circle**, $q=r\,\omega$ with $r\approx1$. This
   *literally* steps off the cyclotomic zeros. **But do not overshoot:** with $r$ too
   far from 1 (e.g. $0.9$ or $1.1$) the $r^e$ dynamic range makes whole columns vanish
   and **fakes** a kernel where there is none. The usable window is $r\in[0.95,1.05]$,
   and $r\approx0.97$ was the sweet spot on 5₂.

The reconstruction scripts use **exact $\mathbb F_p$** for the determination/extraction
and keep the FFT only as a fast cross‑check.

> **Under‑sampling trap (worse than the conditioning one).** Evaluating at $M$ points
> tests the annihilation identity *only at those $M$ points*. If the residual $q$‑span
> exceeds $M$, a degree‑$(>\!M)$ polynomial can vanish at all $M$ sample points while
> being nonzero — so the SVD reports a **huge spurious nullspace** of operators that hit
> the samples by coincidence, not true annihilators. Symptom: a kernel appears at a
> *narrower* box than exact arithmetic allows, with nullspace dimension far larger than
> any $q$‑shift module (e.g. ~482 on a 4725‑column 6₂ system at $M=384$, residual span
> ~1100). **Rule:** $M$ must exceed the residual $q$‑span ($\sim a_{\max}\!\cdot\!N_{\max}
> + \deg J$), which for higher knots is thousands — making the FFT matrix taller than the
> exact one and erasing its speed advantage. For order/$Q$‑degree determination, trust
> **exact $\mathbb F_p$**; a small‑$M$ FFT "yield" is not evidence.

---

## 4. The procedure, step by step

Given a knot $K$ with classical $A_K(M,L)$ and cached colored‑Jones values
$J_K(1),J_K(2),\dots$ (in **one consistent convention** — see §6):

**Step 0 — order and starting $Q$‑degree.**
`order = 1 + deg_L(A_K_nonabelian)`. The minimum possible $Q$‑degree is
$\deg_{M^2}A_K$; the true one is that plus the (unknown) content degree.

**Step 1 — assemble $J$ data.**
Use cached $J_K(1..N)$ directly, or — if too few are cached — extend cheaply via a
stored **$C(k)$ recurrence**: $C_K(k)$ from a triangular solve, push it out with its
recurrence, then $J_K(n)=\sum_{k<n}C_K(k)\,\sigma_k(n)$. This is the
"beats‑Levitt" engine and needs **no** Levitt calls. Pick $N$ so that
$N-\text{order}$ (the number of windows) comfortably over‑determines the box.

**Step 2 — build the annihilation matrix (exact $\mathbb F_p$).**
For a trial $a_{\max}$, columns are all cells $(a,b,e)$ with $b\in[0,\text{order}]$,
$a\in[0,a_{\max}]$, $e\in[2a-W,2a+W]$. Each window $k$ contributes one row per power of
$q$: the entry in column $(a,b,e)$ is the coefficient of $q^{\,p}$ in
$q^{\,e+ak}J_K(k+1+b)$. Reduce mod a prime $p$.

> **Use the $A_K$ coefficients too (§2) — implemented.** The annihilation rows alone do
> not exploit that $A_K$ already pins the $q=1$ slice. We adjoin the content as genuine
> unknowns $G(Q)=\sum_{c=0}^{d}g_cQ^c$ ($Q=M^2$, $d=Q\text{-degree}-\deg_QA_K$) and one
> **constraint row per cell**
> $$\sum_e u_{a,b,e}\;-\;\sum_{c} g_c\,B_{a-c,\,b}\;=\;0,\qquad
>   B_{i,b}=\big[Q^iL^b\big]\big((L-1)A_K\big),$$
> so the $q=1$ slice is forced to equal $G\cdot(L-1)A_K$ for *some* content $G$. Ghost
> cells (those with $u_{a,b}(1)=0$) and non‑ghost cells ($u_{a,b}(1)=$ the corresponding
> coefficient) drop out of the same system; **the content $G$ is co‑determined**, read
> straight off the $g_c$ rather than recovered by post‑hoc division; and the **correct
> Sage/Culler mirror is auto‑detected** as the variant of $A_K$ whose augmented system
> has a 1‑dimensional kernel (wrong mirror ⇒ kernel $0$). This is strictly more
> information than annihilation alone — it removes unknowns and lets *fewer* $J$ values
> determine the operator, the lever for pushing to higher‑order, $J$‑scarce knots. See
> `recon62b.py`.

**Step 3 — find the $Q$‑degree by an exact kernel jump.**
Compute $\dim\ker$ (= #cols $-$ rank) for increasing $a_{\max}$. While
$a_{\max}<Q\text{-degree}$ the exact kernel is **0**; at $a_{\max}=Q\text{-degree}$ it
**jumps** to the dimension of the $q$‑shift module. That first nonzero $a_{\max}$ **is**
the $Q$‑degree (hence the content degree $=Q\text{-degree}-\deg_{M^2}A_K$). The jump is
crisp in exact arithmetic; it is *not* crisp on the unit circle (that was the trap).

**Step 4 — narrow the module to dimension 1.**
At $a_{\max}=Q\text{-degree}$ the kernel has dimension $D>1$ — these are the $q$‑shifts
$q^{j}\hat A_K$ of a single primitive operator. Read the per‑cell exponent envelope
$[\,\mathrm{lo}_{a,b},\mathrm{hi}_{a,b}\,]$ from the kernel basis, then re‑solve on the
**tightened** band $e\in[\mathrm{lo}_{a,b},\,\mathrm{hi}_{a,b}-(D-1)]$. That kills the
shift freedom and leaves a **1‑dimensional** kernel.

**Step 5 — clear to a primitive integer operator.**
Take the 1‑D kernel vector over $\mathbb Q$, multiply by the lcm of denominators,
divide by the gcd of numerators. The result is the integer coefficient set
$\{u_{a,b,e}\}$. Assemble $\hat A_K=\sum_b\big(\sum_{a,e}u_{a,b,e}\,q^e\,(q^n)^a\big)E^b$
as an `ore_algebra` operator.

**Step 6 — validate (three independent checks).**
1. **Annihilation (exact):** $\sum_b p_b(q^k)\,J_K(k{+}1{+}b)=0$ for every available
   window — over $\mathbb Q$, not mod $p$. This is the user's core criterion.
2. **AJ / content:** specialize $q=1$, $q^n\to M^2$, $q^nE\to L$ to get
   $\hat A_K|_{q=1}$, divide by $(L-1)A_K$, and confirm the quotient is the cyclotomic
   $(M^2-1)^a(M^2+1)^b$. (Try the mirror variants of $A_K$ — see §6.)
3. **Prediction:** solve the recurrence for $J_K(N{+}1)$ from $J_K(N{-}\text{order}{+}1..N)$
   and check it against a *fresh* Levitt computation. The strongest smoking gun — it
   shows the operator generalizes beyond the data it was fit on.

**Step 7 — persist.**
`db.put_recurrence(name, 'A', str(T), signature=…, ord_shift=order, deg_var=Qdeg,
n_values_used=N)`. It round‑trips through `op_from_str_N` and is picked up by
`sanity.check_T_annihilates_J`.

---

## 5. Results so far

| knot | order | $Q$‑deg | content (factored, *observed*) | how obtained |
|---|---|---|---|---|
| 3₁ | 2 | 6 | $(M^2{-}1)^2(M^2{+}1)$ | guessed from long $J$ |
| 4₁ | 3 | 8 | $(M^2{-}1)^2(M^2{+}1)^2$ | guessed from long $J$ |
| 5₁ | 2 | 8 | $(M^2{-}1)^2(M^2{+}1)$ | guessed from long $J$ |
| **5₂** | **4** | **13** | $(M^2{-}1)^3(M^2{+}1)^3$ | **reconstructed from $A_{5_2}$** |
| 6₂ | 6 | *(running)* | *(running — a real test of the pattern)* | reconstructed from $A_{6_2}$ |

On every knot computed **so far** the content factored as $(M^2-1)^a(M^2+1)^b$ — but
this is an empirical pattern over a few small knots, **not** a theorem, and the solver
does not assume it (the content is a free polynomial, factored after the fact). 5₂ was the
first produced purely by this reconstruction route (16 colored‑Jones values + Culler
$A_{5_2}$), persisted as `K5_2 / A` (order 4, $Q$‑deg 13, 324 terms). It predicted
$J_{5_2}(17)$ — a 651‑term Laurent polynomial — in **1.6 ms**, matching Levitt's
~2.5‑minute computation exactly.

---

## 6. Conventions and gotchas

* **Operator indexing.** `ore_algebra.guess` treats its input as 0‑indexed, so the
  stored operators use $q^n=q^k$ with $k=0\leftrightarrow J(1)$. Annihilation checks
  evaluate at $q^k$ (`k=0,1,…`), **not** $q^N$. (See `habiro_lab/sanity.py`.)
* **Mirror: Sage $J$ vs Culler $A$.** Sage's `colored_jones` and Culler's
  A‑polynomial differ by a mirror. In practice the $q=1$ content comes out clean only
  after replacing $A_K\to A_K$ with $L\to1/L$ (equivalently $M\to1/M$), i.e. dividing by
  $(L-1)\cdot L^{\deg_L A}A_K(M,1/L)$. Always test the mirror variants. Likewise, when
  fitting against **Levitt** values, mirror them ($q\to1/q$) into the cached Sage
  convention first.
* **Two‑sided $q$‑band.** 2‑bridge / twist knots (5₂, 6₂, …) need *negative* $q$‑powers
  in the coefficients, so the band must be two‑sided $[2a-W,2a+W]$, not $e\ge0$.
* **Over‑determine.** Keep #windows $\times$ (rows/window) safely above #unknowns; in
  exact $\mathbb F_p$ this guarantees no spurious kernel, so the first nonzero
  $a_{\max}$ is the genuine $Q$‑degree.
* **Data wall (8₅).** Order 9 with only 13 cached $J$ gives 4 windows — far too few —
  and neither Levitt nor the $C$‑extension can reach more $N$ (the $C(14)$ intermediate
  OOMs past 8 GB). This is why 8₅ stays out of reach.

---

## 6b. When the box method stalls: evaluate at a number

The §4 box method needs the $Q$-degree (the $M$-power extent) **and** a per-cell $q$-band
(tilt) up front. For knots with a large content $M$-factor — no a-priori bound on
$\deg_M\hat A$ — both are unknown and the brute-force search over (order, $Q$-degree,
band-center, band-width) becomes a losing race (huge exact ranks, 50 min each), with the
band fundamentally circular (it depends on the very operator you're solving for).

**The escape: specialize $q=g$ for a number $g\in\mathbb F_p$ (high multiplicative order).**

* $J_K(n)|_{q=g}$ becomes a plain **number sequence** $j(n)\in\mathbb F_p$, computable to
  *any* length via the $C$-recurrence evaluated at $q=g$ — pure arithmetic, **no
  polynomial blow-up, no OOM**. (Seed $C(k)|_g$ by a triangular solve from the cached
  $J|_g$, then iterate the order-5 $C$-rec; build $j(n)=\sum_k C(k)|_g\,\sigma_k(n)|_g$.)
* For fixed $g$ the annihilation $\sum_b P_b(g^n)\,j(n{+}b)=0$ has **no $q$-band** — the
  coefficients are numbers — and the nullspace appears **exactly at the true $M$-degree**.
  So the $Q$-degree is a clean rank-jump (0 until $D=Q_{\deg}$, then dim 1), found in
  *seconds* with no band guess. The nonzero $(M\text{-power},\text{shift})$ cells of the
  null vector hand you the operator's Newton polygon for free.
* Recover the actual coefficients $u_{i,j}(q)$ by solving at **many** $g$, normalizing each
  null vector by a corner cell (a monomial, so ratios stay Laurent — not rational), and
  **interpolating** each cell's Laurent polynomial from its values; symmetric-lift mod $p$
  to integers (one big prime suffices if $|{\rm coeff}|<\sqrt{p/2}$; else CRT).

This dodges all three walls at once — the band (gone), the OOM (numbers, not polynomials),
and creative telescoping (which is hopeless in Sage even for 5₂). It's the right tool
whenever the $M$-breadth is large/unknown.

**6₂ result:** order 6, **$Q$-degree 31** (content degree $31-15=16$ — a large $M$-muddle).
The box runs all failed because they topped out at $a_{\max}=30$, one below 31, with wrong
bands on top. Scripts: `eval62.py` ($Q$-degree search), `eval62b.py` (Newton polygon),
`eval62c.py` (multi-$g$ interpolation → operator).

## 7. Code map

| file | role |
|---|---|
| `/tmp/recon62b.py` | **canonical driver** — build‑once + bisect $Q$‑degree, narrow, **constraint‑augmented** solve (content unknowns + per‑cell $q{=}1$ rows, mirror auto‑detect), validate, persist |
| `/tmp/recon62.py` | earlier annihilation‑only driver (no $q{=}1$ constraints; post‑hoc content) |
| `/tmp/extract52.py`, `/tmp/persist52.py` | the 5₂ extraction + persistence (worked example) |
| `/tmp/fft52r.py` | the off‑circle / column‑normalized FFT conditioning study |
| `/tmp/predict17.py` | recurrence‑predicts‑$J(17)$ smoking‑gun check |
| `habiro_lab/db.py` | `put_recurrence` / `get_recurrence` / `load_values` (table `knot_recurrences`, kinds `A`/`C`) |
| `habiro_lab/_serialize.py` | `op_from_str_N` round‑trip for stored operators |
| `habiro_lab/sanity.py` | `check_T_annihilates_J`, `check_AJ`, $q=1$ specialization |
| `~/Projects/apoly/apoly_db/apoly.db` | Culler classical A‑polynomials, table `culler_polynomials_rolfsen`, names like `5_2` |
