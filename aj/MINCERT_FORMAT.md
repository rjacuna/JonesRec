# Minimality certificates for Ahat (`out/mincert/<knot>_g<g>.json`, format `mincert/1`)

Written by `aj/mincert.py` (the generator). This file says what a certificate claims and how to re-check every claim,
precisely enough to write an independent checker from it alone. A checker needs the certificate, the stored q-operator
Ahat of the knot (`OpStore().best(knot, 'A')`, a dict `{(b, j, e): c}`: the term c q^e x^j Q^b, x = q^N) and the honest
coloured Jones values J(1..NJ) (`qholo.load_J(knot)`: J(N) a Laurent polynomial `{e: c}` in q). Nothing else is
trusted: every number below is either re-derived from these inputs or checked by exact arithmetic.

## 1. What is proved

Ahat has order r. If Ahat were not the minimal annihilator of J over Q(q, x), a right factor A_min of order m < r
would kill J, m would be *admissible* (q -> 1, section 3), and at q = g its specialisation A_g would be a right factor
of Ahat_g of exact order m that kills J_g (this needs lc and tc of Ahat nonzero at q = g; GK = Garoufalidis-Koutschan,
AGT 13 (2013), and the docstring of `aj/certify_minimal.py`). The certificate excludes every admissible m by one
record in `orders`. With no open orders, `status` reports minimality conditional on
all-index annihilation and actual sequence-value bindings. Legacy `MINIMAL (certified at q=g)`
labels have the same unverified premises; the label itself proves nothing.

The one input the checker cannot re-verify from finitely many values is that Ahat annihilates J for *every* N (the
explicitly supplied premise); the checker verifies only the honest range
(`common.Ahat_g_kills_J_g`). This finite check does not verify the all-index premise.
Actual-value bindings are also supplied separately. A `--orders` debugging subset
reports partial exclusions, never full minimality; empty, duplicate and non-admissible
selections are rejected. In checker JSON, `ok` requires complete admissible-order
coverage, `checked_orders_ok` describes the requested checks, and
`annihilation_verified` is false. Exit status zero for a debug subset means only
that its requested checks passed.

## 2. Conventions

* **Integers** are JSON integers of arbitrary size (a parser must not round them). **Rationals** are strings `"a"` or
  `"a/b"` in lowest terms, b > 0.
* **Z[x] polynomial**: list of integers, index i = coefficient of x^i (low to high); the zero polynomial is `[]`.
  **Q[x] polynomial**: the same with rational strings. **F_p[x] polynomial**: integers in [0, p), low to high.
* **Operator**: a list `[p_0, ..., p_n]` of polynomials, meaning P = sum_i p_i(x) E^i in Q(x)[E; sigma],
  E x = g x E, sigma(f)(x) = f(g x); ord P = n, p_n != 0. It acts on sequences by (P s)(k) = sum_i p_i(g^k) s(k+i).
* **J_g**: J_g[k] = J(k+1) evaluated at q = g (an exact rational), k = 0..NJ-1; so x = g^k at index k.
  `sha256_J_g` is the SHA-256 (hex) of the UTF-8 string `"\n".join(str(J_g[k]))`, str as in the rational convention.
* **Ahat_g**: a_b(x) = sum over the store terms (b, j, e): c * g^(e - emin) * x^j, emin = min e over all terms; then made
  primitive: multiplied by the lcm of the coefficient denominators, divided by the gcd of all integer coefficients,
  signed so that the leading coefficient of a_r is positive. `Ahat_g_scale` = s with (raw a_b) = s * (primitive a_b).
* **k-subsets** of {0..n-1} are in lexicographic order (Python `itertools.combinations(range(n), k)`).
* **Row companion** of P: C[j, j+1] = 1 (j < n-1), C[n-1, j] = -p_j/p_n. **Delta-scaled column companion**:
  C0(z)[j+1, j] = p_n(z) (j < n-1), C0(z)[i, n-1] = -p_i(z) (i < n), all other entries 0 (over F_p).
* **Phi0(x0)** (p prime, d = ord_p(g)) = C0(x0) C0(g x0) ... C0(g^(d-1) x0), the product taken in this order, over F_p.
  (The product of *row* companions in the order C(x0) C(g x0) ... is a different matrix and must not be used.)
* **Pattern** of a monic f in F_p[t]: the sorted list of degrees of its monic irreducible factors, with multiplicity.
  Subset sums are over this multiset.
* `seconds`, `created`, `R_source`, `notes`, `verdict`, `equation_checked` are informational.

## 3. `eps` (the q -> 1 step; GK Lemma 4.2, Prop. 4.3)

For each (b, j): p_bj(q) = sum over the store terms (b, j, e) of c q^(e - emin). v(f) = the (q-1)-adic valuation.
`valuations_per_b`[b] = min_j v(p_bj) (null if no term), `vmin` = min over b, `horizontal` iff
valuations_per_b[0] = valuations_per_b[r] = vmin. With jmin = min j over all terms,

    eps(M, L) = sum_(b, j) (p_bj / (q-1)^vmin)(1) * M^(j - jmin) * L^b.

`eps_terms_M_L_c` lists eps as triples [a, b, c] meaning c M^a L^b. `factors` lists its factorisation over Q
(`terms_M_L_c`, `multiplicity`, `L_degree`, `M_degree`), `unit` the constant. Check: eps = unit * prod f^mult, each f
irreducible over Q. `admissible_orders` = the subset sums < r of the L-degrees (with multiplicity) of the factors of
positive L-degree if `horizontal`, else 0..r-1. `orders` must have a key for every admissible order.

## 4. `common`

| field | check |
|---|---|
| `g`, `order` | r = ord Ahat |
| `Ahat_g`, `Ahat_g_scale` | equal the derivation of section 2 from the store |
| `lc_nonzero`, `tc_nonzero` | a_r != 0, a_0 != 0 (as polynomials): Ahat's lc and tc do not vanish at q = g |
| `J.sha256_J_g`, `J.honest` | J_g recomputed from the store has this hash and length |
| `Ahat_g_kills_J_g` | (Ahat_g J_g)(k) = 0 for k = 0..NJ-1-r |
| `order0` | `last_tc_power_root` = max{k >= 0 : a_0(g^k) = 0} (null if none); `window_start` = that + 1 (0 if null); `nonzero_index` >= window_start and J_g[nonzero_index] != 0 |
| `cofactor.R`, `.X.c0`, `.X.c1`, `.X.L` | Z[x] polynomials with, for i = 0..r (r_(-1) = r_r = 0), **L(x) a_i(x) = c1(x) r_(i-1)(g x) + c0(x) r_i(x)**; ord R = r - 1, c1 != 0, and L != 0, c0 != 0 (with L = 0 the identity says nothing; with c0 = 0 the window argument fails) |
| `cofactor.window_start` | 1 + max{k >= 0 : c0(g^k) = 0} (0 if none) |
| `cofactor.RJ_nonzero_index`, `.RJ_value` | v = R J_g; index >= window_start, v[index] = RJ_value != 0 |

Meaning of the last three: L Ahat_g = (c1 E + c0) R as operators with polynomial coefficients, so v = R J_g satisfies
c1(g^k) v(k+1) + c0(g^k) v(k) = 0 for every k; a zero tail of v would run back to zero at every k >= window_start, so
v is not eventually zero. `cofactor.ok` false (or absent) means R is not available: the cofactor route may not be used.

## 5. `orders[m]`

Every record has `route` (null = open) and, except `order0`, `operator` ("R" or "Ahat_g") and `k`:
* operator "R" requires m >= 2, k = m - 1 and a valid `common.cofactor` (**cofactor route**, GK Thm 4.8: if A_g of
  order m right-divides Ahat_g and kills J_g, then because Ahat_g = X R and R J_g != 0, gcrd(A_g, R) is a right factor
  of R of order m - 1). P = R.
* operator "Ahat_g" requires k = m. P = Ahat_g.

Each route below proves: **P has no right factor of exact order k over Q(x)** (for `system` with a `resolved` class:
none except one that does not kill J_g).

### 5.1 `route: "order0"` (m = 0)
`common.order0.excluded` must be true: an order-0 annihilator would make J_g eventually zero, and Ahat_g J_g = 0 runs
a zero tail back to every index >= window_start.

### 5.2 `route: "dcurv"`
Fields `p, d, x0, charpoly_low_to_high, factor_degrees, subset_sums, hypotheses`. Check: p prime; p !| g;
d = ord_p(g); p !| content(P) (gcd of all integer coefficients); p_n != 0 mod p; charpoly(Phi0(x0)) over F_p
(monic, low to high) equals `charpoly_low_to_high`; its pattern equals `factor_degrees`; **k is not a subset sum**.
Proof sketch: an order-k right factor reduces (Gauss valuation, p !| g, lc survives) to an order-k right factor of
P mod p; its quotient module is E^d-stable (E^d central) and gives a monic degree-k divisor of the charpoly of E^d over
F_p(x^d), which specialises at x0 (Phi0 is the Delta-scaled matrix of E^d; monic factors stay integral over F_p[x]).

### 5.3 `route: "squeeze"`
`char0` (the bound, characteristic 0) and `modp` (the unique factor mod p).

**Exponents.** `roots0` / `rootsoo`: lists `{gamma, factor, mult}`. At 0: the points (b, ord_0 p_b) for p_b != 0,
their lower convex hull; for each edge from b0 to b1 with slope s, gamma = -s (must be an integer) and
chi(T) = sum over the points on the edge of (lowest coefficient of p_b) * g^(gamma * b(b-1)/2) * T^(b - b0);
factor chi over Q into monic irreducibles `factor` (Q[x] list) with multiplicity `mult`. At oo: the same with the
points (b, deg p_b), the upper hull, and leading coefficients. Compare as multisets.
A **degree-k choice** S is t_f in [0, mult_f] per entry with sum t_f deg f = k; its slopes are gamma repeated
t_f deg f times; phi(S) = prod ((-1)^deg f f(0))^(t_f) * g^tau, tau = sum_i i * gamma_(i) with the slopes sorted
**decreasing** at 0 and **increasing** at oo; gamma(S) = sum of the slopes.

**Bound.** `e0_range` = [min, max] of gamma(S) over the choices at 0. With p_n' = p_n / x^val, p_0' = p_0 / x^val,
rev = the reversed polynomial:

    deg num c_G <= max(e0max, 0) + (deg p_0 - val p_0) + log_g Phi,
    Phi = (max_S |phi_oo(S)| / min_S |phi_0(S)|) * (||rev p_n'||_2 / |lc rev p_n'|) * (||p_0'||_2 / |lc p_0'|)

for every right factor G of order k, c_G = (-1)^k g_0/g_k (B's argument, E.md section 2.1: Lambda^k system,
product formula over q-orbits, Landau's M(f) <= ||f||_2). `exact` holds the rationals `phi0_abs_min`,
`phioo_abs_max`, `norm2_sq_rev_pn`, `rev_pn_lead`, `norm2_sq_p0`, `p0_lead` and `Phi_sq` = Phi^2.
`bound_deg_num_cG` (float, an upper bound from 200-bit interval arithmetic) and `L_upper`, `S_lc_upper`, `S_tc_upper`
are informational. **Exact check**: with N = `modp.deg_num_c0`, e = N - max(e0max, 0) - (deg p_0 - val p_0), require
e > 0 and **g^(2e) > Phi_sq**.

**modp.** Fields `p, d, hypotheses, rigid_point {x0, charpoly_low_to_high, factors, divisor_exponents}`,
`factor_c` (k entries c_0..c_(k-1), each `{num, den}` in F_p[x], coprime, den monic), `deg_num_c0`. Check:
1. p prime, p !| g, d = ord_p(g), p !| content(P), p_n != 0 mod p;
2. Delta(x0) = prod_(i<d) p_n(g^i x0) != 0 mod p;
3. chi = charpoly(Phi0(x0)) equals `charpoly_low_to_high`; factor chi = prod f_i^(e_i) over F_p (monic irreducible);
   **exactly one** exponent vector t (0 <= t_i <= e_i, sum t_i deg f_i = k) exists, and it has t_i in {0, e_i} for all i
   (the divisor is coprime to its cofactor). This makes the order-k right factor of P mod p unique: any quotient
   charpoly H over F_p(x^d) specialises to that divisor, H is coprime to chi/H, and the submodule is ker (chi/H)(E^d);
4. **exact right division**: G = E^k + sum_(i<k) c_i E^i right-divides P mod p in F_p(x)[E; x -> g x]. Compute
   E^j mod G = sum_(i<k) u_j[i] E^i by u_0 = (1, 0, ..., 0), u_(j+1)[i] = sigma(u_j[i-1]) - sigma(u_j[k-1]) c_i
   (u_j[-1] = 0, sigma(f)(x) = f(g x)); the remainder sum_(j=0..n) p_j(x) u_j must be 0;
5. deg num c_0 (lowest terms) = `deg_num_c0`, and the exact check above.
Why this excludes k: a char-0 factor, scaled to Gauss valuation 0, reduces to the unique mod-p factor; its c_0 = N/D
(lowest terms, v(N) = 0) reduces to c_0 mod p, so deg num (c_0 mod p) <= deg N <= the bound.

### 5.4 `route: "system"` (C's Theorem 7 at the tropical bounds)
Fields `bounds`, `counts {S0, Soo, growth_vectors}`, `local_data {orbits, roots0, rootsoo}`, `classes`.

**Orbits.** Factor p_0 and p_n over Q. For each monic irreducible factor f != x of multiplicity e: (can, s) with
roots(f) = beta g^s for the roots beta of can, where can is monic and 1 <= |can(0)| < g^(deg can) (iterate
f(y) -> g^(-deg) f(g y)); add e to ord_p0(s) (factor of p_0) or ord_pn(s) (of p_n) of the orbit `canonical` = can.
`window` = [a, b] = [min s, max s]; `points_j_ordp0_ordpn` = [[j, ord_p0(j), ord_pn(j)]]. Orbits are matched by
`canonical`; `D_points` refer to the list index. point_poly(can, j) = monic can(x / g^j) (roots beta g^j).
**Unimodular**: sum_j (ord_p0(j) - ord_pn(j)) = 0, and with pi = point_poly(can, a), w = b - a + 1,
N = prod_(i = w-1 .. 0) (p_n C)(g^i x) (product with the highest i on the left; p_n C is the polynomial matrix
"row companion times p_n"), every entry of N has pi-adic valuation >= sum_(i<w) ord_pi p_n(g^i x) (computable in
Q[x]/(pi^s)). `growth_range` = [0, 0] if unimodular, else [-sum_j ord_pn(j), sum_j ord_p0(j)].
**Crude divisors**: dL[a] = 0, dL[j+1] = dL[j] - ord_pn(j) (j = a..b); dR[b+1] = 0, dR[j] = dR[j+1] - ord_p0(j).
**Pole bound** at j in (a, b] for growth g_O: P_j = max(0, -max(dL[j] - g_O, dR[j])).

**Tropical bounds** of a slope multiset gammas (length k), operator order n:
`trop(gammas, at_inf)`: srt = gammas sorted decreasing (at 0) / increasing (at oo); N[0] = 0, N[i+1] = N[i] - srt[i];
at oo replace N by -N. Rows B[i] (length k): B[i][l] = 0 if l = i else +inf, for i < k; for i = k..n-1:
B[i][l] = min(B[i-1][l-1] (+inf if l = 0), B[i-1][k-1] + N[l] - N[k]). best = min over k-subsets J of rows of the
minimum over bijections J -> {0..k-1} of the sum of B entries (an assignment problem; +inf dominates).
**mu** = -best at 0 (a bound on the pole order at 0 of the Pluecker vector), **delta** = -best at oo (a bound on its
degree).

**Classes.** For every growth vector (one g_O per orbit in its range, orbits in list order) and every degree-k choice
S0 at 0 (`S0_multiplicities`: t per entry of roots0): gamma0 = gamma(S0), phi0 = phi(S0) (`phi0`, exact),
`mu_tropical` = mu(slopes of S0), D = prod_O prod_j point_poly(can_O, j)^(P_j) (`D_points_orbit_j_P` lists the
[orbit index, j, P_j] with P_j > 0, `degD` = deg D), rho_O = lc(pi_O) / pi_O(0) with pi_O = point_poly(can_O, a_O).
A choice S_oo at oo is **compatible** iff (F) gamma(S_oo) = gamma0 + sum_O g_O deg can_O, (Q)
phi(S_oo) / (phi0 prod rho_O^(g_O)) = g^t with t in Z, and d = degD + mu + delta(S_oo) + t >= 0.
`compatible_Soo` lists them ({Soo, t, delta, d}); `d` = the largest (null if none: the class holds no factor).
The class ratio is c'' = phi0 * g^(-mu) * x^gamma0 * prod_O (pi_O(x) / pi_O(0))^(g_O). Theorem 7: a right factor of
order k in this class gives a nonzero w in Q[x]^m, m = binomial(n, k), deg w <= d, with
c''(x) D(x) w(g x) = D(g x) Lambda^k C(x) w(x). The class list must be complete: regenerate it and compare.

**Witness** (`witness {p, x0, m, rank, d}`; C's Lemmas 8, 9). Over F_p, x_j = x0 g^j,
prod_(i=0..d) (T - g^i) = sum_(j=0..d+1) e_j T^j, T_0 = I, T_(j+1) = C(x_j) T_j, s_0 = 1,
s_(j+1) = s_j / c''(x_j), and

    M = sum_(j=0..d+1) e_j s_j (D(x_j) / D(x_0)) Lambda^k T_j        (m x m, lexicographic k-subsets).

Hypotheses: ord_p(g) >= d + 2; p !| g; p divides no denominator of the coefficients of num c'', den c'' (den monic)
and D; for j <= d: p_n(x_j) != 0, num c''(x_j) != 0, den c''(x_j) != 0; D(x_j) != 0 for j <= d + 1. Then M
nonsingular (rank = m) excludes the class. The proof of Lemma 9 uses that the points x_0, ..., x_(d+1) are
distinct, so it needs x0 != 0; with x0 = 0 a checker needs a separate argument (the orbit of 0 is {0}; aj/mincert_check.py
accepts x0 = 0 by an eigenvalue argument at x = 0). (Lambda^k T may be computed from Lambda^(n-k) T^(-1) by Jacobi's identity;
the result is the same matrix.)

**excluded_by**: `"no compatible S_oo ..."` (d null), `"rank witness"` (rank = m), or `"resolved"`: only for operator
Ahat_g, when k = ord R = r - 1 (R = `common.cofactor.R`, a known right factor). Then rank = m - 1 (so the class's
solutions form a space of dimension <= 1), and `resolution.h` (Q[x]) gives w = h * v_R, where v_R is R's Pluecker
vector: v_J = det of the rows J of the n x k matrix whose row i holds the coefficients of E^i mod R (rows 0..k-1 the
identity, row_(i+1)[l] = sigma(row_i[l-1]) - sigma(row_i[k-1]) r_l / r_k). Check: every w_J is a polynomial of
degree <= d and c'' D sigma(w) = sigma(D) Lambda^k C w exactly. Then the class holds R only, and R J_g != 0
(`common.cofactor`): R is not A_g.

### 5.5 `route: null`
Open: `notes` says why each route failed. Nothing is claimed.

## 6. Other top-level fields
`format` (`mincert/1`), `knot`, `kind` (`A`), `g`, `order`, `open_orders`, `status`, `self_check` (the generator's
own re-derivation, run on the JSON text as written: `ok`, `failures`), `options` (optional: `routes` allowed, `direct`: every
order on Ahat_g with k = m, no cofactor route; used only for cross-check files `<knot>_g<g><tag>.json`), `seconds`.
A checker should ignore `self_check` and redo everything.
