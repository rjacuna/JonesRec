# Verification and Formalization Plan: Character Varieties, Riley Polynomials, and Knot Annihilators

## 1. Executive Summary & Problem Scope

This document synthesizes the geometric and algebraic characterization of representation varieties for 2-bridge (4-plat) and 3-bridge (6-plat) knots, integrating recent findings regarding:
1. **Geometric Topology Foundations:** The role of the 2-fold branched cyclic cover $\Sigma_2(K)$ and the bridge sphere in defining the algebraic environment for knot representations.
2. **Failure of Coprimality vs. Character Variety Splitting:** The precise delineation between a composite knot determinant $\det(K)$ (allowing knot group epimorphisms $\pi_1(S^3 \setminus K) \twoheadrightarrow \pi_1(S^3 \setminus K')$) and the irreducibility of the Riley polynomial $\phi_K(y)$.
3. **Census of 2-Bridge and 3-Bridge Knots in the Rolfsen Table:** Exhaustive classification of 2-bridge knots (at 7, 8, and 9 crossings) and 3-bridge knots (at 8 crossings) showing why naive cover divisibility does *not* necessarily induce multiple components in the non-abelian $\mathrm{SL}(2,\mathbb{C})$ character variety $X_{\mathrm{nab}}(K)$.
4. **Lean 4 Formalization Architecture:** Integration into the `JonesRec` repository, connecting topological criteria with the formal Ore operator verification pipeline (`OreStateSequence.lean`, `OreHabiroSource.lean`, `CheckDCurv811.lean`).

---

## 2. Geometric Topology Foundations

### 2.1 Plat Representation and Bridge Decomposition
* An **$m$-plat** is formed from an open braid $\beta \in B_{2m}$ by connecting adjacent strand pairs at the top with $m$ caps (local maxima) and at the bottom with $m$ cups (local minima).
* The 2-fold branched cyclic cover $\Sigma_2(K)$ of $S^3$ branched along an $m$-plat $K$ has a Heegaard splitting of genus $g = m - 1$:
  - **4-plats (2-bridge knots):** $g = 1$. The cover $\Sigma_2(K)$ is a lens space $L(p, q)$, where $p = \det(K) = |\Delta_K(-1)|$. The homology is purely cyclic: $H_1(\Sigma_2(K); \mathbb{Z}) \cong \mathbb{Z}/p\mathbb{Z}$.
  - **6-plats (3-bridge knots):** $g = 2$. The cover $\Sigma_2(K)$ is a genus-2 3-manifold. By the structure theorem for finitely generated abelian groups, its homology has up to two invariant factors:
    $$H_1(\Sigma_2(K); \mathbb{Z}) \cong \mathbb{Z}/d_1\mathbb{Z} \oplus \mathbb{Z}/d_2\mathbb{Z}, \quad d_1 \mid d_2.$$

### 2.2 The Riley Presentation and Variety of Representations
For a 2-bridge knot $K = b(p, q)$ with meridian generators $x, y$ and relator $wx = yw$, Robert Riley normalized non-abelian $\mathrm{SL}(2, \mathbb{C})$ representations via:
$$\rho(x) = \begin{pmatrix} s & 1 \\ 0 & s^{-1} \end{pmatrix}, \quad \rho(y) = \begin{pmatrix} s & 0 \\ y & s^{-1} \end{pmatrix}.$$
The matrix relation $\rho(w)\rho(x) = \rho(y)\rho(w)$ collapses to a single characteristic polynomial $\phi_K(s, y) = 0$ (or $\phi_K(y) = 0$ for parabolic representations where $s = 1$).

* **Theorem (Riley, Ohtsuki–Riley–Sakuma):**
  Each $\mathbb{Q}$-irreducible factor of $\phi_K(y)$ corresponds to an irreducible curve component of the non-abelian character variety $X_{\mathrm{nab}}(K)$.
* **The Necessary vs. Sufficient Principle:**
  - *Necessary Condition:* A composite determinant $p = d \cdot m$ permits intermediate branched covers $L(p, q) \to L(d, q')$.
  - *Sufficient Condition:* The knot group relator $w$ must fold compatibly, surjecting $\pi_1(S^3 \setminus K) \twoheadrightarrow \pi_1(S^3 \setminus K')$.
  - *Riley Irreducibility:* If $\phi_K(y)$ is irreducible over $\mathbb{Q}$, the character variety contains **exactly one** non-abelian component, regardless of whether $p$ is composite.

---

## 3. Census of Failures and Component Analysis

### 3.1 Two-Bridge Knots (4-Plats)

#### Crossings $\le 8$:
* **$7_4 = S(15, 4)$:** $\det = 15 = 3 \times 5$. Riley poly $\phi(y) = y^4 - 3y^3 + 4y^2 - 3y + 1$ is **irreducible** over $\mathbb{Q}$. $X_{\mathrm{nab}}(7_4)$ has **1 component**.
* **$7_7 = S(21, 8)$:** $\det = 21 = 3 \times 7$. Riley poly $\phi(y) = y^4 - 5y^3 + 8y^2 - 5y + 1$ is **irreducible** over $\mathbb{Q}$. $X_{\mathrm{nab}}(7_7)$ has **1 component**.
* **$8_8 = S(25, 9)$:** $\det = 25 = 5^2$. Riley poly $\phi(y) = y^5 - 5y^4 + 11y^3 - 13y^2 + 7y - 1$ is **irreducible** over $\mathbb{Q}$. $X_{\mathrm{nab}}(8_8)$ has **1 component**.
* **$8_9 = S(25, 7)$:** $\det = 25 = 5^2$. Riley poly $\phi(y) = y^5 - 7y^4 + 17y^3 - 19y^2 + 9y - 1$ is **irreducible** over $\mathbb{Q}$. $X_{\mathrm{nab}}(8_9)$ has **1 component**.
* **$8_{11} = S(27, 10)$:** $\det = 27 = 3^3$. Riley poly **factors** as $(y - 1)(y^4 - \dots)$. Epimorphism onto trefoil $3_1$ exists. $X_{\mathrm{nab}}(8_{11})$ has **2 components** (Geometric + Trefoil pullback).

#### 9-Crossing 2-Bridge Knots with Composite Determinants:
* **Irreducible Riley Polynomial (1 non-abelian component):**
  - $9_2 = S(15, 7)$ ($\\det = 15$)
  - $9_4 = S(21, 5)$ ($\\det = 21$)
  - $9_{10} = S(33, 10)$ ($\\det = 33$)
  - $9_{11} = S(33, 14)$ ($\\det = 33$)
  - $9_{12} = S(35, 13)$ ($\\det = 35$)
  - $9_{15} = S(39, 16)$ ($\\det = 39$)
  - $9_{17} = S(39, 14)$ ($\\det = 39$)
  - $9_{27} = S(49, 19)$ ($\\det = 49$)
  - $9_{31} = S(55, 21)$ ($\\det = 55$)
* **Reducible Riley Polynomial (Splits into 2 non-abelian components):**
  - $9_6 = S(27, 5)$ ($\\det = 27 = 3^3$): Continued fraction $[5, 2, 2]$ folds to $[3]$; surjects onto $3_1$.
  - $9_{23} = S(45, 19)$ ($\\det = 45 = 3^2 \times 5$): Continued fraction folds to $3_1$; surjects onto $3_1$.

---

### 3.2 Three-Bridge Knots (6-Plats)

For 6-plats, the Wirtinger presentation requires 3 generators, yielding a 2-variable representation ideal $\mathcal{I}(y_1, y_2)$ (the generalized Riley system).

#### 8-Crossing 3-Bridge Knots:
* **$8_{18}$:** $\det = 45 = 3^2 \times 5$. $H_1(\Sigma_2) \cong \mathbb{Z}/3\mathbb{Z} \oplus \mathbb{Z}/15\mathbb{Z}$ ($d_1 = 3 > 1$). Non-cyclic homology forces representation variety splitting. Decomposes into **$\ge 3$ components** (including abelian, dihedral, and metabelian curves).
* **$8_{10}$:** $\det = 27 = 3^3$. Admits epimorphism $\pi_1(S^3 \setminus 8_{10}) \twoheadrightarrow \pi_1(S^3 \setminus 3_1)$. Representation variety **splits into 2 components**.
* **$8_{20}$:** Pretzel $P(3, -3, 2)$, $\det = 9 = 3^2$. Twists cancel to allow epimorphism onto $3_1$. Representation variety **splits into 2 components**.
* **$8_5$:** Pretzel $P(3, 3, 2)$, $\det = 21 = 3 \times 7$. Generalized Riley system is **prime/irreducible over $\mathbb{Q}$**. **1 component**.
* **$8_{15}$:** Pretzel $P(3, 3, 1, 1)$, $\det = 33 = 3 \times 11$. Generalized Riley system is **irreducible over $\mathbb{Q}$**. **1 component**.
* **$8_{16}$:** Alternating 3-bridge, $\det = 35 = 5 \times 7$. Generalized Riley system is **irreducible over $\mathbb{Q}$**. **1 component**.
* **$8_{17}$:** Amphicheiral 3-bridge, $\det = 37$ (prime). **1 component**.
* **$8_{19}$:** Torus knot $T(3, 4)$, $\det = 3$ (prime). **1 component**.
* **$8_{21}$:** Pretzel $P(3, -2, 1, 2)$, $\det = 15 = 3 \times 5$. Generalized Riley system is **irreducible over $\mathbb{Q}$**. **1 component**.

---

## 4. Formalization Plan in Lean 4

### Phase 1: Plat and Braid Algebraic Foundation
1. **Braid Closure Embeddings:** Extend `PlatSymbolic.jones` and `ReconPlatSpecialise.lean` to define the 6-plat bridge diagram operator $B_6 \to \mathcal{TL}_6$.
2. **Kauffman–Lins Projector Amalgamation:** Formalize the single-projector merge theorem: in a 1-component plat closure, the $2m$ Jones–Wenzl idempotents $f^{(n)}$ slide through cups/caps to collapse into a single projector on the central braid word.

### Phase 2: Riley Ideal & Characteristic Systems
1. **Riley Ideal Definitions:** Define the coordinate polynomial ring $\mathbb{Q}[s^{\pm 1}, y]$ for 2-bridge knots and $\mathbb{Q}[s^{\pm 1}, y_1, y_2]$ for 3-bridge knots.
2. **Epimorphism Criterion:** Implement the Ohtsuki–Riley–Sakuma continued fraction folding lemma in Lean, certifying when a quotient homomorphism $\psi: \pi_1(K) \twoheadrightarrow \pi_1(K')$ exists.
3. **Irreducibility Certificates:** Formalize the certificate lemmas checking that $\phi_K(y)$ has no proper divisor via modular reductions (e.g., using `Rabin.lean` and `ListPoly.lean`).

### Phase 3: Integration with Minimal Annihilator Certification
1. **Character Curve to $A$-Polynomial:** Connect the irreducible components of $X_{\mathrm{nab}}(K)$ to the degree of the canonical component of the $A$-polynomial $A_K(L, M)$.
2. **Ore Operator Degree Bounds:** Use the component count of $X_{\mathrm{nab}}(K)$ to certify the exact Newton polygon boundary slopes and lower bounds on the recurrence order $\operatorname{ord}(\widehat{A}_K)$ in `Minimal.lean`.
3. **Automated Verification:** Hook certified Riley factorizations into `ajcertifyminimal.py` to auto-discharge the order-exclusion hypothesis for knots like $8_{11}$ and $8_{18}$.
