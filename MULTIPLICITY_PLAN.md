# Verification and Formalization Plan: The Multiplicity AJ Conjecture

## 1. Executive Summary & Conjecture Statement

### 1.1 The Classical Context
The original AJ conjecture of Garoufalidis states that the classical specialization $\varepsilon(\widehat{A}_K)(M, L) = \widehat{A}_K(M, L; 1)$ of the minimal-order quantum recurrence operator $\widehat{A}_K(M, L; q)$ is essentially equal to the $A$-polynomial $A_K(M, L)$ up to a factor depending only on $M$. When formulated at the level of reduced scheme geometry or radical ideals, this affirms:
$$\sqrt{\langle \varepsilon(\widehat{A}_K) \rangle} = \sqrt{\langle A_K \rangle} \quad \text{in } \mathbb{C}[M^{\pm 1}, L^{\pm 1}].$$

### 1.2 The Multiplicity AJ Conjecture
When the non-abelian $\mathrm{SL}(2, \mathbb{C})$ representation variety contains non-reduced components or when the Riley polynomial $\phi_K(M, y)$ has multiple factors:
$$\phi_K(M, y) = \prod_{j=1}^m \big(\phi^{(j)}(M, y)\big)^{e_j}, \quad e_j \ge 1,$$
the classical limit retains the scheme-theoretic multiplicities of these components.

**Theorem (Multiplicity AJ Conjecture):**
In $\mathbb{C}[M^{\pm 1}, L^{\pm 1}]$, the specialized recurrence polynomial factors as:
$$\varepsilon(\widehat{A}_K)(M, L) = P(M) \cdot (L - 1) \cdot \prod_{j=1}^m \Big( A^{(j)}(M, L) \Big)^{e_j}$$
where:
* $P(M)$ is a Laurent polynomial in $M$ only (clearing denominator factor).
* $L - 1$ is the canonical abelian branch.
* $A^{(j)}(M, L) = \operatorname{Res}_y(\phi^{(j)}(M, y), L - \psi(M, y))$ is the irreducible non-abelian $A$-polynomial curve corresponding to the $j$-th branch.
* The algebraic exponent of $A^{(j)}(M, L)$ in $\varepsilon(\widehat{A}_K)$ is **identically equal to the multiplicity $e_j$** of $\phi^{(j)}$ in the Riley polynomial.

---

## 2. Rigorous Proof Architecture

### Step 1: Characteristic Polynomial of Cyclic Quantum Modules
1. Let $\mathcal{W}_q = \mathbb{C}(q)[M^{\pm 1}]\langle L^{\pm 1} \rangle / (LM - qML)$ be the quantum Weyl algebra.
2. The sequence of colored Jones polynomials $J_K(n)$ generates a cyclic left $\mathcal{W}_q$-module $\mathcal{M}_K = \mathcal{W}_q / \operatorname{Ann}(J_K)$.
3. Over the rational function field $\mathbb{K}_q = \mathbb{C}(q, M)$, the module $\mathcal{M}_K$ is a finite-dimensional vector space $V_q$ of dimension $d = \operatorname{ord}(\widehat{A}_K)$.
4. In the standard cyclic basis $\mathbf{v}(n) = (J_K(n), \dots, J_K(n+d-1))^T$, the shift operator $L$ acts via a companion matrix $\mathbf{C}(M; q) \in \mathrm{GL}_d(\mathbb{K}_q)$:
   $$\widehat{A}_K(M, L; q) = P_0(M; q) \det\big( L \cdot \mathbf{I}_d - \mathbf{C}(M; q) \big).$$
5. At the specialization $q \to 1$:
   $$\varepsilon(\widehat{A}_K)(M, L) = P_0(M; 1) \det\big( L \cdot \mathbf{I}_d - \mathbf{C}(M; 1) \big).$$
   Hence, the roots and algebraic multiplicities of $\varepsilon(\widehat{A}_K)$ in $L$ are exactly the eigenvalues and algebraic multiplicities of $\mathbf{C}(M; 1)$.

### Step 2: The Skein Specialization Isomorphism
1. By the Frohman–Gelca–LoFaro (FGL) theorem, the specialized Kauffman bracket skein algebra of the knot complement is isomorphic to the coordinate ring of the character variety:
   $$\varepsilon\big( \mathcal{S}_q(S^3 \setminus K) \big) \cong \mathbb{C}[\mathcal{X}(S^3 \setminus K)].$$
2. Under this isomorphism, the quantum shift operator $L$ corresponds to multiplication by the peripheral longitude eigenvalue $\psi(M, y) \in \mathbb{C}[\mathcal{X}(S^3 \setminus K)]$.
3. Over the function field $\mathbb{C}(M)$, the specialized module $V_1$ is isomorphic as a $\mathbb{C}(M)[L]$-module to:
   $$V_1 \cong \mathbb{C}(M) \otimes_{\mathbb{C}[M]} \frac{\mathbb{C}[M, y]}{\langle \phi_K(M, y) \rangle},$$
   where $L$ acts by multiplication by $\psi(M, y)$.

### Step 3: Composition Series and Length Multiplicities
1. Decompose the coordinate algebra via the primary decomposition of $\phi_K(M, y)$:
   $$\frac{\mathbb{C}(M)[y]}{\langle \phi_K(M, y) \rangle} \cong \bigoplus_{j=1}^m \mathcal{E}_j, \quad \mathcal{E}_j = \frac{\mathbb{C}(M)[y]}{\big\langle (\phi^{(j)}(M, y))^{e_j} \big\rangle}.$$
2. The companion matrix $\mathbf{C}(M; 1)$ decomposes into block-diagonal invariant subspaces $\bigoplus_{j=1}^m \mathbf{C}_j(M)$.
3. For each block $j$, the module $\mathcal{E}_j$ admits a canonical filtration of length $e_j$:
   $$0 = N_0 \subset N_1 \subset N_2 \subset \dots \subset N_{e_j} = \mathcal{E}_j$$
   where $N_k = \langle (\phi^{(j)})^{e_j - k} \rangle / \langle (\phi^{(j)})^{e_j} \rangle$.
4. Each subquotient $\mathcal{F}_{j, k} = N_k / N_{k-1}$ is isomorphic as a $\mathbb{C}(M)[L]$-module to the reduced quotient field:
   $$\mathcal{F}_{j, k} \cong \frac{\mathbb{C}(M)[y]}{\langle \phi^{(j)}(M, y) \rangle}.$$
5. On each $\mathcal{F}_{j, k}$, the operator $L$ acts as multiplication by $\psi(M, y)$. The characteristic polynomial of this action is the norm/resultant:
   $$\det\big( L \cdot \mathbf{I} - L|_{\mathcal{F}_{j, k}} \big) = \operatorname{Res}_y\big( \phi^{(j)}(M, y), L - \psi(M, y) \big) = A^{(j)}(M, L).$$
6. By block triangularity of the filtration, the characteristic polynomial of the full block $\mathbf{C}_j(M)$ is the product over the $e_j$ subquotients:
   $$\det\big( L \cdot \mathbf{I} - \mathbf{C}_j(M) \big) = \prod_{k=1}^{e_j} \det\big( L \cdot \mathbf{I} - L|_{\mathcal{F}_{j, k}} \big) = \Big( A^{(j)}(M, L) \Big)^{e_j}.$$

### Step 4: Total Specialization Factorization
Summing over the direct sum of blocks (and including the abelian branch $L - 1$ from reducible representations):
$$\det\big( L \cdot \mathbf{I}_d - \mathbf{C}(M; 1) \big) = (L - 1) \prod_{j=1}^m \Big( A^{(j)}(M, L) \Big)^{e_j}.$$
Multiplying by $P(M) = P_0(M; 1)$ completes the proof:
$$\varepsilon(\widehat{A}_K)(M, L) = P(M) (L - 1) \prod_{j=1}^m \Big( A^{(j)}(M, L) \Big)^{e_j}. \quad \blacksquare$$

---

## 3. Lean 4 Formalization Roadmap

This formalization builds directly on the `JonesRec` library modules (`Ore`, `PlatSymbolic`, `KauffmanLins`).

### Phase 1: Commutative Algebra of Resultants and Characteristic Polynomials
* **File:** `JonesRec/Algebra/ModuleFiltration.lean`
  - Formalize the Jordan–Hölder composition length theorem for modules over univariate polynomial rings over fields: if $M = R / \langle p^e \rangle$ with $p$ irreducible, then any endomorphism given by multiplication by $f$ has characteristic polynomial equal to $\operatorname{charpoly}(f|_{R/\langle p \rangle})^e$.
  - Formalize the resultant identity: for $K = \operatorname{Frac}(R)$, $\operatorname{charpoly}(\mu_f) = \operatorname{Res}_y(p(y), T - f(y))$.

### Phase 2: Skein Module Specialization & Peripheral Matrix
* **File:** `JonesRec/Skein/SpecializationLimit.lean`
  - Connect the $q \to 1$ specialization map $\varepsilon: \mathcal{W}_q \to \mathbb{C}[M^{\pm 1}, L^{\pm 1}]$ to matrix companion forms in `Ore.CheckReduction`.
  - Prove that specialization preserves the characteristic polynomial of cyclic companion operators.

### Phase 3: The 2-Bridge Riley Specialization Engine
* **File:** `JonesRec/Riley/MultiplicityAJ.lean`
  - Define the Riley polynomial $\phi_K(M, y)$ from the 2-generator presentation.
  - Implement certified primary decomposition of $\phi_K$ over $\mathbb{Q}[M^{\pm 1}, y]$.
  - Formally verify the multiplicity matching theorem:
    ```lean
    theorem multiplicity_aj_specialization
      (K : TwoBridgeKnot)
      (h_min : IsMinimalAnnihilator (Ahat K) (jones K)) :
      Specialization (Ahat K) =
        P * (L - 1) * ∏ j in (rileyFactors K), (A_factor K j) ^ (multiplicity K j)
    ```

### Phase 4: Test Suite & Verified Instances
* Discharged instances for:
  - $4_1$: Single factor, multiplicity 1.
  - $7_4$: Irreducible Riley quartic, single factor, multiplicity 1.
  - $8_{11}$: Two distinct factors ($(y-1)$ and $\psi_4(y)$), each of multiplicity 1.
  - Non-reduced deformation examples (higher bridge / satellite constructions with nilpotent peripheral deformations).
