# Certifying minimal q holonomic recurrences

Review date: 14 October 2026.

Garoufalidis–Koutschan is the baseline for the minimality work. The computational direction is to improve its factor-exclusion step using the project’s Casoratian machinery. Annihilation certificates already exist for 3_1, 4_1, 5_1, 5_2, and 6_1, so these are the starting cases. Minimal telescopers do not by themselves certify minimality for the definite Jones sum.

For these five knots, bind each minimality computation to the exact operator revision in its annihilation certificate, then certify irreducibility where possible or exclude all smaller right factors that annihilate the sequence. Use Casoratian computation to avoid unnecessary symbolic exterior-operator expansion. Larger knots retain their separate annihilation obligations.

## The precise claim

Work in

\[
 K=\mathbb Q(q,Q),\qquad \mathcal O=K[E;\sigma],\qquad
 \sigma(Q)=qx,\quad \sigma(q)=q.
\]

Here \(E f(n)=f(n+1)\) and \(Q f(n)=q^n f(n)\). For a nonzero sequence germ \(f\), its annihilator is a principal left ideal \(\mathcal O M\), with a unique monic generator \(M\). If \(P f=0\), then \(P=T M\). Thus minimality of an order \(r\) candidate means that no right factor of order below \(r\) annihilates this sequence germ.

Keep four claims separate:

1. **Annihilation:** \(P f=0\) at all required indices, or eventually with a proved starting index.
2. **Irreducibility:** \(P\) has no factorization into two operators of positive order over the specified coefficient field.
3. **Sequence minimality:** \(P\) generates the annihilator of this particular germ.
4. **Minimal telescoper:** \(P\) has least order in the telescoping ideal for a chosen summand and certificate class.

Irreducibility plus annihilation and a nonzero germ implies minimality. Irreducibility is stronger than necessary. Minimality of a telescoper requires a separate argument before it becomes minimality of the definite sum.

Order is the degree in \(E\), not degree in \(Q\), coefficient count, or size of the interpolation rectangle. The field matters: minimality over \(\mathbb Q(q,Q)\) is a different claim from minimality after extending constants or adjoining fractional powers of \(Q\). Throughout, rational coefficient operators act on germs; pointwise statements additionally require handling poles and exceptional indices.

## What the repository already establishes

These are source-level findings, with historical measurements identified as such. This review does not rerun the historical knot certificate corpus or a full Lean build.

| Existing work | Established scope | Remaining obligation |
|---|---|---|
| `aj/certify_minimal.py`, `aj/minimality_status.py` | Conditional exclusions of smaller minimal orders; the verdict deliberately keeps `certified_minimal` false | All-index annihilation and complete discharge of the factor-search hypotheses |
| `aj/MINCERT_FORMAT.md`, `aj/mincert.py`, `aj/mincert_check.py` | An independent certificate format/checker for order zero, modular curvature, a degree squeeze, and bounded exterior systems | Certify all admissible orders and classes for the exact input, then combine with annihilation |
| `lean/JonesRec/Ore/Minimal.lean` | A theorem assembling annihilation, specialization, admissible orders, and factor exclusions into annihilator-ideal equality | Supply its concrete hypotheses; a generic existence theorem for a recurrence does not identify the stored operator |
| `Ore/ZeroWindow.lean`, `Ore/SingularWindow.lean`, `aj/reduce_window.py` | Propagation of a zero residual after a proved leading-singularity bound; finite-prefix upgrade | Initial independent recurrence and exact sequence values |
| `aj/reduce_search.py`, `aj/reduce_sage.py` | Bounded factor discovery and exact supplied-factor division, with certified accepted reductions | Complete generic factor discovery; bounded exhaustion proves nothing about factors outside the search |
| `Ore/PackedNat.lean`, `Ore/Sys/WitnessPacked.lean` | Kernel-checkable modular inverse arithmetic and a bridge to a system witness | Identify supplied residues with the actual orbit matrix and cover every required class |

`NOTES.md` sections 11–12 withdraw the earlier unconditional “28 of 31” description. They also record the patches to stock `ore_algebra` q-factor routines and the 996 stress examples. Those tests are valuable implementation evidence, not a theorem of completeness. Higher-dimensional factor families must be treated as families.

The stored 8_11 candidate is reported there as order 13, with an order-12 inhomogeneous cofactor. A historical 66 by 66 inverse witness passed packed checking, but the notes explicitly leave complete orbit construction and class coverage outstanding. In this checkout, `out/mincert` contains a cache rather than the complete historical JSON corpus; the old receipts should not be described as freshly revalidated certificates.

The [annihilation audit](../annihilator_shortcuts_20261013/REPORT.md) addresses the remaining larger-knot gap. It should not be read as denying the existing small-knot certificates. Matching a classical specialization alone still cannot replace annihilation.

## Starting cases and Casoratian computation

The saved independent replay records for 3_1, 4_1, 5_1, and 5_2 contain `stored_A_in_Ann_J: true`. The longitude-based records for 6_1 contain the same conclusion. These are exact Sage certificates relative to their identified geometric kernel inputs; their recorded `lean_certified: false` distinguishes the checking layer, not an absence of annihilation certificates. Receipt inspection in this update is not a fresh replay.

The starting operators have orders 2, 3, 2, 4, and 5, respectively. Preserve the exact certified revisions rather than selecting an unrelated newer stored candidate. The generic status helpers described above do not consume these annihilation receipts yet; their conservative verdict is not the complete project status.

For an order-k right factor

\[
 B=b_0(q,Q)+b_1(q,Q)E+\cdots+b_k(q,Q)E^k,
\]

choose a fundamental family of solutions f_1,...,f_k beyond its exceptional indices. Their Casoratian is

\[
 W(n)=\det\bigl(f_i(n+j)\bigr)_{1\le i\le k,\;0\le j<k}.
\]

It satisfies

\[
 W(n+1)=(-1)^k\frac{b_0(q,q^n)}{b_k(q,q^n)}W(n).
\]

This is the necessary first-order law behind the factor-exclusion method. `lean/JonesRec/Ore/Casoratian.lean` already proves the law, existence of a nonzero fundamental Casoratian, Cauchy–Binet, and the shifted-minor expansion used by `ExtPow.lean`.

The computational improvement is to evaluate and propagate the required Casoratian/minor data directly, reconstruct only the identities needed by the certificate, and use modular arithmetic for exclusion witnesses. Full symbolic scalar exterior operators need not be produced if the checked system or determinant identities supply the same implication.

Every candidate factor order and determinant-ratio class must still be covered using bounds derived from the actual input coefficients. A surviving Casoratian class may require decomposability, exact factor reconstruction, and a residual test on J(n) or C(k). Thus a nonzero determinant sampled from one sequence is not itself the entire minimality proof.

For these starting cases, the next work is minimality certification, with annihilation supplied by the existing certificates. Minimal telescopers are not the proposed final certification route.

## Approaches in the literature

### Classical specialization and Newton polygons

Garoufalidis–Koutschan give the closest published template to this project. Lemma 4.2 proves additivity of Newton polygons at \(q=1\). Proposition 4.3 transfers irreducibility from the commutative specialization when it is defined and its leading and trailing coefficients survive. If the specialization factors, its factor degrees restrict possible generic factor orders by subset sums. Theorem 4.8 turns an order-\(k\) right factor into a linear factor of an exterior-power operator. Sections 6–7 explain the factorization framework and its use for 7_4. [Garoufalidis and Koutschan, 2013](https://arxiv.org/abs/1211.6020).

**Application here.** The hypotheses are already explicit in `MINCERT_FORMAT.md`: remove the common \((q-1)\)-valuation and check that the endpoint coefficients both attain the minimum. Only then use the factor degrees over \(\mathbb Q(Q)\). An \(Q\)-only factor is a unit in that field and contributes no recurrence order. Multiplicities contribute to subset sums, but they do not count character components.

This is an inexpensive first filter. A reducible classical limit is inconclusive about generic reducibility. An irreducible classical factor alone does not prove that the entire candidate is minimal for Jones.

The operator specialization keeps Q as an independent coordinate. Setting q=1 in the sequence first sends Q=q^n to 1 and loses the two-variable information. For q=g away from roots of unity, the project instead uses a separate order-preserving specialization theorem, normalization at q-g, and a proof that the specialized sequence germ remains nonzero. Merely observing a good factorization at a numerical q does not establish those transfer statements.

### Complete q hypergeometric factor searches

The qHyper algorithm finds all solutions with rational shift ratio \(y(qQ)/y(Q)\). These correspond to first-order right factors. Abramov–Petkovšek's 1995 paper gives an accessible precursor; Abramov–Paule–Petkovšek's 1998 paper is the standard qHyper reference. [1995 paper](https://fpsac-archive.github.io/FPSAC95/ARTICLES/01.ABRAMOV.pdf), [1998 paper](https://www.sciencedirect.com/science/article/pii/S0012365X97001064).

**Application here.** Run a complete solver on \(P\) to address order one, or on an appropriately normalized adjoint to address left factors and their right cofactors. A complete result includes rational-function normal forms, all allowed divisor choices, and justified polynomial degree bounds. An empty search with a user-chosen degree cap is not such a result.

For sequence minimality, test every returned class against the actual sequence. If a class is parametrized by a vector space, selecting one basis vector is insufficient: another combination may produce the annihilating factor. Existing project comments correctly identify this hazard.

The certificate should distinguish the completeness theorem from arithmetic checks on discovered factors. Exact right division verifies a particular factor, but does not verify that the factor list is exhaustive.

### Exterior systems and decomposability

An exterior construction packages a potential invariant rank-\(k\) space into its determinant line. A necessary rank-one condition can be easier to exclude than a nonlinear factor equation. Conversely, a rank-one exterior solution need not represent a factor: it must satisfy the Grassmannian's Plücker relations and the required invariance/reconstruction identities.

The recent systems paper explicitly separates exterior eigenvectors from genuine factors and discusses the Plücker test in section 7. Its direct systems algorithms avoid conversion to large scalar equations. Its main setting is the additive shift; the introduction says that the strategy extends to q-difference systems provided one can compute the constant candidates and polynomial solutions. This is a useful algorithmic lead, not a ready-made q-shift completeness theorem. [Barkatou, van Hoeij, Middeke and Zhou, 2026, sections 1 and 7](https://arxiv.org/html/2401.08470v2).

**Application here.** Prefer the existing companion/exterior system representation over expanding a large scalar exterior operator. The dimension is \(\binom r k\); use duality when it reduces the dimension, while checking the determinant twist and action convention. At order 13, the middle dimension is 1716, whereas an order-12 cofactor gives dimension 66 for its second exterior power. This explains the attraction of the project's cofactor route.

If all candidate rank-one classes are excluded, no decomposability check is needed. If some survive, perform that check and exact division before claiming they are genuine factors. The remaining question is then whether any such factor kills the sequence.

### Local slopes and rational solution bounds

Local classification provides slope multiplicities that are additive in exact sequences. Ramis–Sauloy–Zhang state this in Theorem 2.2.1 of their local classification monograph; Sauloy's earlier slope-filtration work supplies background. These are local analytic/formal results, with their stated hypotheses on q and the base field. [Ramis, Sauloy and Zhang, 2013](https://www.numdam.org/item/AST_2013__355__R1_0/), [Sauloy, 2002](https://www.numdam.org/item/CRMATH_2002__334_1_11_0/).

**A useful elementary deduction.** At \(Q=0\), if the operator polygon has just one slope \(a/b\) in lowest terms, then each factor polygon has that slope. Integral endpoint valuations force its order to be divisible by \(b\). If \(b=r\), no proper positive factor order is possible. This deduction uses polygon additivity; it is not an unconditional claim that a pure slope always proves irreducibility. Integer slopes commonly give little exclusion.

Rational-solution algorithms supply the other key ingredient: denominator bounds reduce an unbounded rational-function search to a polynomial problem, followed by a degree bound. Bronstein's coefficient-field algorithm includes rational q-difference solutions in its base case. [Bronstein, 2000](https://www.sciencedirect.com/science/article/pii/S0747717100903687). Maple also documents universal denominator bounds for q-difference systems. [Maple LinearFunctionalSystems documentation](https://cn.maplesoft.com/support/help/addons/view.aspx?path=LinearFunctionalSystems%2FUniversalDenominator).

**Application here.** The project already uses local data at zero and infinity, singular q-orbits, and degree bounds to construct finite exterior-system classes. The valuable improvement is sharper proved bounds and fewer classes, rather than a larger arbitrary rectangle.

### Modular curvature and finite characteristic factorization

Di Vizio proves a q-analogue of the Grothendieck–Katz criterion for algebraic q. Di Vizio–Hardouin extend the arithmetic description to generic Galois groups; Theorem 4.5 describes the group using almost all curvatures. This explains the theoretical importance of iterating the semilinear action until its reduction becomes linear. It does not by itself provide an effective stopping rule for a finite sample of primes. [Di Vizio, 2002](https://divizio.joomla.com/publications?catid=14&id=28%3Aon-the-arithmetic-theory-of-q-difference-equations-the-q-analogue-of-the-grothendieck-katzs-conjecture-on-p-curvatures&view=article), [Di Vizio and Hardouin, 2012, Theorem 4.5](https://arxiv.org/pdf/1205.1692).

Giesbrecht–Zhang give factorization and LCLM decomposition algorithms over finite-field rational function fields using the eigenring. Their theorem concerns finite characteristic, not a complete factorization algorithm over \(\mathbb Q(q,Q)\). [Giesbrecht and Zhang, ISSAC 2003](https://www.cecm.sfu.ca/~pborwein/MITACS/papers/giesbrecht.pdf).

**Application here.** The finite certificate in `MINCERT_FORMAT.md` is more specific than the global Galois theorem. Specialize q to an admissible rational \(g\), reduce modulo a good prime \(p\), and put \(d=\operatorname{ord}_p(g)\). The companion action iterated \(d\) times is linear because \(Q\mapsto gx\) now has order \(d\). A rank-\(k\) invariant subquotient forces a degree-\(k\) characteristic divisor. A checked factor-degree pattern with no subset summing to \(k\) excludes that order, subject to the proved specialization and lattice hypotheses.

This is a genuine finite obstruction. It can prove impossibility with one witness; unsuccessful prime searches remain inconclusive. Different orders can use different primes and different admissible rational specializations.

Matrix products depend on the chosen row/column action. The certificate format explicitly warns that multiplying row companions in the displayed column order gives the wrong object. Prefer the already specified, independently checked construction.

### Galois representations and analytic connection data

In a suitable difference Picard–Vessiot setting, invariant solution subspaces correspond to submodules. Proving that the associated Galois representation has no proper invariant subspace therefore proves operator irreducibility. Local formal and analytic classification can supply information toward such a proof; the coefficient field and constant-field extensions must be specified.

**Application here.** This is attractive when a family has a known Galois group or exact connection data. For the stored high-order candidates, computing enough exact data may exceed the cost of excluding just the relevant factor orders. Numerical connection matrices and several successful curvature samples are discovery evidence until accompanied by a theorem certifying the required invariant-subspace exclusion. The arithmetic Galois theorems cited above quantify over almost all places and do not turn a fixed number of samples into such a theorem.

### Degree squeeze and bounded exterior kernels

These are existing project certificate routes, not results newly attributed to the Galois papers.

The **squeeze** derives a characteristic-zero degree bound for a determinant ratio of any proposed factor. At a good reduction it proves that the only possible factor of the desired order has a larger reduced degree, giving a contradiction. Its soundness needs uniqueness and a justified specialization argument; a high-degree modular factor found by itself is insufficient. Exact rational inequalities should replace floating-point comparisons.

The **system** route enumerates all allowed determinant-ratio classes from local slopes and singular orbits, then bounds polynomial exterior solutions in each class. A nonsingular modular witness excludes a class. A surviving class needs resolution, including reconstruction or a proof that its only factor fails on the sequence.

The critical advantage is that nonexistence becomes linear algebra after a mathematical completeness bound. The critical risks are an omitted class, an incorrect denominator bound, or verifying the inverse of a matrix that has not been identified with the actual witness. Packed arithmetic addresses the last multiplication cost, not the identification theorem.

### Certified factor removal and inhomogeneous recurrences

The following derivation is elementary and is implemented in the project's reduction framework. If \(P=T B\) and \(P f=0\), set \(h=B f\). Then \(T h=0\). Beyond all leading singularities of \(T\), \(\operatorname{ord}T\) consecutive zero residuals prove a zero tail. Conversely, a suitable nonzero residual past the trailing singularities proves a nonzero germ. Clear rational denominators and track them explicitly.

This allows removal of unnecessary factors without independently proving annihilation of each new operator. It also works with a verified common-left-multiple identity \(T B=U P\) when \(B\) was discovered by another route. The proof of the first annihilator remains indispensable.

For an inhomogeneous recurrence \(P f=b\), with rational nonzero \(b\), homogenization gives \((E-\sigma(b)/b)P f=0\). The homogeneous order increases by one, but the resulting operator's minimality is a separate claim.

An independent algebraic argument gives a useful route: if \(P\) is irreducible and \(f\notin K\), a smaller inhomogeneous equation \(Qf=c\in K\) would force \(\operatorname{gcrd}(P,Q)=1\). An Ore Bezout identity then expresses \(f\) as a rational combination of \(b\) and \(c\), a contradiction. To transfer such a conclusion to a homogenized operator, use the corresponding gcd argument and exclude rational f. Keep homogeneous order zero distinct from inhomogeneous order zero: the former concerns a zero germ; the latter concerns rationality in \(q,Q\).

### Submodules and the kernel of definite summation

Van Hoeij proposes computing factors from submodules and quotient modules, then recovering the complementary factor from the residual element. Direct-sum decompositions give LCLMs of component annihilators. Crucially, the paper identifies the submodule of classes whose definite sum vanishes and asks how to find it efficiently. [Van Hoeij, 2025, especially section 4](https://arxiv.org/html/2401.08455v2).

Chen and collaborators explain nonminimality of minimal telescopers using residues and zero-sum submodules. Their examples show that summand telescoping can impose conditions absent after taking the definite sum. Their developed results concern rational/hypergeometric summation and integration; a q-Jones adaptation needs its own proof. [Chen, Kauers, Koutschan, Li, Wang and Wang, 2025, section 3.3](https://arxiv.org/html/2502.03757v1).

**Application here.** This suggests looking for source symmetries, zero-sum submodules, or quotient components before constructing a huge operator. It does not justify deleting a factor because a classical component looks irrelevant. The finite summation support and boundary terms must be preserved. The factor-window method remains an effective way to certify a proposed deletion once an annihilator exists.

### Cyclic modules and the actual Jones output

A finite-dimensional semilinear module with a specified vector supplies an annihilator by finding a dependence among its iterates. Independence of the preceding iterates certifies minimality for that vector. A nonzero minor, possibly certified at a regular specialization, can establish that independence without full factorization.

**The necessary bridge.** The module element must map to the actual sequence with no extra annihilator in the relevant cyclic submodule. A formal companion realization is automatically cyclic and merely recovers the operator one put into it. Likewise, independence of output rows in a state realization proves independence as formal functionals, not independence of their values on one particular state trajectory. A faithful comparison, or an equivalent sequence-specific argument, is essential.

This is why the repository's classical cyclicity and regular-specialization results cannot alone settle quantum Jones minimality. A characteristic polynomial can have higher degree than a minimal polynomial, and a cyclic boundary module can still have a nontrivial kernel under evaluation into sequences.

Gaillard's 2026 preprint gives sharp bounds for minimal relations among pseudo-linear iterates. The stated recurrence setting is \(Q\mapsto Q+1\). It is a promising model for proving analogous bounds for \(Q\mapsto qx\), but it is not a cited q-shift theorem. Moreover, a degree bound in a formal source module only bounds that module's relations until the comparison with the sequence has been proved. [Gaillard, 2026 preprint, Theorem 1](https://arxiv.org/html/2601.08522v1).

### Knot geometry and asymptotic information

Lê–Tran give AJ theorems under explicit character-variety, reducedness, finite-generation, and recurrence-order hypotheses. Their Remark 0.1 lists b(27,17) and b(27,19) among exceptions to their small two-bridge coverage. Those are the relevant 8_11 presentations in the existing audit. [Lê and Tran, Theorems 1–2 and Remark 0.1](https://letu.math.gatech.edu/Papers/On_AJ_conjecture.pdf).

Lê–Zhang strengthen the available character-variety tools and prove AJ results for further classes, including two-bridge knots with prime-order double-branched-cover lens spaces. This does not cover composite determinant 27 merely by analogy. [Lê and Zhang, 2017](https://arxiv.org/abs/1509.03277).

Detcherry–Garoufalidis construct a diagram-dependent operator and prove a direction of AJ; agreement with the true minimal operator is conjectural in their setup. Their state-sum certificate is pertinent to annihilation, rather than an unconditional minimality shortcut. [Detcherry and Garoufalidis, 2019](https://arxiv.org/abs/1903.01732).

**Application here.** A theorem providing a lower bound \(d\) on the true recurrence order can certify a known annihilator of order \(d\). First verify its precise applicability and the specialization conventions. Matching an A-polynomial does not supply annihilation. Asymptotic branches and degree growth may exclude particular possibilities, but counting branches requires proving their independence and actual occurrence in the Jones solution. Numerical observations do not establish those facts.

Garoufalidis–Lê prove q-holonomicity constructively from knot state sums. This supplies a route to some independently certified annihilator; it does not make every fitted candidate an annihilator or minimal. [Garoufalidis and Lê, 2005](https://arxiv.org/abs/math/0309214).

## Priorities for JonesRec

| Priority | Work | Concrete success criterion |
|---|---|---|
| 1 | Bind the five small-knot annihilation certificates | Exact operator revisions, coefficient tables, conventions, and certificate dependencies identified |
| 2 | Reuse the current admissible-order and modular machinery | Every smaller allowed order has a complete, input-bound certificate with explicit specialization hypotheses |
| 3 | Finish packed orbit witness construction | Kernel proof of the computed matrix, its inverse, and complete class coverage |
| 4 | Certify proposed generic factor reductions | Exact Ore identity and residual window, retaining the original annihilation proof through the chain |
| 5 | Tighten local bounds and use systems directly | Fewer complete classes and smaller certified witnesses; no scalar exterior expansion where avoidable |
| 6 | Investigate source submodules and q analogues of recent bounds | A proved q-shift construction with boundary and sequence-comparison hypotheses discharged |

Full Galois-group computation is lower priority: it often proves more than is needed and still does not supply sequence membership. General finite-characteristic factorization is a useful discovery backend, but factors must lift and verify generically before being accepted as reductions.

## Evidence that does not certify minimality

A finite Hankel rank or a successful Berlekamp–Massey computation tests constant-coefficient recurrences on the sampled data. Here the unknown coefficients are rational functions of Q=q^n. A nonzero ordinary Casoratian likewise does not directly prove independence over that larger coefficient field.

Finite fitting matrices become complete only after a proved support or degree bound covering every possible smaller annihilator. Bounds on the candidate's own degree do not automatically bound its right factors: rational factors can have larger polynomial degree after denominators are cleared. The factor-exclusion routes deliberately avoid this inference.

No universal prefix length follows from the promise “q-holonomic” alone. For every proposed length, a sequence can vanish throughout that prefix and become nonzero later at an exceptional recurrence index. Source-derived recurrences and explicit singularity bounds supply the extra information that makes the project's finite windows conclusive.

## The final certificate package

For a concrete candidate, a reviewable certificate should contain:

1. The exact operator, field, q convention, sequence definition, and index shift. Stored Ahat acts on \(s(k)=J(k+1)\); the displayed coordinate conversion must be retained.
2. A proof of annihilation with its starting index and independent exact initial values.
3. A proof that the sequence germ is nonzero.
4. The complete set of admissible smaller orders, with all specialization hypotheses.
5. For each order, an exclusion certificate or a complete treatment of factor families showing none annihilates the sequence.
6. Any accepted factor-removal identities, denominator clearing, singularity bounds, and residual windows.
7. An independently checkable final implication that the candidate generates the annihilator ideal.

The safe intermediate labels remain `annihilation_proved`, `order_exclusions_complete`, and `certified_minimal`. They describe distinct obligations. A minimality verdict requires their actual conjunction, not the store's finite-range validation flag.

## Verification for this review

The four `test_minimality_status.py` tests passed. The mathematical status above comes from the cited papers and the repository's explicit theorem contracts and corrections. No new unconditional minimality theorem for a stored knot operator is claimed.
