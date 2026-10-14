# Small exact/CRT benchmark review

The complementary [symbolic-prime comparison](SYMBOLIC_CRT_BENCHMARK_REVIEW.md)
tests the certifier's parameter-symbolic method directly. It avoids the dense
evaluated interpolation bottleneck below and roughly matches optimized exact
dependence on the q-dependent intermediate example. The conclusions here
concern the particular evaluated-grid builder and known-divisor division;
they must not be generalized to every CRT reconstruction approach.

The existing 8_11 unboiling code constructs a dividend P and then tests
P = R A for an already stored A. This is **known-right-divisor division**.
The reusable `annihilation_division_crt.reconstruct_division` reconstructs
the quotient and remainder for that same operation. It does not discover
unknown Ore factors. Universal Casoratian construction is a third operation:
it discovers a scalar dependence among universal exterior coordinates.

These experiments give no evidence that CRT should replace exact arithmetic
by default on small cases. The stronger immediate opportunity is reusing the
annihilation certifier's inexpensive monomial shift and exact polynomial
identity checker. Larger coefficient growth may change the tradeoff; it
requires matched measurements rather than extrapolation from 8_11.

## Reproduction and evidence

Run from the repository root:

```sh
sage -python research/minimality_improvements_20261014/benchmark_crt.py
```

The driver uses one worker, three repetitions (one for the extra intermediate
q-dependent exterior example), SageMath 10.9.beta7, and
temporary independent append-only stores. Production sources and stopped
knot searches are untouched. Every reconstructed quotient includes its
remainder in a mandatory exact identity check. Every Casoratian passes the
exact universal identity and matches independently computed exact dependence.
Cached division is timed with a **fresh exact check**, because its loader
otherwise returns an earlier checked result. Casoratian resume reruns the
builder using cached samples and performs the builder's exact check.

The immutable raw receipt is
[benchmark_receipt_e45dc61ed746d82c.json](benchmark_receipt_e45dc61ed746d82c.json).
It contains full inputs, candidate outputs, individual timings, all relevant
source hashes including this driver and installed ore_algebra factor code,
and the accepted prime counts. The driver creates content-addressed receipt
files with exclusive creation. Kernel/import startup is outside measured
intervals. CRT cold timings include immutable SQLite image, checkpoint and
evidence writes; the direct routes have no persistence. A separate CRT run
uses an immutable in-memory cache, with deep-copied values and conflicting
writes rejected, to isolate the modular computation from durable SQLite.
Arithmetic initialization effects remain visible in first trials;
medians, not best trials, are shown below. These millisecond measurements are
local evidence, not a general complexity result.

## Known-divisor division

P has order 3, A order 1, and quotient R order 2. The rational examples include
nontrivial denominators. One test changes P's constant coefficient to give a
nonzero remainder. Another sets one quotient coefficient's integer height to
10^18 + 3, requiring a larger CRT modulus. The source uses its existing internal
x notation; x maps to Q, and its Ore generator Qx maps to E. Thus E Q = q Q E.

Median end-to-end times in milliseconds, including each implementation's exact
verification, are:

| Input | Exact monomial shift backend | New minimality arithmetic | ore_algebra division | CRT durable cold | CRT memory cold | CRT cached and rechecked | Primes |
|---|---:|---:|---:|---:|---:|---:|---:|
| Polynomial, zero remainder | 0.26 | 16.17 | 1.57 | 13.06 | 0.74 | 1.05 | 1 |
| Rational, nonzero remainder | 0.62 | 15.81 | 3.83 | 13.38 | 1.32 | 1.39 | 1 |
| Rational, height 10^18 + 3 | 0.60 | 15.61 | 3.81 | 54.12 | 4.31 | 1.37 | 5 |

Durable CRT cold is about 22–91 times slower than the optimized exact backend;
memory CRT is about 2–7 times slower. Durable persistence accounts for much
of the small-case CRT cost. Memory CRT beats the current minimality arithmetic,
but the certifier's existing exact implementation is another 25–62 times faster
than minimality here. This makes reusable exact arithmetic the first candidate
for improvement, rather than an automatic switch to modular computation.
The high-height case particularly illustrates why increasing the prime budget
must be adaptive and why coefficient size alone is not a reason to select CRT.
These compare verified implementations, not isolated division primitives;
the exact verification algorithms differ too. Separate divide-only medians
for the optimized/minimality arithmetic are 0.13/9.56 ms, 0.40/9.27 ms and
0.36/9.21 ms respectively. These support an arithmetic implementation gap,
but do not isolate every cause or attribute all end-to-end savings to shift.

Recommended reusable pieces:

1. `ore_crt_division.shift` applies sigma^j by monomial reindexing and clears a
   common q-power. It avoids generic substitution and unnecessary new gcds.
   It must preserve reduced input assumptions; do not serialize or trust
   unreduced representatives accidentally.
2. `annihilation_division_crt.exact_product_with_remainder` clears coefficient
   denominators before a polynomial identity test. Its checker includes the
   remainder, so modular zero remainders cannot produce false divisibility.
3. Keep the existing exact/CRT choice explicit or use a measured adaptive
   strategy with the same proof boundary. Do not make CRT the unconditional
   replacement based on these small examples.
4. Benchmark immutable SQLite transaction batching while retaining durable
   layer boundaries and source binding. The memory measurements demonstrate
   large persistence overhead here, but do not justify discarding persistence
   for production or charging it only to one side of a future comparison.

## Universal Casoratian construction

| Example | Exact dependence and verification | CRT durable cold and verification | CRT memory cold and verification | Cached samples and verification | Primes |
|---|---:|---:|---:|---:|---:|
| Constant order 3, k = 2 | 25.41 ms | 42.08 ms | 14.36 ms | 23.70 ms | 1 |
| q-dependent order 2, k = 2 | 12.57 ms | 59.34 ms | 7.70 ms | 26.85 ms | 1 |
| q-dependent order 3, k = 2 (one trial) | 25.14 ms | 2332.48 ms | 1855.42 ms | 2051.80 ms | 1 |

The first input is E^3 - 10 E^2 + 31 E - 30, and the verified universal
Casoratian operator is E^3 - 31 E^2 + 300 E - 900. The second input is
(E - 2 Q)(E - 3 Q), and its Casoratian operator is E - 6 Q^2.
The third input is the lclm of E - 2 Q, E - 3 Q and E - 5 Q. Its exact
coefficients are [-30 q^3 Q^3, 31 q^3 Q^2, -10 q^2 Q, 1], and its verified
intermediate exterior operator has coefficients
[-900 q^9 Q^6, 300 q^8 Q^4, -31 q^5 Q^2, 1]. It exercises a genuine
q-dependent intermediate power, not the top determinant shortcut. This one
trial makes durable CRT about 93 times slower than exact dependence, and
memory CRT about 74 times slower, with supplied
degree bound [9,9]. Sample resume still costs about 2 seconds because it reruns
dense interpolation. That indicates a useful separate opportunity: cache and
replay verified reconstructed operators/interpolants under the full source
binding instead of caching samples alone.

Memory CRT wins the two simpler examples, so the durable totals alone would
misdescribe the modular arithmetic. The intermediate example remains much
slower after removing persistence. Its dense square-box interpolation is a
different bottleneck: anisotropic support, sparse reconstruction, scalar
coordinate recurrences and directly reusing exact formulas all deserve
separate matched tests. None is measured in this receipt. The top exterior
example's closed formula below removes the need for either discovery method.

The interpolation start degrees are explicitly 1, 2 and 9, respectively, so
these are optimistic CRT tests with enough support already supplied. No claim
is made about large exterior dimensions or generic rational support growth.

The second example reveals a simple avoidable construction: for k = r,
the top exterior power is one-dimensional, and the consecutive Casoratian
satisfies

    E C(n) = ((-1)^r p_0 / p_r) C(n)

for P = sum p_i E^i. A direct determinant-ratio operator, followed by exact
universal verification, avoids all interpolation and CRT for this case.
The same idea complements the existing k = 1 identity shortcut.

## Actual factor discovery and its limits

Installed ore_algebra provides `right_factors(order=1)` for shift and q-shift
operators and raises `NotImplementedError` for order greater than one. Its
implementation asserts characteristic zero. Therefore it is not a ready-made
unknown-factor oracle over finite prime fields for the proposed CRT lift.

The repository already fixes known completeness bugs in ore_algebra 0.5 via
`aj/ore_patch.py`. That patch verifies installed version and source hashes and
only accepts q = 2, 3, 5. It must remain installed before any corresponding
negative q-factor conclusion is trusted. A tiny independent numeric q = 2
example,

    (E - Q) lclm (Q E - 2(Q + 5)),

returned the two expected first-order classes. Every basis factor passed exact
right division. The lclm of all returned basis factors has the constructed
operator's order 2 and right-divides it, checking coverage of this known
two-dimensional solution space. Three factor-discovery-and-verification
timings were 28.44, 7.42, and 7.52 ms (median 7.52 ms). This is a useful
capability check, **not** a speed comparison
against CRT quotient reconstruction or against symbolic-q Mathematica search.
The installed backend's first-order completeness is trusted software, not
established by this one test or by checking its returned positive factors.

The numeric specialization path in `aj/certify_minimal.py` is worth reusing
after reviewing its hypotheses and replacing old conditional-annihilation
inputs with the newer all-index annihilation receipts. A successful specialized
minimality exclusion can transfer back with the appropriate endpoint and
sequence conditions; a factor seen only after specialization does not itself
provide a generic factor.

CRT could assist unknown-factor discovery only after a genuine modular factor
algorithm exists, together with consistent factor-class matching, rational
gauge normalization, bad-prime and rank handling, and a generic exact product
check. Different specializations may introduce extra factors or change family
representatives. Positive exact reconstruction alone cannot certify that all
generic factors were considered. The current known-divisor CRT machinery is
valuable reusable arithmetic, but it supplies none of those missing completeness
requirements by itself.
