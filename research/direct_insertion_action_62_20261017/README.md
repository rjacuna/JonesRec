# Direct nine-dimensional insertion action on 6_2

The action can be derived without expanding any of the 12,870 boundary states.
Fresh initial projection into that action has **not** been solved by this
experiment. The fast U/V run reuses certified projected moments from the
previous computation. This distinction is essential to the comparison.
No baseline evaluation or AWS operation was run.

## Direct construction

`check_cut.py` compiles the saved marked peripheral geometry into a Morse word
and follows only strand colors up to the core cut. For both U and V it verifies
exactly eight exterior spin-half strands, with the existing geometric
straightening and perturbation checks. It constructs no skein frontier.

The admissible exterior weights give shifts r=-4,...,4. Over the Laurent
extension y=-(s+s^-1), the insertion roots are

    lambda_r = -(A^(4r)*s + A^(-4r)/s).

Pairing opposite shifts gives the degree-nine polynomial over Q(A)[y]:

    chi(z)=(z-y) product_(r=1..4)
      [z^2-(A^(4r)+A^(-4r))*y*z+y^2+(A^(4r)-A^(-4r))^2].

`direct_action.derive(8)` constructs its nine-dimensional companion directly.
It checks all nine roots exactly in a Laurent polynomial ring, their
distinctness, and the companion characteristic polynomial. This uses the
existing geometric fusion/encircling rule; the elementary root checks alone
are not a new proof of that rule. The earlier full-boundary identity and
nine-channel minimality witness remain corroborating saved certificates,
but their 12,870-state tensors are neither read nor reconstructed here.

In coordinates (f_0,...,f_8), insertion is

    (f_1,...,f_8, -sum_(k=0..8) chi_k*f_k).

The shift here is the forward insertion shift E. Q retains the convention
of multiplication by q^j, so E Q = q Q E. z above is a polynomial variable,
not an alternative name for Q.

## Projection reuse and scope

The saved `reverse/initial_states.json` contains nine already-contracted
moments for each of two peripheral slopes, rather than boundary matchings.
`run.py` reads only this approximately 948 kB file, applies the previously
certified mirror/slope conversion, and embeds the moments in the direct action.
It does not use reference matrices to fit the action or coordinates.

`projected_state.json.gz` is a portable 147 kB capsule containing the corrected
nine coordinates for U and V, their provenance, and the costs already paid
for their original construction. It avoids retaining a 192 MiB tensor archive
merely to reuse this particular projected state. The larger archive remains
available separately as proof/recovery evidence.

This **amortizes** the prior projection. It does not prove that a fresh knot's
coordinates can be obtained without boundary-state expansion. The knot-specific
coordinates contain information absent from the universal nine-state action.
One must not subtract the original 635-second construction from a hypothetical
cold run while retaining its projected result at zero cost.

## Exact checks

* All twelve generic U/V polynomials equal the saved independent polynomials.
* All 72 reduced matrix entries equal the saved U/V matrices.
* Powers 9 and 10, beyond the nine cached seed moments, agree for both U and V
  with the saved independent fusion-channel witness at boundary sector (7,7,8).
  These four tests are exact in A, not floating-point samples. Their overall
  framing scalar is calibrated at j=0; the higher powers are then checked.
* The latter are specialized-sector checks, not independent generic polynomial
  verifications of powers 9 and 10. Generic all-power correctness additionally
  uses the saved insertion theorem and the direct companion construction.

## Measured costs

| Work | Seconds |
| --- | ---: |
| Direct action, nine root checks and characteristic polynomial | 0.053737 |
| Read/convert saved projected moments | 1.283674 |
| Generate eleven columns per side | 0.567753 |
| Twelve generic polynomials and 72 matrix-entry checks | 0.749725 |
| Main measured work, including serialization | 2.742082 |
| Additional fresh geometry-only cut check | 0.217860 |
| Additional exact higher-power checks | 0.854824 |
| Sum of measured in-process work | 3.814766 |

The main fresh process takes 5.26 seconds including Sage startup and peaks
at 325,713,920 bytes (310.625 MiB) according to macOS `time -l`. The additional
checks run in separate Sage processes; their startup times are not included
in the 3.815-second sum. The higher-power check peaks below the main process.
The main process internally recorded 325,435,392 bytes; the external larger
measurement is used for reporting.

The previous method spent 634.978 seconds constructing/certifying the expanded
observable action, then 217.471 seconds projecting. Its complete staged cost
was 887.741 seconds with 4.411 GiB peak RAM. Those are cold-work measurements;
the new full U/V timing is **cache-assisted**, so their ratio must not be
advertised as a fresh-computation speedup. The 0.054-second direct algebraic
construction itself is new work and needs no projection cache.

The saved current-evaluator baseline remains 125.311 seconds with four workers
(excluding slide evaluation). It was not rerun. A fair comparison against it
requires a method for computing fresh projected coordinates, still outstanding.
