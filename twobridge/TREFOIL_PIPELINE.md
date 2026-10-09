# Trefoil relative-skein reconstruction prototype

The trefoil pipeline computes the full quantum peripheral columns and the
oriented 2 by 2 longitude matrix over Q(t,M), rather than only a Taylor jet.
It uses b(3,1), skein meridian x=-(M+M^-1), q=t^-4, and basis 1,y.
The semilinear longitude is D sigma with sigma(M)=t^-2 M. Its inverse is
T sigma^-1. Both compositions are checked exactly over Q(t,M).

Run from the repository root:

```sh
sage -python twobridge/trefoil_pipeline.py --compute --check
python3 twobridge/test_skein_store.py
sage -python twobridge/test_trefoil_pipeline.py
```

The permanent store is `out/skein_longitude.sqlite`; `--db PATH` selects a
different store, including a shared SQLite database. Its table names are
prefixed `skein_`. The matrix is also exported to a content-addressed JSON
file under `aj/data/`. Existing exports are compared and never overwritten.

## Mathematical stages

1. `annular_basis_matrix` expresses S_j(y), the annular Jones--Wenzl basis,
   in powers of y using S_0=1, S_1=y, S_(j+1)=y*S_j-S_(j-1).
   The basis change is integral unit triangular. For the rank-two trefoil
   module the colored basis is exactly 1,y. Tests check the basis change
   through color 13, but the trefoil action itself only exercises colors 0,1.
2. The compiler converts actual framed slide and peripheral polygons into
   crossing/winding graphs, removes puncture-preserving R1/R2 configurations,
   and chooses a frontier order. Elementary braiding is derived from KL
   fusion channels 0,2: P_0=e/Delta_1 and P_2=I-P_0. The existing exact
   twist and 6j functions give the braiding and F-move identities. The
   contraction backend lowers these elementary channels to shared TL
   connectivities, retaining all essential-loop variables x,x',y.
3. The two slide rows are evaluated independently, with each basis insertion
   present. Their leading terms are -t^7*y^2 and -t^11*y^3. Reduction cancels
   the largest y degree. It does not multiply one slide relation by y.
   Only after evaluating relative skeins do we identify x'=x. The two
   peripheral slopes give U,V; surface framing corrections are included.
   With mu=-M, D=(t*V-mu^-1*U)/(mu-mu^-1), and T=U-D. Dividing D by
   -(t^-2*M-t^2*M^-1)/(M-M^-1) gives the reduced Jones normalization E.
4. For each diagram, a positive majorant contraction proves a Laurent
   exponent interval and an integer coefficient bound, without assuming
   a candidate's support. Finite-field evaluations retain polynomial
   coordinates in x,x',y. Laurent interpolation uses the proven interval
   and two additional held-out points. CRT combines the union of supports,
   continues until modulus > 2*bound, and checks reduction to every residue.
   No stabilization heuristic is used as a certificate.

At t=-1 the characteristic polynomial of D is

```text
(L+1)*(L-M^-6).
```

The corresponding reduced forward longitude has classical eigenvalues
1 and -M^-6. This pins the orientation of this b(3,1) calculation explicitly;
the knot name alone is not used to choose an orientation or mirror.

## Persistence contract

- Objects are content addressed; bindings identify input, diagram, finite-field
  evaluation, frontier layer, interpolation, CRT stage, matrix, or milestone.
- Updates and deletes are refused by database triggers. Insert guards also
  prevent `INSERT OR REPLACE` from bypassing the delete guards on external
  SQLite connections with recursive triggers disabled.
- Identical work is reused. Conflicting content for the same binding raises.
  There is no mutable latest-result pointer. Producer attempts are separate
  append-only events carrying commit and source hashes.
- Workers commit complete frontier snapshots during a computation. A snapshot
  is self-contained and transactionally complete; a later numbered snapshot
  does not claim earlier independent blocks exist. CRT snapshots list their
  residue dependencies and are also resumable.
- Shard merging preserves mathematical bindings and imported execution events.
  Repeated merging adds no duplicate mathematical records; conflicts raise.
- Milestones 0,1,2 contain exact truncations modulo h,h^2,h^3, h=t+1, of the
  full verified matrix. Partial smoothing sums are never labeled Taylor jets.
- A development run with a reversed framing-correction exponent remains in
  the database. An appended failed-verification record names the correction
  and the replacement run. Its unframed reconstructed diagram data remain valid.

Tests deliberately interrupt a frontier and a CRT reconstruction, resume both,
and verify zero-work replay of a completed task. They exercise concurrent
writers, duplicate results, conflicting results, shard merging, and SQL
immutability. All eight actual trefoil diagram reconstructions are compared
with the independent exact-coefficient bracket evaluator. Existing KL exact
identity tests also pass for colors 1,2.

## Scope

This is a complete trefoil data path with exact checks. It does **not** yet
provide general high-color bundle-to-bundle compression: F-moves are not used
to keep an arbitrary peripheral tangle in a globally colored fusion basis.
The production evaluator still contracts a shared connectivity frontier,
whose width can be prohibitive. The trefoil has rank two and cannot establish
that the same backend will handle the rank-fourteen 8_11 problem.

No full quantum 8_11 matrix, universal Jones annihilation statement, or Jones
minimality theorem follows from this test. The existing first-order 8_11
calculation is unchanged.

## Localized obstruction calculation

Run `sage -python twobridge/trefoil_obstruction.py`. Work over the regular
local coefficient ring R=Q(M)[t]_(t+1), with h=t+1. For the empty-link
vector v=(1,0), the two-column matrix C=[v,D*sigma(v)] has determinant

```text
t^4*(t^4-M^4)/(M^4*(M^2-1)).
```

Its specialization is -(M^2+1)/M^4, a nonzero element of the residue
field Q(M). Thus the determinant is a unit in R. The script checks both
inverse identities for C and that C and C^-1 have no pole at t=-1.
Consequently v and its longitude image form an R-basis of S. Both lie
in the regular boundary image N, so N=S. In particular S/N=0 and
(S/N)[h]=Tor_1^R(R/(h),S/N)=0. The obstruction theorem then gives equality
between the specialized kernel and the image of the original kernel.

For the reduced forward action E the script also computes its second
semilinear iterate, expresses it in v,E*v, and specializes the resulting
monic relation. This gives g=(L-1)*(L+M^-6), equal to the classical reduced
A-polynomial in these conventions. Hence the extra factor g/A is 1.
This is a minimum-order peripheral-module relation, not a claimed proof
of minimum colored-Jones order.

The conclusion is meridian-localized. The specialized determinant vanishes
at M^2=-1, so this argument does not establish vanishing of the unlocalized
obstruction at every exceptional meridian value.
