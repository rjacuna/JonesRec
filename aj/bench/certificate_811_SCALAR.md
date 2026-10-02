# Actual 8_11 scalar certificate checkpoint

The target remains `out/qholo/8_11_ahat.json`, order13,457100terms,
SHA256 `519d965781e0b759779bf7441195fb1c772c1f720234c913b773ef84d55c3b41`.
The source is the actual four-strand plat `[2,2,-1,2,2,-1,-1,2]`.
No surrogate recurrence or annihilation premise is used by these searches.

## Completed mathematical computations

- The exact first scalar axis reduces all14 color columns over QQ(v,N,X2).
- The second axis retains a shared coefficient DAG:5016nodes,332rational
  leaves,28 exact QQ(v,N) initial-source polynomial identities. Twelve
  comparisons with expanded reductions are specialized modular diagnostics.
  Its rewrite provenance is the exact generic two-row pole identity.
- The third axis uses an eight-coordinate ambient remainder chart. This is
  an upper bound, not a proof of rank8 or a minimality assertion.
- The generic zero-orbit flux `C*(1/X3-1/(v²*N²))` has64 exact coordinate
  identities; its zero-pole constraint has rank6/admissible dimension2.
  The portable identities are separately kernel checked by root's d06a3f7.
- Small exact matrix profiles record why each moving-pole inverse contributes
  `X3/(v²*beta*X3-1)`. The source gauge cancels the distinct positive-N poles;
  the carried X3 cancels the 1/X3 residue factors. The full DAG induction
  and actual support regularity remain explicit formalization obligations.
- All14 third-axis defect columns are normalized exactly over QQ(v,N).
  Their normalized denominators have at most five monomials and mass16.
  Square-variable normalization uses checked even exponents; output returns
  to the original QQ(v,N). Per-column checkpoints preserve completed work.
- All32 fixed scalar target coefficient conditions are **exactly zero over
  characteristic zero**. The verifier clears one common denominator and
  checks the integer numerator sum through an injective Kronecker map into
  ZZ[T]. This is neither finite parameter sampling nor modular acceptance.
  The original a_r and removed color gauge gamma_r are retained explicitly.
  Adding1 to a0 in memory is rejected by exact condition0.

## Target circuit budgets and portable data

The variable convention is W=v²,H=N². All32 numerators have degree at most
[1546,227] and conservative integer L1 budget at most165bits. Kronecker
stride1547 exceeds the W-degree. The common denominator has746monomials
and degree[1311,211]. The exact all32 replay took23.57s before final artifact
serialization. There are541 shared numerator-factor leaves. Portable
rational provenance additionally includes the original denominators,
yielding990 leaves,2935025monomials,25.7MB compressed JSON.

`axis3_target_integer_circuits_portable.json.gz` uses schema
`JonesRec.scalar_target.integer_circuit.v1`. Each condition is the sum of
14 products of five leaf references. A leaf's `sparse_horner_H` groups are
`[H exponent, descending [W exponent, signed integer coefficient] terms]`.
`rational_clearing_provenance` retains operator/gauge/source numerator and
denominator IDs, local denominator IDs and the common denominator.

## Reproduction from the saved first-axis input

```sh
sage -python aj/bench/certificate_811_axis2_circuit.py --colors 14
sage -python aj/bench/certificate_811_axis3_connection.py
sage -python aj/bench/certificate_811_axis3_zero.py
sage -python aj/bench/certificate_811_axis3_profile.py
sage -python aj/bench/certificate_811_axis3_circuit.py --colors 14
sage -python aj/bench/certificate_811_axis3_normalize.py --colors 14 --square-parameters
sage -python aj/bench/certificate_811_axis3_target.py --conditions 32
sage -python aj/bench/certificate_811_axis3_target_portable.py
```

Artifacts/logs live in `out/holonomic_source/parallel_811/`. Existing expanded
prefixes are preserved; obsolete paused expansions were terminated rather
than restarted. Initial normalization retained large intermediate fractions
and peaked around14GB; the current normalizer releases DAG values after their
last use and retains only output roots, preserving checkpoint semantics.

## Explicitly unfinished

These computations concern scalar component0. They do not certify that the
stored operator annihilates the full16-state network or the Jones sequence.
The target circuits have not yet passed the kernel checker. The remaining
15 triangular state equations, source-to-circuit induction, all actual
parameter denominator guards, lower and created upper faces, shifted-color
support, and final finite-sum assembly remain necessary. Scalar closure alone
must not be reported as AnnAll. Failed finite ansätze do not prove
nonexistence; homogeneous scalar freedoms must be retained when lifting.

## First triangular lift after this checkpoint

Coordinate1 changes only the last source vertex, from Z to its top state.
The first two scalar quotient directions remain valid. Its exact diagonal
and cross ratios against coordinate0 are

```
D11 = v² (X3-v²*N²) (X3-1/(v⁴*N²))
D01 = -v⁸*N⁴*X3*(X3-v²*N²)/(v⁶*N⁴-1)
```

The prior degree6 three-variable ansatz, retaining all898 scalar homogeneous
directions, is inconsistent (rank2718/augmented2719); this is only an ansatz
failure. A source-derived quotient computation succeeds instead. It removes
12 negative-N and12 positive-N poles. Positive flux poles lie strictly above
n+1; their final shifted pole at v²N² cancels against the diagonal connection
zero. The residual connection tends to v^-2*I at infinity, so a linear flux
term is necessary. Omitting that term falsely makes the residual ansatz fail.

At GF1000003,v2,N3, with X3 still formal, the corrected336×272 system is
consistent with rank272 and an exact coupled rational identity. Its flux
simplifies to C_L*(X3-v²N²)+C_Z*(1/X3-1/(v²N²)); all upper values vanish.
The corresponding QQ(v,N) universal map has128 exact coordinate identities,
10 admissible parameters (8 linear plus2 zero-orbit), rank10, and an exact
10×10 residual inverse. `component1_residual_portable.json` preserves128
cleared polynomial identities, maximum degree[20,12,0,0,3], coefficient
height12, L1mass282. Neither these universal identities nor the fiber result
complete the fixed-target characteristic-zero component1 proof or AnnAll.
