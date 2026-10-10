# Matched residual and matrix timings

Run with:

```sh
sage -python twobridge/benchmark_residual_vs_matrix.py --repeats 3
```

Both algorithms start from the same exact, unreduced peripheral diagram
evaluations and independent slide reconstructions already in the append-only
skein database. The direct algorithm converts those evaluations to the annular
colored basis and uses combined skew Horner reduction. It never constructs or
reads a longitude matrix. The matrix algorithm reduces every action column,
constructs the longitude matrix, extracts its first cyclic relation and checks
it against the stored operator. Both work over Q(t,M).

These timings measure the algebra after diagram evaluation, not cold
end-to-end fusion evaluation. The colored inputs are obtained by triangular
conversion of existing exact cable evaluations; no new 5_2 fusion evaluation
is claimed. Sage startup, shared input loading and conversion, extra inverse
identity checks, final independent comparisons, exports and database writes
are outside the timed sections. Runs are sequential, with alternating method
order; no competing benchmark workers are launched.

Three trials on October 10, 2026, produced these median seconds:

| Knot | Direct residual | Matrix plus cyclic relation | Direct / matrix |
|---|---:|---:|---:|
| 4_1 | 0.3751 | 0.2114 | 1.77 |
| 5_2 | 2.1892 | 1.7140 | 1.28 |

Shared input preparation took 0.1941 seconds and 1.3888 seconds respectively.
In this implementation the direct method is slower for both knots. Avoiding
the matrix does not ensure lower symbolic cost: Horner reduction carries the
stored operator's rational coefficients through each combined slide
reduction, whereas matrix columns can be reduced before those coefficients
are introduced. This is an explanation of the observed algebraic workload,
not a general complexity theorem or an asymptotic scaling claim.

Both exact direct residuals vanish: (0,0,0) for stored revision 336 of 4_1,
and (0,0,0,0) for revision 342 of 5_2. Each freshly constructed matrix equals
the independently stored matrix, which is read only after the timed methods.
Increasing the stored constant coefficient by one produces (1,0,...,0) in
each direct calculation. The 5_2 mirror transport applies to the entire
geometric longitude formula, including its explicit t and meridian factors.

The complete timing receipt, source hashes, input content addresses, operator
revisions and exact Horner coordinates are saved in
`aj/data/skein_residual_matrix_benchmark_f65b3818fecb40ea.json`.
Each measurement is also appended as a database event. Repeated invocations
preserve earlier measurements rather than replacing them.
