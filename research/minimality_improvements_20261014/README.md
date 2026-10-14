# Minimality improvements review — 14 October 2026

- [Independent mathematics, computer-science and architecture audit](CROSS_DISCIPLINE_REVIEW.md)
- [Known-divisor division and evaluated-Casoratian benchmarks](CRT_BENCHMARK_REVIEW.md)
- [Symbolic-prime Casoratian benchmark](SYMBOLIC_CRT_BENCHMARK_REVIEW.md)
- [Recommended implementation order](IMPLEMENTATION_ORDER.md)
- [Reviewed production source hashes](REVIEWED_SOURCES.json)
- [Reproducer for the confirmed prime/GCD failure](probe_prime_gcd.py)

The authoritative benchmark receipts are
`benchmark_receipt_e45dc61ed746d82c.json` and
`symbolic_crt_receipt_af556ffbc867e7b4.json`. Earlier development receipts are
retained separately. All timings include the stated exact verification, with
storage and initialized-runtime boundaries distinguished explicitly.

The 8_11 mechanism is known-divisor reconstruction, not complete unknown-factor
search. Small benchmarks favor optimized exact division; symbolic-prime
Casoratian reconstruction avoids the evaluated builder's dense interpolation
cost and is competitive with optimized exact dependence. This does not prove a
large-input crossover or factor-finder completeness.

Production implementation sources were not changed. The stopped 4_1 search
and larger-knot jobs were not restarted. The audit includes one confirmed CRT
prime-limit crash and two conservative workflow failures, as well as reusable
annihilation-certifier arithmetic and the existing numeric-q exclusion route.

Final byte-verified source snapshot: [source_snapshot_a15c6fd07059d42d.zip](source_snapshot_a15c6fd07059d42d.zip).
