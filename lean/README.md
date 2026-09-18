# Lean formalisation

What the Python test suite can check is finitely many colours; what this directory adds is the quantifier.
`skein/test_identities_exact.py` verifies the engine's arithmetic identities symbolically over `ℚ(A)` for colours 1
to 10, which makes each one a theorem for those colours. The statements here are proved for **every** colour, by
induction, with Mathlib as the ambient library.

* `JonesRec/QuantumInteger.lean`
  * `qint_mul_eq` — the balanced sum the engine uses really is `(A^(2n) - A^(-2n)) / (A^2 - A^(-2))`, for all `n`
    (a telescoping sum).
  * `qint_rec` — the three-term recursion `[n+2] = (A^2 + A^(-2)) [n+1] - [n]`, for all `n`.
  * `twist_mul_inv` — a crossing and its reverse are inverse, for **all** labels, so the framing factor is a unit.
  * `kink_eq_twist_inv` — the kink factor `(-1)^n A^(n(n+2))` that the stabilisation check measures is exactly the
    inverse twist in the trivial channel, for all `n`.

All of them depend on nothing beyond Lean's three standard axioms; the file prints its own `#print axioms` at the end.

## Building

Mathlib is not vendored. `.lake/packages` is a symlink to an existing built copy
(`~/Projects/Witness/lean/.lake/packages`, Lean v4.32.2), so nothing is downloaded or rebuilt:

    cd lean && lake env lean JonesRec/QuantumInteger.lean

If that copy moves, repoint the symlink or run `lake exe cache get` against a fresh Mathlib of the same revision.

## Directive

Mathlib constructs are preferred over bespoke ones, and published mathematics may be assumed rather than rebuilt: the
Kauffman–Lins recoupling theory is taken as given, and what is formalised is the arithmetic this implementation rests
on, where the induction is the whole content.
