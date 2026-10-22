# Minimality certificate algorithm

The source-level scope is the one in `minimality/CORRECTNESS.md`: valid input
annihilation and anchors, exact coefficient operations, and complete search
theorems for the selected backend. The result concerns sequence germs and
minimal E-order. E is forward shift, Q multiplies by q^n, and EQ = qQE.

## General theorem

The inputs are an operator and a sequence, with no knot parameter. In Lean,
`accepted_minimal` quantifies over an arbitrary field `K`, generic `q : K`,
`f : ℕ → K`, and initial and final operator states `S` and `B`. Its statement is:

```
f has nonzero germ
S annihilates f from S.start
run f next S = minimal B
────────────────────────────────────────────────────────────────────
B annihilates f from B.start
every R of order less than B.order with R f = 0 is zero
ann(f) = span {B.operator}
```

The decision function has type `(S : State q) → Decision f S`. In particular,
its factor exclusions and reduction windows refer to that same `f`; they
cannot be supplied as certificates for an unrelated sequence. Annihilation of
the initial state is a hypothesis, not a conclusion of the minimality checker.
Supplying it already makes `f` q-holonomic; no knot or Jones-specific property
is used. The specialization branch additionally uses the stated coefficient
and specialization hypotheses of `OrderCheck.specialize`.

`JonesRec.Ore.Minimization.accepted_minimal` proves that every accepted result
of `Minimization.run`:

* still annihilates the original sequence from its recorded starting index;
* has no nonzero annihilator of smaller order;
* generates the sequence's entire annihilator left ideal.

This is a theorem for arbitrary accepted certificate runs, not a list of knot
examples. `Reduction.sound` derives each new annihilator from a checked Ore
identity and a finite zero window; the new annihilation statement is not an
input field. `covers_sound` requires every order below the final order, so a
partial or duplicated exclusion table cannot certify minimality.

`Minimization.calls_le` bounds the number of certificate decisions by the
initial order plus one. The recursion decreases the actual E-order at every
reduction; there is no arbitrary iteration cap. External adaptive discovery
is outside this termination theorem, as already distinguished in the
informal proof. An unresolved decision or incomplete table returns unresolved.

## Reused mathematics

The central Garoufalidis–Koutschan arguments are already proved in this
repository, so this assembly adds no literature axioms:

| Mathematical step | Existing Lean result |
| --- | --- |
| Minimal annihilator right-divides any annihilator | `rightDvd_of_minimal` |
| Excluding proper right factors proves minimality | `no_lower_of_no_rightFactor`, `ann_eq_span_of_no_rightFactor` |
| Generic-to-rational specialization | `no_rightFactor_of_spec` |
| Classical divisor/order restriction | `rightFactor_order_dvd_eps` |
| Universal minor identity proves the Casoratian equation | `extPowAnn_of_vec` |
| Right factor gives a first-order Casoratian factor | `extPow_rightFactor_casCoeff` |
| Nonzero-cofactor order reduction | `not_smul_of_leftFactor_noRightFactor`, `not_smul_of_leftFactor_extPow` |
| Adjoint converts left factors into right factors | `Adj.adj_mul`, `Adj.adj_rightFactor` |
| Plücker coordinates determine the normalized factor | `Sys.plOp_pl` |

The reference is Garoufalidis–Koutschan, *Irreducibility of q-difference
operators and the knot 7_4*, §§4 and 6,
<https://arxiv.org/html/1211.6020>. Their L and M are our E and Q.

## Cyclic observation branch

`MinimizationCyclic.lean` closes the scalar-to-factor connection used by
`factors.cyclic_lift`:

1. `factor_observations` derives the observations of any hypothetical right
   factor from its Plücker vector. They are exactly the scalar ratio sequence.
2. `lift_eq_factor` uses injectivity of the checked observation matrix to
   identify the reconstructed vector with that entire Plücker vector.
3. `cyclic_candidate_excluded` justifies the three negative outcomes:
   failed invariance, failed decomposability, or a nonzero residual of the
   reconstructed factor. The last uses `Sys.plOp_pl`, not scalar agreement
   alone.
4. `OrderCheck.cyclic` combines the universal Casoratian identity, complete
   scalar factor list, unique lifts, and these rejections into an exclusion
   for the original operator. This plugs directly into `Minimization.run`.

Noncyclic observations are not silently declared complete. The runtime's
unresolved outcome remains unresolved.

## Finite families and residual decisions

`FamilyCover` expresses backend completeness up to nonzero left scalars. Its
list is finite, but each member can have an arbitrary parameter type; this
retains the full rational/projective family rather than one representative.
`family_reject_of_common_multiple` proves the direct-family rejection rule.
`OrderCheck.adjoint` supplies the complementary-order interface.

`zeroWindow_correct` proves both directions of the Boolean residual decision,
using the established residual recurrence and both endpoint regularity
conditions. `residual_ne_zero` derives the negative witness from an exact
identity valid for every sequence, the input recurrence, and one nonzero value
past the trailing singularities. `normalize_iff` and `remove_shift_iff` cover
the initial scalar and E-power normalization.

Complete backend search is an explicit algorithmic theorem input. Neither a
saved `complete` string nor successful checks of returned factors prove that
the list omits none. The algorithm assembly does not add an assumption that
its output is minimal; it derives that conclusion from the individual
certificates. Existing classical, curvature, and system theorems can supply
the structural exclusion constructor.

## Source correspondence and checking

`minimality/correspondence.json` records 21 reviewed operation mappings.
`python3 lean/gen/check_minimization.py` verifies their AST fingerprints and
the presence of the mapped Lean declarations. This guards the reviewed
source correspondence against changes; it does not verify interpreter
execution or establish a backend's completeness theorem.

The notebook interface reflects this dependency as
`P(f).certify_minimality()`: the applied object retains both operands and the
minimality call assumes annihilation. `P(f)(n)` still evaluates the residual.
The interface's earlier operator-only method was a presentation error, not
the type of the Lean theorem.

The source review on 2026-10-21 also checked two additions made for the evidence
display: `adjoint_class` now records its already computed residual operators,
and `numeric.run` retains its already computed classical factorization.
Neither change alters factor decisions, residual calculations, reductions, or
acceptance. Their reviewed operation fingerprints have been updated.

Compile with:

```
cd lean
lake build JonesRec.Ore.Minimization JonesRec.Ore.MinimizationCyclic
```

Both files print their principal theorem dependencies for an axiom audit.
The source correspondence and kernel check are separate checks with separate
claims; no AST hash is used as a substitute for a mathematical proof.
