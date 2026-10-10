# Exact formal fused residual for 4_1

The stored operator (revision 336, order three) kills the empty skein exactly
over Q(t,M), using formal relative colored evaluation and skew Horner reduction.
No longitude matrix, numerical probe colors, numerical samples, or fitted
peripheral recurrence are input to this calculation.

```sh
sage -python twobridge/figure_eight_formal_residual.py
sage -python twobridge/test_relative_fusion.py
```

The independent handle-slide diagram reconstructions from the previous 4_1
run are reused. On a fresh checkout, generate those inputs with the existing
`figure_eight_pipeline.py` first. The new residual export includes those raw
reconstructions, the six formal colored kernels, the unchanged stored
coefficients, and all three Horner reductions, so its algebraic data are not
only references into the local database.

## Formal relative fusion

The source basis 1,y,y^2 becomes S0,S1,S2 with y^2=S2+S0. A color-two core is
one colored curve. Each crossing is evaluated through its admissible fusion
channels, weighted by the braiding eigenvalue and Delta/theta normalization.
For the color-one/color-two crossings, the eigenvalues are actually computed
by nontrivial KL 6j changes of basis on the channel-two summand of 1 tensor 1.
They agree exactly with the independently specified KL twist formula.

Local colored morphisms are then expressed in TL matching coordinates and
contracted with a shared connectivity frontier. Essential loops retain their
formal x,xprime,y values; only contractible loops become -t^2-t^-2. The final
colored outputs have Laurent coefficients, despite intermediate projector
denominators. The algorithm never builds a cable crossing diagram or assigns
numerical values to the puncture variables.

This is a hybrid fusion/frontier evaluator, not a global colored fusion-tree
algorithm. It unfolds bundled ports into local TL matching coordinates. That
distinction matters for potential high-color scaling; success here does not
establish a practical rank-fourteen 8_11 computation.

## One operator expression

After relative evaluation, identify xprime=x and substitute
x=-(M+M^-1). Use the already established outward boundary convention and
surface-framing corrections. The reduced forward action is T=E sigma with
sigma(M)=t^-2 M. Individual reduced longitude columns are never constructed.

For Ahat=sum_j a_j T^j, define

```text
u3 = sigma^(-3)(a3) empty
u2 = T(u3) + sigma^(-2)(a2) empty
u1 = T(u2) + sigma^(-1)(a1) empty
u0 = T(u1) + a0 empty.
```

Then u0=Ahat empty, with the correct noncommutative ordering. Each step
evaluates the shifted colored linear combination, forms one combined
unreduced polynomial in y, and reduces it by the separately evaluated slide
rows of degrees 3 through 6. It never assumes those rows form an ideal or
obtains a higher row by multiplying a lower row by y.

The necessary three core colors are still evaluated separately inside each
superposition. Their unreduced relative polynomials are cached. This avoids
the full longitude matrix, not all individual channel evaluations.

## Evidence and limitations

The exact final residual is (0,0,0) over Q(t,M). The first fresh symbolic run
took about 2.2 seconds after Sage startup, with the existing slide inputs;
cached replay took about 0.6 seconds.

Tests check JW idempotence, trivalent norms, and the 6j-derived braiding.
All six formal U/V insertion kernels agree with independent exact uncolored
cable brackets before identifying xprime=x. The tests prohibit reads of
matrix/comparison bindings during the residual calculation, replay an
intermediate full frontier checkpoint, and change the stored constant
coefficient by one: that last run gives (1,0,0).

All diagrams, complete frontier snapshots, kernel results and reductions
use content-addressed append-only SQLite records. Earlier numerical probe
experiments remain preserved and separate.

With the established peripheral-to-Jones interpretation and normalization,
the exact empty-skein identity gives all-color Jones annihilation. This is
an exact Sage calculation, not an end-to-end Lean proof. Jones minimality is
not asserted by this calculation.
