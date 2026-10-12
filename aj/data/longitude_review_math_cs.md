# Mathematician/computer scientist review — 2026-10-13

Independent read-only review of commit 2a494260, `certify_knot.sage`, its
regressions and transitive mathematical/evaluator dependencies. No jobs or
code changed by the reviewer.

The reviewer prefers the direct longitude route mathematically. Given genuine
geometric inputs and the stated normalization, exact stored A(empty)=0 implies
A J=0 by gluing/evaluation. This needs neither equality of peripheral and Jones
ideals, cancellation of a left factor, nor finite-color extrapolation. No flaw
was found in this core sufficient argument. Valid slide relations and exact
reductions suffice; independence of the basis is stronger than needed here.

## Priority findings

1. **Operator schema validation:** `twobridge/certify_knot.sage:130` selects
   shifts only from zero to the declared order. `annihilation_inputs.py:21`
   reads order/coefficients without checking their consistency. Malformed rows
   outside this interval are silently dropped. Validate row shape, integers,
   nonnegative shifts, and actual maximum shift versus declared order before
   checking or constructing geometry. This is not evidence the five current
   certificates checked truncated operators.
2. **Ambiguous handedness:** `certify_knot.sage:53` tests both mirrors and
   chooses the first match. Reciprocal J(2) alone does not prove amphichirality
   or identify all colored Jones values with the mirror. Independently known
   amphichirality or trusted convention data must justify ambiguous matches.
   Do not choose the mirror by fitting the stored recurrence.
3. **Column scheduling:** lines 97–99 evaluate independent U,V and slide
   columns sequentially. The workers option reaches frontier batching rather
   than the independent-column scheduler. Existing small-knot benchmarks
   favor column parallelism; enormous simultaneous frontiers can still make
   memory pressure worse.

## Trusted premises and consistency checks

The code independently evaluates required slide insertions, checks triangular
unit pivots, computes framing separately, checks both semilinear inverse
identities, transports both t and M on mirroring, and checks denominator
regularity at every positive color. These are useful exact safeguards.

SnapPy supplies knot identification and parameters. The Le polygons/slides
must faithfully represent the marked peripheral geometry. SnapPy peripheral
words are retained as metadata, not used to verify those polygons. A polygon
perturbation certificate checks embedding safety, not slope identification;
inverse identities likewise do not independently identify a slope. These
geometric premises remain explicit inputs, as documented.

## Ready optimization to benchmark

Identify xprime=x during **coefficient arithmetic**, instead of after full
contraction. The ring map

    t^e x^a (xprime)^b y^d -> t^e x^(a+b) y^d

commutes with every addition and multiplication in the evaluator. Apply it
to loop/simplification factors and every coefficient update, preserving the
entire connectivity and winding state. This can merge terms and cancel
coefficients earlier. It does not justify collapsing geometric punctures or
discarding winding labels, and need not reduce connectivity state count.

Use a separately versioned backend and regress full U,V, slide/framing data,
checkpoint/resume and exact certificates. Its speedup is currently unmeasured.
The current engine still explicitly updates every connectivity state and its
sparse coefficient polynomial; full longitude adds V rather than removing
the expensive U contraction.

Compact representations and fewer frontier copies are ready engineering
directions. Lazy requested-column closure is sound but may become dense.
Improved contraction trees, colored/JW compression and compact marked
four-plat tangles remain research directions without a demonstrated generic
speedup. CRT changes coefficient arithmetic, not connectivity width. Preserve
negative benchmarks; fewer reported states alone do not establish speed.
