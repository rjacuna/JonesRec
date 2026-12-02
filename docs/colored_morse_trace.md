# Exact colored Morse traces

`punctured_fusion.evaluate(..., trace=FusionTrace())` records the arithmetic
performed by the fusion-tree evaluator. The ordinary `(value, stats)` result
is unchanged. Tracing always replays the complete word, even if the supplied
checkpoint store contains a later frontier.

```python
from fusion_trace import FusionTrace
from punctured_fusion import evaluate

trace = FusionTrace()
value, stats = evaluate(diagram, [1], 2, 2, 0, trace=trace)
trace.write_json('calculation.json')
print(trace.text())
```

Run with `sage -python` and put `twobridge` on the Python import path. Here
`diagram` is a dictionary returned by `compile_morse`; `[1]` assigns color 1
to its moving component, and `(2,2,0)` specifies puncture colors and total
fusion channel. Each step records the input and output boundary colors,
every source and target labeling, evaluated recoupling and twist factors,
their product with the incoming coefficient, and the summed accumulator.
Rejected cap channels and cancelling crossing contributions are retained.
The trace checks that its summed contributions equal the evaluator output
at every step.

For a serialized diagram, the pretty printer writes JSON, text, and a
standalone LaTeX report:

```sh
sage -python twobridge/trace_morse.py word.json \
  --colors 1 --punctures 2 2 0 --output out/calculation
```

In reports, the internal Kauffman variable `A` is printed as `t`.
`F(a,b,i,c,d,j)` lists the six arguments of `KL.recouple` in that order;
the following rational function is its evaluated value. `R(a,b,c,sign)`
is the evaluated crossing eigenvalue and `Delta(a)` the evaluated loop.
These are fusion labels; basis-loop insertion remains denoted by γ.

The adjacent AJ project contains `scripts/trace_trefoil_morse.py`. It
compiles the geometric left and right trefoil slide closures, verifies
their words against the displayed manuscript words, then emits all 34
steps at colors `(2,2,0)`. It also checks the final values against the
slide polynomials at eight admissible color pairs.

For the existing symbolic-color backend, use:

```sh
sage -python twobridge/trace_morse.py word.json --colors 1 \
  --symbolic --output out/symbolic-calculation
```

This keeps the puncture colors `(a,a)` and total channel `2b` formal, with
`u=t^a`, `v=t^b`. Affine labels are printed as `a-1`, `a+1`, `2b`, etc.,
and coefficients are evaluated rational functions of `t,u,v`. It uses the
same `generic.serial_step` as the symbolic production evaluator; the
optional observer checks every transition sum. The mode currently uses
fundamental moving strands, matching that backend's existing scope.

The equal-puncture specialization corresponds to `alpha'=alpha`. The
recovery theorem for independently colored punctures recovers the full
polynomial in `alpha,alpha',gamma`; this mode recovers the specialization
by exact Laurent character descent, not by sampling integer colors.
