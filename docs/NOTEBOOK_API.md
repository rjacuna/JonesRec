# Sage notebook interface

Install the interface from this checkout into the same Sage environment that
runs the notebook (the existing Sage, SnapPy and Ore-algebra dependencies are
still required):

```sh
sage -pip install -e /absolute/path/to/Hologuess -e /absolute/path/to/JonesRec
```

Use a **SageMath kernel**, then:

```python
from jonesrec import Knot, Operator, q, Q, E
K = Knot('3_1')
J, C = K.J(), K.C()
J(2), C(2)
L = K.operator('A')
L                         # native Sage polynomial display
print(L)                  # native Sage text display
L(J, 1)                   # exact residual at one index
L(J).values(1, 5)          # several exact residuals
```

`J(N)` is the reduced colored Jones polynomial, with `J(1)=1`, `N>=1`.
`C(k)` is its Habiro sequence, `k>=0`. Both are callable, memoized exact
sequences; `sequence.values(start, stop)` uses the half-open interval.
The default uses stored values first. For a missing value, it tries the
stored, validated operator or a recurrence certified on this knot object.
Then it uses a closed formula for supported two-bridge or torus
presentations, or evaluates the plat closure by fusion. A missing seed,
zero leading coefficient, or failed exact division triggers fallback.

```python
K.J(engine='operator')(8)
K.J(engine='closed formula')(8)
K.J(engine='fusion')(3)
K.C(engine='operator')(6)
```

An explicit engine raises on failure. The operator engine can use stored
seeds. The other explicit engines compute their own values. For `C` they
use cyclotomic inversion of the corresponding `J` values.

## Knot presentations and Lê's insertions

```python
K = Knot('4_1')
K.plot(presentation='standard')     # usual planar knot diagram, Sage Graphics
K.plot(presentation='plat')         # braid with the Jones constructor's cups/caps
K.plot(presentation='le')           # interactive 3D box
K.plot(presentation='le', which='U') # production longitude insertion
K.plot(presentation='le', which='V') # production longitude + meridian insertion
K.plot_diagrams()                   # Lê's box: knot, U insertion, V insertion
K.plot(presentation='le', view='net') # printable six-face box net
K.plot(presentation='le').save('box.html') # self-contained offline 3D model
K.plot_diagrams().net().save('box.pdf') # A4 paper model, with glue tabs
K.plot_diagram('U', basis=2)        # insertion with two independent basis links
K.plot_diagram('V', context=False)  # hide the reference knot
K.plot_diagram('V', view='patch')   # enlarged meridional closing segment
K.plot_diagrams().patches()         # optional enlarged U/V closing segments
K.plot_diagram('U', view='3d')      # rotatable box with the exact 3D curves
K.plot_diagrams().save('4_1.svg')    # vector export
K.plot_diagrams(style='production') # raw PL projections and local detail panels
```

These are three separate presentations. The standard view uses Sage's knot
plotter. The plat view uses Sage's braid plotter and adds the explicit closing
pairings: the stored Jones presentation when available, the continued-fraction
four-plat for an explicit two-bridge input, or the Jones engine's nested-plat
conversion of a braid closure. Both return native Sage `Graphics` objects and
accept their usual plotting options. They do not require a two-bridge knot.

Lê uses a two-bridge sphere and a box with two straight interior strands and
two boundary arcs, not a prescribed four-strand plat closure; see
[§§5.1–5.4 of his paper](https://arxiv.org/pdf/math/0407521#page=14).
The default Lê view is an interactive 3D model. Drag to rotate, scroll to
zoom, and right-drag to pan. Select the knot, the longitude, the longitude plus
meridian, or both insertions. Toggle the knot context and box faces, adjust
face opacity, choose front/back/top views, and save a PNG. The viewer embeds
Sage's Three.js runtime, so an exported HTML file also works offline. The
notebook displays the same model in an isolated frame. `view='box'` retains
the still illustration, and `view='sage3d'` returns native Sage 3D graphics.

`view='net'`, `.net()`, and `.faces()` return a complete six-face paper net of
the 6:2:1 box. Solid outer lines are cuts; blue dashed lines are folds. Seven
lettered glue tabs match the seven cut seams. The boundary arcs are printed
on their proper faces, and numbered hole pairs mark where to thread the two
interior closing strands. Print the PDF at 100% on A4 landscape. The default
model measures 150 x 50 x 25 mm, and the page includes a 50 mm ruler. Set
`.net(scale=20)` for a 120 x 40 x 20 mm model; scale is millimeters per box unit.
The peripheral insertions lie inside the boundary collar, so the paper net
shows the boundary knot while the 3D view supplies the insertion geometry.

The earlier views remain available explicitly: `view='grid'` for the grid,
`style='production'` with `view='2d'` for the raw PL projection, and
`view='patch'` for a magnified closing segment. They do not compute U/V
matrices or fusion sums. `basis=j` adds the independently placed basis links.
The box gallery's `data` retains the original exact coordinates.

Currently these views cover the U/V producer's two-bridge and two-strand torus
presentations, including `Knot.from_two_bridge(p, m)` with positive odd coprime
p and m, p > m. Other knot presentations use the same support boundary as
the existing peripheral geometry constructor.

## Operators and printing

The public convention is always

\[
E f(n)=f(n+1),\qquad Q f(n)=q^n f(n),\qquad EQ=qQE.
\]

The index follows the sequence: `N` for `J`, `k` for `C`.
Stored A records act on `J(n+1)`; the reader automatically translates their
coefficients into the public `J(N)` convention. Do not shift them a second time.
`operator_class='H'` selects the Habiro operator (called `C` internally).

```python
P = Operator(E - q)                 # a Sage Ore expression
P = Operator([-q, 1])               # coefficients of E^0, E^1
P = Operator({(1, 0, 0): 1, (0, 0, 1): -1})
# Dict entries are (E degree, Q degree, q exponent): integer coefficient.
L                                  # standard Sage display, no name or equals sign
L.polynomial()                     # native Sage normal-form polynomial
L.op()                             # underlying Sage Ore operator
L.order(), L.coefficients()
L[1]                               # native Sage polynomial in Q
L[1][5]                            # native Sage Laurent polynomial in q
L[1][5].factor()                    # ordinary Sage methods
L[1][5].save('coefficient.sobj')     # Sage serialization; restore with load(...)
```

For Laurent-polynomial coefficients, the native presentation is the tower
`QQ['q', q^-1]['Q']['E']`: a polynomial in E whose coefficients are polynomials
in Q over Laurent polynomials in q. Thus `L[i][j]` is a genuine Sage Laurent
polynomial, with Sage arithmetic and methods. Denominators outside this ring
are retained exactly by extending the appropriate coefficient ring.

`repr(L)` and `latex(L)` delegate to that native presentation. In a Sage
notebook, `%display latex` handles mathematical display using Q and E. There is
no automatic abbreviation, factorization, header or `Ahat =` prefix. Lists such
as `[L[1][j] for j in range(26)]` also use native Sage display.

`L(J,n)` still applies the operator to the sequence. Multiplication of Operator
objects and `.op()` use the Ore relation `E*Q=q*Q*E`. The native `.polynomial()`
is the ordered coordinate presentation; its ordinary polynomial product is
not operator composition. `Operator(L.polynomial())` reconstructs the same
operator from that presentation.

With one argument, `L(f)` returns a lazy, memoized callable function, represented
by a `Sequence`. This works with ordinary Python functions as well as `K.J()`:

```python
R = LaurentPolynomialRing(QQ, 'q')
t = R.gen()
def f(n):
    return t**n
g = Operator(E + Q)(f)
g(3)                               # q^4 + q^6, a native Laurent polynomial
# Equivalently: Operator(E + Q)(f, 3)
```

`L(K.J())` inherits the domain `N>=1`; an ordinary callable defaults to indices
`n>=0`. Laurent-valued results remain native Sage Laurent polynomials. If a
rational operator produces a non-Laurent rational function, that exact value
is retained instead.

Optional convenience helpers remain available:

```python
L.summary()                        # sum_i a_i(Q,q) E^i
L.pretty(max_terms=160, max_chars=4000)  # explicitly limited display
L.coefficient(1).summary()          # coefficient view with inspection hints
L.coefficient(1)[5].serialize('coefficient.json')  # optional sparse JSON format
```

`L.coefficient(i)` is a helper view; ordinary indexing `L[i]` returns native
Sage objects. For rational functions with a nonmonomial Q denominator, inspect
`L[i].numerator()[j]` and `L[i].denominator()[j]` rather than a finite Q expansion.
Native Sage matrices provide the matrix display as well.

## Constructors

```python
K = Knot.from_database('3_1')
K = Knot.from_two_bridge(3, 1, name='trefoil')
K = Knot.from_braid([1, 1, 1], strands=2, name='trefoil')
K = Knot.from_pd(crossings, name='my_diagram')
K = Knot.from_receipt('/path/to/stored_A_receipt.json')
K = Knot.from_data('my_knot', jones=my_callable_or_values,
                   peripheral=my_UV_record, trace=my_H_trace)
L = Operator.from_record('/path/to/operator.json', operator_class='A')
L = Operator.from_database('3_1', operator_class='A', revision=123)
```

`Knot('3_1')` and other names use stored data first. A name without stored data
must be understood by the corresponding existing diagram engine. Automatic
peripheral construction currently supports its existing two-bridge geometry;
an arbitrary SnapPy input is not a promise of automatic peripheral geometry.
An explicit two-bridge presentation retains the supplied orientation and
framing conventions. The independent Jones value fixes handedness.

All constructors accept `database=`, `operator_db=` and `workspace=` as
appropriate. Stored A/H records are read without modification. Completed U/V,
forward matrices and peripheral operators are persisted in the
`peripheral_artifacts` table in `operator_db` (default `out/jonesrec_ops.sqlite`).
Intermediate checkpoints and certification files go to `workspace`
(default `out/notebooks/<input-id>`).
A receipt pins its A record and checked U/V source. An ordinary database lookup
uses the existing preference order: finite-window-valid records first, then
smallest order and term count, then newest revision. This selection is not a
certification.

## Peripheral action, guessing and certification

```python
U, V = K.U(), K.V()                 # raw insertion matrices over Q(t,x)
M = K.peripheral_matrix()           # regularized forward action over Q(M)(t)
PJ = K.peripheral_operator('J')     # peripheral relation for J; 'A' also accepted
PC = K.peripheral_operator('C')     # U-only trace relation for C; 'H' also accepted
G = K.J().guess()                  # guess an operator for the Jones sequence
H = K.C().guess()                  # guess an operator for the Habiro sequence
# K.guess('A') and K.guess('H') are equivalent shortcuts.
G.metadata                         # status is 'guessed'
L = K.operator('A')
J = K.J()
ann = L.certify_annihilation()
minimum = L(J).certify_minimality()
minimum.minimal_operator()         # final operator returned by minimization
ann.verified, minimum.status
```

The [guessing notebook](../examples/guess_operators.ipynb) runs both searches on
`4_1`. For named knots with stored Jones values and a presentation, `guess()`
uses the existing modular engine: specialize at finite-field points, detect
the operator support, interpolate, and reconstruct the integer coefficients
by CRT and rational reconstruction. It reuses stored point evaluations and
kernel solves, and appends each resulting guess to the operator database.
The Jones search can extend modular values using a stored Habiro recurrence;
without one it uses the diagram evaluator. The Habiro search uses Jones
evaluations and Habiro inversion, not the recurrence it is trying to find.

`method='values'` instead uses exact values of the supplied sequence. This
also works for a `Sequence` unrelated to a knot. In either mode, the returned
operator uses `E*f(n)=f(n+1)`, `Q*f(n)=q^n*f(n)`, including the sequence's
actual starting index. The available options are:

```python
G = K.J().guess(method='modular', terms=64, max_order=6,
                max_degree=0, max_terms=128, primes=3, workers=1,
                max_points=8000, timeout=600)
```

`terms` sets the initial data request; modular mode also reuses deeper cached
data. `max_terms` bounds optional growth in modular detection. Without it,
detection uses the initial and cached terms without further growth.
`max_degree=0` lets the number of available terms bound the Q-degree search.
`max_order` bounds the E-degree, `primes` limits reconstruction primes,
`max_points` bounds interpolation points, and `workers` controls parallelism.
`timeout` stops the call while leaving its saved modular work reusable.
A reconstructed guess is checked against the available exact windows;
its metadata records that count. This is distinct from all-index annihilation
and minimality certification.

U/V, the forward matrix and each peripheral operator are durable, checksummed
database artifacts. A fresh `Knot` instance or notebook kernel reuses them
without launching a computation worker. The bindings include the diagram/input,
receipt contents, independent Jones convention, relevant implementation hashes,
and the operator's matrix artifact. Failed work never publishes a completed
cache entry, and simultaneous requests for one artifact compute it only once.

`PJ` is derived from the empty-skein action, reusing an existing completed exact
matrix-bound relation when available. `PC` is derived by elimination of the
U-only inverse-Newton forward trace. These are peripheral annihilators; they
need not be minimal. They remain separate from fitted or minimized A/H records
in the database. `PJ.metadata` and `PC.metadata` retain their derivation and
database provenance.

Annihilation is a method on the knot operator. Minimality is a method on an
operator applied to a specific function: `L(J).certify_minimality()` or
`H(C).certify_minimality()`. The applied object retains both operands and also
evaluates as the residual function.
No certificate paths are required; results are saved under the knot's workspace
and their locations are available as `.path`. An independently constructed
operator can instead receive `knot=K`.

Annihilation depends on the selected sequence: 'A' is for J, 'H' is for C.
Use the two methods directly:

```python
L = K.operator('A')
annihilation = L.certify_annihilation()
minimum = L(J).certify_minimality(backend='ore-specialized')
annihilation, minimum
```

For the default workflow, simply call `L(J).certify_minimality()`. This tries
specialization at q=2 first and falls back to the generic backend if needed.
The computational routes and their settings are optional keyword arguments:

```python
# Choose another exact specialization:
# minimum = L(J).certify_minimality(backend='ore-specialized', specialization=3)
# Select the generic backend directly:
# minimum = L(J).certify_minimality(backend='qhyper', max_degree=6)
```

| Control | Meaning |
| --- | --- |
| `backend='auto'` | Try exact specialization, then the generic backend if needed. |
| `backend='ore-specialized'` | Exact integer-q exclusion backend. |
| `specialization=2` | Select q=2, 3 or 5 for that backend. |
| `backend='qhyper'` | Generic q-hypergeometric factorization backend. |
| `max_degree=None` | Optional degree bound for the generic search. |
| `timeout=None` | Optional worker time limit in seconds. |
| `verbose=False` | Show engine output when enabled. |

These controls are keyword options on `L(J).certify_minimality`. Use
`L(J).certify_minimality?` in Sage for its full signature. Results expose the
selected backend and calculations under `.details`. There is no `Knot.verify()`
method: these certificates concern annihilation and minimality, not the AJ
conjecture.

Minimality also accepts a general operator–sequence pair, independently of knots:

```python
L = Operator(E - Q)
f = lambda n: q**(n*(n-1)//2) / (1-q)
minimum = L(f).certify_minimality()
minimum.status                     # 'conditional'
```

The identity Lf=0 is the input premise for every minimality call. The display
starts with `Minimality assuming annihilation:` and reports the specialization,
remaining factor degrees, tested operators and nonzero residual witnesses.
The returned status retains this premise. `start=` optionally sets the first
index (default `f.start`, or zero); `workspace=` optionally selects the certificate
directory. Rational functions in q are supported. Reindexing transports Q by
Q → q^start Q, and the returned minimal operator is transported back to the
original indexing. `L(f)` continues to return the residual function n → (Lf)(n).

Guessing is a finite-data search, **not a proof**. Evaluating `L(J,n)==0` at
several indices is also not a proof. Annihilation uses the exact peripheral
empty-skein check for A, or the existing trace/left-multiple check for H.
Minimality runs the exact factor and residual checks, assuming annihilation.
`backend='auto'` first tries exact specialization and then
the q-hypergeometric factorization backend; `'qhyper'` explicitly selects the
latter. Required external backends must be installed.

Results expose `.status`, `.verified`, `.scope`, `.details` and `.path`.
`bool(result)` is intentionally unavailable for a certificate: inspect
`.verified` or `.status`. Open, conditional and rejected results are retained
as such. Missing input and unavailable backends raise errors. The notebook does
not silently label finite observations as certified.

Geometric certification retains the general Lean theorems' admitted geometric
input boundary; running Python is not itself a Lean kernel check.

Heavy engines run in child processes to protect notebook working directory and
module state. Where offered, `timeout=` limits that engine call and
`verbose=True` shows its output. An interrupt or timeout stops its process group.
Sequence-value preparation before the engine call is not included in that
limit. Peripheral methods accept `workers=1` and `rebuild=True`; rebuilding
can be expensive. No imports or object displays launch peripheral construction.

Run the interface regression tests with:

```sh
sage -python -m unittest discover -s tests -p test_notebook_api.py -v
sage -python -m unittest discover -s tests -p test_coefficient_display.py -v
sage -python -m unittest discover -s tests -p test_operator_functions.py -v
sage -python -m unittest discover -s tests -p test_peripheral_cache.py -v
```

See [the example notebook](../examples/notebook_api.ipynb) for a small stored-knot
workflow.

The interactive Lê box has a 4 × 2 × 1 body, with two fixed rectangular top flaps extending to the left and right. The paper net adds mirror panels outside those flaps; these fold back for assembly. Front, back and bottom panels stop at the interior strand positions, where the end faces close the box.

Peripheral nets and static views (with an enlarged closing-strand detail):

```python
K.plot('le', which='U', view='net')
K.plot('le', which='V', view='net')
K.plot_diagrams().save_still('longitude.png', which='U')
K.plot_diagrams().save_still('longitude_meridian.png', which='V')
```

The insertion drawings use constant-distance parallel tracks and enlarge the page to preserve the original non-crossing strand clearance. Underpasses are drawn as gaps, including the meridional turn on the left end face. SVG and raster pictures retain that enlarged layout. PDF exports fit the layout onto one landscape A4 sheet by default (or US Letter with `paper="letter"`), updating the printed dimensions and ruler; print at 100%.

The interactive 3D box uses continuous cylindrical pipes with round joins, retaining the parallel runs and short connectors. Depth and occlusion show which pipe passes in front; underpass gaps are used only in flat diagrams. The **Closing strand** button zooms to the meridional connectors.

### Stored connectivity diagrams

`ConnectivityDiagram` lays out an existing marked crossing graph automatically;
constructing it does not run the peripheral producer or simplify the graph.

```python
from jonesrec import ConnectivityDiagram

D = ConnectivityDiagram(spec)  # edges, loops, factor, order from a stored plan
D                             # SVG display in a notebook
D.plot(indexed=True)           # Matplotlib figure with processing-order labels
D.save('diagram.svg')          # also supports PNG
D.export('diagram.json')       # complete marking plus the computed layout

D = ConnectivityDiagram.from_file(
    'twobridge/data/enhanced_diagrams_8_11.json.gz', side='U', power=3)
```

The layout uses Spherogram (available in the project's Sage environment).
Crossings retain their stored over/under convention; underpasses have gaps.
Disconnected graph components and stored crossing-free loops are included.
The planar picture displays connectivity; puncture winding labels and the
framing factor remain in `D.spec` and the exported JSON.

Show the interior basis loop `γ` in the same 3D coordinates as the knot:

```python
D = Knot('8_11').plot_diagrams(basis=1)
D.interactive('knot')
D.save_basis_still('basis_y.png')
```

The teal rectangle is `γ`; the blue boundary curve provides knot context.

A net with one `γ` insertion is available with
`Knot('8_11').plot('le', view='net', basis=1)`. Teal runs show the face
projection of the basis loop: underneath the boundary strands on the front
and back, and over the vertical closing strands on the end faces. The
segments join at the matching seams when the net is assembled.

Box nets omit face names, seam letters, and fold-back annotations by default.
Use `Knot('8_11').plot('le', view='net', basis=1, face_labels=True)` to include
them. This option changes only annotations; curves, faces, cut/fold lines,
dimensions, and the color legend are retained. The 3D views keep their own
existing labels.

Generate the complete peripheral box-net family with the knot as reference:

```python
K = Knot('8_11')
for side, j, net in K.box_nets(count=14):
    net.save(f'{side}_{j:02d}.svg')
    net.save(f'{side}_{j:02d}.pdf')
```

This yields lambda (U) and lambda+mu (V), each with `j = 0, ..., 13` copies
of `γ`. Blue is the original knot, orange/purple the peripheral insertion,
and teal the basis copies. Parallel basis copies are separated vertically
in the face drawing by an isotopy, without changing the source rectangles.
They pass under the boundary strands on Front/Back and over the closing
strands on the end faces. Matching seam endpoints reconnect the four runs
of each copy when the net is assembled.

To also create PNG previews, an HTML gallery and a ZIP of the vector files:

```sh
sage -python -m jonesrec.box_net_gallery 8_11 --count 14
```

The library equivalent is
`jonesrec.box_net_gallery.export_box_nets(K, 'output_directory', count=14)`.
PNG previews require Poppler's `pdftoppm`; pass `previews=False` to export
only SVG/PDF files and a vector gallery. No U/V matrices are computed.
Pass `face_labels=True` to `K.box_nets(...)` or `export_box_nets(...)` to label
every net; the gallery command accepts the equivalent `--face-labels` flag.

### Peripheral diagram objects

Use the two-bridge constructor in Lê's odd-parameter convention (coprime odd
`0 < q < p`):

```python
K = Knot.two_bridge(27, 19)
K.basis_length()                       # 14
D = K.longitude(3)                     # lambda together with three γ-copies
V = K.longitude_plus_meridian(3)       # lambda + mu with three γ-copies

D.box_net()                           # original knot retained as reference
D.plot3D()                            # interactive pipe model
C = D.diagram()                        # original marked crossing graph
C.plot()                              # planar diagram
H = C.enhance()                        # new, simplified/reordered graph
H.plot()
```

`plot3D()` displays a native Sage Three.js scene directly in the notebook,
including under `%display latex`. Drag to rotate and scroll to zoom. The
returned object also provides `.sage()` for the underlying `Graphics3d`,
`.show(**options)` for Sage display options, and `.save("model.html")` for the
standalone viewer with geometry controls.

```python
D.box_net()                            # SVG picture in the cell (default)
D.box_net(face_labels=True)            # add face names and matching seam letters
D.box_net(format="png", dpi=150)        # PNG picture in the cell
D.box_net(format="jpeg", dpi=150)       # JPEG picture in the cell
D.box_net(format="pdf")                 # download link: landscape A4
D.box_net(format="pdf", paper="letter") # download link: landscape US Letter
D.box_net().save("net.pdf", paper="letter")
```

These options also apply to `K.box_net()`. PDF files fit the selected sheet,
with the resulting physical dimensions printed on the net. Pictures retain
the full layout; `dpi` controls PNG/JPEG resolution. `save()` infers the output
format from `.svg`, `.png`, `.jpg`/`.jpeg`, or `.pdf`.


Both insertion methods accept exactly `0 <= i < K.basis_length()`. They return
lazy, cached `PeripheralDiagram` objects. The geometry views include the knot
as a visual reference; the connectivity graph contains the peripheral
insertion and its basis copies. The original graph is retained by `enhance()`,
which calls the same `u_laurent_engine.prepare_connectivity` preparation used
by the production compiler, followed by production's
`enhanced_certification.select_plan` (including candidate-order probes).
Framing factors and replay data are available in
`H.enhancement_details`. Repeated calls reuse the completed graph. `plot()`
also works on `ConnectivityDiagram` objects loaded from files or constructed
directly from a connectivity record. No matrix evaluation is launched by
these diagram methods. `Knot.from_two_bridge` remains available for older code.

Planar `diagram().plot()` uses the same palette as the box views: orange
for longitude, purple for longitude-plus-meridian, and teal for the `γ`
components. Component identities travel through the production enhancement
moves, so `diagram().enhance().plot()` keeps those colors. The previous
`connectivity_diagram()` method has been removed; use `diagram()`.

For a named knot, `.diagram()` now returns the enhanced diagram by default:

```python
K = Knot('8_11')
D = K.longitude_plus_meridian(3).diagram()  # look up the stored enhancement
D.plot()
# Also available directly:
K.longitude_plus_meridian(3).plot()
```

The operator database stores completed enhancements. A missing named result
is computed once and saved; `.enhance()` on an original graph also uses a
persistent lookup keyed by that graph, so fresh objects and notebook sessions
reuse completed work. Use `.diagram(enhanced=False)` when explicitly requesting
the original, unenhanced graph. Explicit `Knot.two_bridge(...)` constructions
keep the original-graph default; `.diagram(enhanced=True)` requests enhancement.

Existing saved families can be imported without running the optimizer:

```sh
sage -python -m jonesrec.import_diagrams twobridge/data/enhanced_diagrams_8_11.json.gz
```

The importer checks the full family and replays its stored move sequences,
then stores its exact selected graphs. It validates the component structure
before recovering display labels; ambiguous component assignments are rejected.

Named-knot box views check two-bridge support before constructing geometry:

```python
K = Knot('4_1')
K.is_two_bridge()  # True
K.plot3D()        # knot in the interactive box
K.box_net()       # knot on the paper net
```

The same check applies to `K.longitude(i).plot3D()` and `.box_net()`. A named
knot outside this supported family raises a clear `NotImplementedError`,
for example: `8_19 is not a two-bridge knot. box_net() is not implemented for this knot.` Recognition results are cached; explicit
`Knot.two_bridge(p, q)` objects do not require recognition.

### Morse words and the fusion split

```python
D = Knot('5_2').longitude(2)  # or .longitude_plus_meridian(2)
S = D.split()
S.plot()                    # one cut: γ-loops live on the lower/left half
S.fusion_tree()              # successive left-associated fusion bases
S.save('split.svg')          # zoomable vector drawing
S.left, S.right, S.block     # exact runtime event lists and block (position, length)
```

The raw left event list precedes `block_loop`; the raw right list is the
following suffix in reverse order, as supplied to reverse contraction.
The drawing places the closed γ-loops on the lower/left half and cuts just
above them. Glue matching C-labels directly to the upper/right half. There
is no separately evaluated middle piece. This depicts applying the loop
action to the left half before pairing; the runtime can equivalently apply
its diagonal eigenvalues to the paired channel weights. Each panel uses
its own vertical scale.
The method reads the validated production catalog when available; otherwise
it runs the production Morse compiler on the peripheral polygon. It does
not evaluate U/V or run enhancement.

The basis insertion is denoted by γ (copies γ₁, γ₂, …); x, y, z remain the spatial coordinates. Historical internal algebra names and stored field names are unchanged.

## Direct-Q peripheral recovery

```python
K = Knot('5_2')
P = K.peripheral_operator(recovery='Q')
F = K.peripheral_matrix(recovery='Q')
```

This option derives the forward action and its first empty-skein dependence
over `Q(q,Q)` directly from the saved `U,V` matrices. It does not import a
saved operator as its answer. The default `recovery='M'` retains the existing
eigenvalue-extension route. Both options return the public convention
`E J(n) = J(n+1)`, `Q J(n) = q^n J(n)`, and `E Q = q Q E`.

The recovery starts with the trace matrices themselves. Their internal
variable `x` denotes the meridian trace `alpha`. Write
`U(t,alpha) = u(t,alpha^2)` and `V(t,alpha) = alpha v(t,alpha^2)`.
It substitutes `alpha^2 = (1+Q)^2/Q` in `u` and `v` separately; no
eigenvalue variable, square root of `Q`, or eigenvalue engine is used by
the recovery or its handedness calibration. In particular, dividing `V`
by `alpha` is done symbolically before substitution, not by adjoining a root.

For `d=j-i`, define the normalized entries

```text
A[i,j] = t^(2+2d) u[i,j](t, (1+Q)^2/Q)
B[i,j] = t^(3+2d) v[i,j](t, (1+Q)^2/Q)
F = (A - (1+Q) B) / (Q - q^-1).
```

Each matrix separately descends under `t^4=q^-1`. For the mirror, invert
`t` inside `u,v`, use `t^(1+2d)` for `B`, and set
`F = (-Q A + (1+Q) B)/(Q-q^-1)`. Handedness is checked against the
independent `J(2)` using the first trace recurrence from `U`.
The powers of `t` include the basis rescaling to `t^(2j) gamma^j` and
the reduced-Jones normalization. Recovery checks parity and exact descent
and rejects incompatible inputs. The first basis vector is unchanged.
It then finds the first exact dependence of
`e_0, F e_0, F sigma(F e_0), ...`, with `sigma(Q)=q Q`, to obtain `P`.

Literal substitution `alpha=Q` (or `alpha=-(Q+Q^-1)`) would change the
meaning of the public multiplication operator `Q` and is not this option.
`U()` and `V()` still return the original trace matrices. Constructing new
trace matrices with `rebuild=True` uses the existing fusion machinery;
the independent Q recovery begins once those matrices are available.

The `M` and `Q` routes have separate persistent cache bindings. The direct-Q
option currently applies to `P_J` (`'A'`/`'J'`), not to the inverse-Newton
construction of `P_C` (`'H'`/`'C'`).

### Planned feature: the `q=t^4` convention

**Status: planned; not implemented in the public API.** The Astra draft
`../AJ/aj_astra.tex` now uses `q=t^4`. JonesRec still uses its existing
`q0=t^-4` data convention. This change does not require repeating recovery:
transport each completed coefficient by `q0 -> q^-1`, `Q0 -> Q^-1`, with
`E` unchanged. Invert the variable of Jones values as well. Inverting only
`q0` in an operator is incorrect. For a stored recurrence on `f(k)=J(k+1)`,
the combined parameter and index conversion is
`R(q,Q,E)=R0(q^-1,q/Q,E)`.

The mathematical justification is now independent of an eigenvalue
coordinate. An uncolored meridian around the core colored by `f_(n-1)`
acts by `-(t^(2n)+t^(-2n))`, obtained from the two fusion channels of the
Hopf link. Thus `alpha^2 -> Q+2+Q^-1`. The longitude takes the colored
core to the sum of its adjacent colors. Define the mixed slope using the
inverse meridional twist; its coefficients on those adjacent colors are
`-t^(-2n-1)` and `-t^(2n-1)`. These specify its surface framing.

For the reduced Jones function, divide the bracket pairing by
`d_n=(-1)^(n-1)[n]`. Its adjacent ratios are

```text
d_(n+1)/d_n = -t^-2 (q Q-1)/(Q-1)
d_(n-1)/d_n = -t^-2 (Q-q)/(Q-1).
```

Put `a=(q Q-1)/(Q-1)` and `b=(Q-q)/(Q-1)`. The normalized boundary
operators are `Uhat=-a E-b E^-1` and
`Vhat=-(a E+Q b E^-1)/(1+Q)`. Eliminating the backward shift gives

```text
E    = ((1+Q) Vhat-Q Uhat)/(q Q-1)
E^-1 = (Uhat-(1+Q) Vhat)/(Q-q).
```

For matrices, substitute in `U` and `V/alpha`, then set
`A=t^2 C^-1 U^Q C`, `B=t^3 C^-1 (V/alpha)^Q C`, with
`C=diag(t^(2j))`. Their entries must descend under `t^4=q`.
Use `D=((1+Q)B-QA)/(qQ-1)` and `G=(A-(1+Q)B)/(Q-q)` and verify
`D sigma(G)=G sigma^-1(D)=I`, where `sigma(Q)=qQ`.
For reflected input, invert `t` in the source entries, use `t` instead
of `t^3` in `B`, and use `D=(A-(1+Q)B)/(qQ-1)` and
`G=((1+Q)B-QA)/(Q-q)`; the mixed slope changes with the reflection.

The draft's validation script is
`../AJ/scripts/check_direct_q_t4.py` (run with Sage Python). It checks
normalization, both inverse shifts, reconstruction of both slopes, scalar
operators and independent Jones residuals through `5_2`. It is a derivation
check, not an implementation of the public convention switch.

Implementation acceptance criteria: apply the inversion consistently to
Jones values, operators, exports and certificate interfaces; keep source
matrix and archive coordinates explicit; bind the convention into caches;
retain `E Q=q Q E` and the Jones/shifted-Jones index distinction. In the
current symmetric Newton basis the Habiro kernel is invariant under
`q -> q^-1`, so its coefficient values are inverted in the same way.
Preserve old certificate bytes and digests; label any transported output.
At specialization, the old meridian eigenvalue is `M0=M^-1`, and the
old factor `L+M0^6` becomes `L+M^-6` (equivalently `M^6 L+1`).

### Simplify a Morse word while preserving its insertion cut

```python
from jonesrec import Tangle

short = Tangle.from_morse(marked_word).simplify(preserve_cut=True)
word = short.instructions
correction_exponent = short.framing_shift
cut = short.certificate['cut']
short.fusion_tree()
```

`marked_word` must contain exactly one `['block_loop', position, length]`
marker. The option simplifies the two halves independently using the existing
relative Reidemeister simplifier. Every ordered cut port is fixed, so its color
and the marker's enclosed block are retained. The marker's numerical location
in the word may change as letters are removed. The certificate records both
halves and their individual framing shifts. Multiply the simplified evaluation
by `(-t**3)**correction_exponent` to restore its original framing, in addition
to any correction already attached to the input diagram. The search is bounded
and does not claim a globally shortest word.

For a trefoil example starting from the two slide geometries, run this
regression from the JonesRec root with Sage:

```sh
PYTHONPATH="twobridge:." sage -python -m unittest test_tangle_words.OpenTangleTests.test_trefoil_side_view_preserves_slide_channel_weights
```

It compiles each slide in a side projection with horizontal coordinate
proportional to `x + 10*y` and vertical coordinate `z`. The cut at
`z = 1/2` has colors `[1, a, a, 1]`. The compiler marks the middle pair
with `['block_loop', 1, 2]` (zero-based start, then length). The test checks
this marker on both words and compares the full channel-weight polynomials
before and after simplification at `(a,c) = (1,0), (2,2)`.

### Find a slide insertion cut from the side view

Use **Lock cut** in `K.animate_slide(three_views=True)` to display the two
colored Morse halves. The **Fusion trees** toggle shows their left-associated
bases and the local operations. For a saved word, pass `fusion_tree=True` to
`K.slide_morse_word()`.


```python
from jonesrec import Knot, Tangle
K = Knot('3_1')
cut = K.slide_morse_word(view='side', side='left')  # or side='right'
cut['projection'], cut['cut'], cut['left'], cut['right']
shorter = Tangle.from_morse(cut['instructions']).simplify(preserve_cut=True)
shorter.instructions, shorter.framing_shift
```

This implements the side-view construction for the standard Lê box: keep the
geometry and γ's disk at height 1/2 fixed, rotate the camera slightly about z,
and compile the resulting colored word. It tries progressively smaller positive
rotation tangents, starting at 1/4. The compiler uses orthogonal screen/depth
axes and verifies genericity, the regular cut, the physical disk piercings,
and that those piercings occupy consecutive positions. It returns a certificate
and rejects unsuccessful searches. It does not claim to find the shortest word.

`left` and `right` omit the insertion marker; `right` is in forward sweep order.
`instructions` retains `block_loop` so relative simplification can preserve the
cut. Cut/block indices are zero-based. `projection` records the camera axes
and rotation tangent. The two horizontal axes have a common norm, recorded as
`axis_norm_squared`; their normalization is omitted for exact rational arithmetic.
In the three-panel viewer, adjust the camera and select a regular cut.
The selected letter and projection line turn green when the disk piercings
form a valid insertion block. **Download insertion cut** saves the marked word.

```python
cut = K.slide_morse_word('3_1-left-insertion-cut.json')
shorter = Tangle.from_morse(cut['instructions']).simplify(preserve_cut=True)
shorter.instructions, shorter.framing_shift
```

The camera-based check uses the viewer's numerical projection. The side-view
compiler above provides an exact geometric certificate.

### Construct the peripheral matrices as in AJ §2.4

```python
from jonesrec import Knot
K = Knot('5_2')
options = dict(construction='section24', workers=1)
U, V = K.U(**options), K.V(**options)
forward = K.peripheral_matrix(**options)
P = K.peripheral_operator('J', **options)
```

In this option row `j` of the public matrices `U,V` gives the coefficients of the
image of the `j`-th basis skein, as in the paper. The forward matrix still
acts on coordinate **columns**, with the coefficient shift applied first.
Ordinary geometric calls use this construction and retain the public column layout.
Use `construction='legacy'` for the previous construction. Section
2.4 builds from geometry, with its own cache key. Calling it on a named
knot does not substitute a stored reference recurrence for the calculation.

The search fixes the box embedding, the vertical Morse sweep and the disk
of γ at height 1/2. By default the engine tries the ordinary projection and
accepts the first certified cut. If that projection fails, it tries side views
starting at tangent 1/4 and halving the tangent after each failure.

With `projection='shortest'` the engine also searches for a shorter initial word.
For each slide and the longitude independently it finds the minimum initial
number of letters over horizontal viewing directions for that sweep.
The number of extrema is fixed. The engine counts changes of projected
edge crossings and cut-point order with exact rational arithmetic, then
compiles a regular view attaining the lower bound with a consecutive block
of physical disk piercings. For the longitude the disk certificate identifies puncture 0 and the adjacent
closing edge of its parallel at the selected cut. If it cannot certify a compatible representative
at the lower bound it reports failure. The minimum refers to the initial
word in this search, before simplification.

Relative moves fix the ordered endpoints and strand colors at the one marked
cut. Their recorded framing shifts
are included in evaluation. Both slide families use algebraic γ insertion.
The two longitude slopes share a right accumulator, and the extra meridian
acts by recoupling the left accumulator and applying the full-twist scalars.
Each run's `design.json` under `workspace/fusion/runs/` records the chosen
directions, initial diagrams, block certificates and relative moves.
