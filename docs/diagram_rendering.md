# Diagram colors and pixel clearance

The default palette uses Okabe–Ito blue (`#0072B2`) for longitude,
bluish green (`#009E73`) for longitude plus meridian, and vermillion
(`#D55E00`) for the basis copies γ. Puncture dots and their labels are
black. The reference knot and fixed puncture strands retain dark blue
(`#223B5B`). Colors are presentation settings; cached geometry and evaluation
certificates are unchanged.

Override any subset of the colors at rendering time:

```python
K = Knot.two_bridge(3, 1)
colors = {
    'longitude': '#0072B2',
    'longitude_plus_meridian': '#009E73',
    'gamma': '#CC79A7',
    'puncture': 'black',
    'knot': '#333333',
}
K.longitude(1).diagram(enhanced=False).plot(colors=colors)
K.longitude(1).plot3D(colors=colors)
K.longitude(1).box_net(colors=colors)
K.longitude(1).split().plot(colors=colors)
```

The short role names `U`, `V`, `basis`, and `plat` are also accepted.
Values may be opaque Matplotlib color names, hex codes, or RGB tuples.
Unknown role names and transparent colors are rejected. Each rendering
receives its own palette; an override does not change other objects.

## Planar diagrams

```python
diagram = K.longitude(1).diagram(enhanced=False)
figure = diagram.plot(dpi=300, min_clearance=3)
figure.jonesrec_rendering  # crossing checks and final pixel spacing

diagram.save('longitude.png', dpi=300, min_clearance=3)
```

The renderer enlarges the canvas when necessary, keeps the original graph,
and checks every crossing for overpassing ink and white underpass gaps in
the final raster. The report applies at the requested DPI and saved size;
rescaling an image afterwards changes pixel clearance. The renderer rejects
an obscured crossing instead of silently exporting it.

## Box stills

```python
box = K.plot_diagrams(basis=1, colors=colors)
box.save_still('longitude_box.png', which='U', dpi=300, min_clearance=3)
```

The saved image includes the requested γ copies. Resolution increases when
needed to keep the parallel tracks separated at the selected orthographic
camera. In the longitude-plus-meridian view, the common longitude uses
`colors['longitude']` and the added positive turn uses `colors['meridian']`,
matching the planar diagram. The closing-strand detail preserves these colors
and keeps the added turn separate from the framing turns of the longitude.
A neighboring `.png.rendering.json` records the camera and measured
clearance. This is a check of parallel-track separation, not a claim that
all surfaces or crossings are visible from one 3D viewpoint. Interactive
rotation can produce new occlusions; rotate or zoom to inspect them.

## Box-net labels

Box nets omit face names, matching seam letters, and fold-back annotations
by default. Restore these annotations with `face_labels=True`:

```python
K.longitude(1).box_net()                  # unlabeled faces
K.longitude(1).box_net(face_labels=True)
K.plot('le', view='net', face_labels=True)
K.box_net(face_labels=True).save('net.pdf')
```

The same option applies to `box.faces()`, `box.net()`, `box.net_family()`,
`K.box_nets()`, and `export_box_nets()`. The gallery CLI accepts
`--face-labels`. SVG, PDF, PNG, and JPEG share this setting. Geometry, colors,
cut/fold lines, dimensions, ruler, title, and legend are unchanged; the
assembly footer refers to matching edges when letters are hidden.
Interactive and Sage 3D labels keep their existing defaults.

## Screen and print

Okabe and Ito proposed the same palette for screen and print, aiming for
similar reproduction in both. The hex values specify RGB colors. Printing
also depends on the printer profile, inks, paper, and the publisher's color
conversion. Keep vector output for publication and check a physical proof;
there is no need for a second, independently chosen “print palette.”

Source: https://jfly.uni-koeln.de/color/ (Color Universal Design, Figure 16).

## Line thickness

`diagram.plot(linewidth=1.8, reference_width=2)` sets strand thickness in
points. Reference-knot strands are twice as thick by default;
`reference_width` is their multiplier. Both settings are available on
connectivity diagrams, enhanced word diagrams, and split Morse diagrams,
and can also be passed to their `save` methods. Underpass gaps in connectivity
plots are resized and checked at the requested thickness.

```python
K.longitude(1).diagram().plot(linewidth=2.0)
K.longitude(1).split().plot(linewidth=2.0, reference_width=2.0)
```

## Figure size

Use Matplotlib's standard `figsize=(width, height)` in inches on `plot` or
`save`. It is available on connectivity diagrams, enhanced word diagrams,
and split Morse diagrams. It is independent of `linewidth`.

```python
K.longitude(1).diagram().plot(figsize=(4, 3), linewidth=1.2)
K.longitude(1).split().plot(figsize=(8, 4))
K.longitude(1).split().save('split.pdf', figsize=(8, 4))
```

Connectivity plots may enlarge a small requested canvas to preserve their
configured crossing clearance. The returned figure reports its final size
through `figure.get_size_inches()`.

## Color a strand before projecting it

The original pipeline is `le_geometry.as_curve` → `graph_bracket.from_curves`
→ `ConnectivityDiagram.layout` → `ConnectivityDiagram.plot`. The graph stores
cyclic crossing ports, reciprocal edges and puncture winding numbers. Ports
0 and 2 are the under-strand. Spherogram supplies the orthogonal layout, and
the existing renderer opens the underpass and repaints the over-strand.

The box source now also stores `segment_roles`, one display role per 3D
segment. Its U and V curves have a common longitude, followed by a straight
closing segment in U and one positive meridional turn in V. The original
closing paths remain in the source provenance. The vermilion turn is part of V,
not a separate component. Its four source segments are marked `meridian`.

`from_curves` transports these labels into `strand_coloring`. Each directed
graph edge carries ordered color runs, reversed on its reciprocal edge.
The layout transports these runs along the same graph edges, splitting at
corners and crossings. Independent under/over roles determine the bridge
color. Algebraic component roles, edge windings and framing factors stay
separate from display labels.

```python
from jonesrec import Knot
K = Knot('5_1')
box = K.plot_diagrams()
graph = box.connectivity('V')
graph = graph.enhance(method='tangle', max_states=1,
                      max_extra_crossings=0, pickup=False)
figure = graph.plot(colors={'longitude': '#0072B2', 'meridian': '#D73027'})
graph.export('five_one_V.json')
figure.savefig('five_one_V.pdf')
```

The equivalent original graph is available as
`K.longitude_plus_meridian(0).diagram(enhanced=False)`. Relative simplification
fixes all non-base-colored arcs and their endpoints, and uses the existing
verified moves elsewhere. Exported connectivity retains the color runs.
Changing the palette changes neither the 3D source nor the mathematical graph.
The interactive box and Sage 3D view read the same segment roles.

The alternate `meridian_comparison` renderer and `highlight_meridian` option
are retired and raise an explicit error. There is no separate comparison
projection or magnified-panel renderer in this workflow. Independent planar
layouts can still position the two graphs differently.

## Puncture and label clearance

The connectivity layout reserves invisible squares around the punctures,
labelled `0` and `0′`. It opens only the adjacent horizontal and vertical grid
gaps, using strictly increasing coordinate maps. Crossings, edge order and
puncture faces are preserved. The square boundaries are never drawn or used
to mask strands.

The renderer checks every strand against these squares and fits the marker
and actual label bounding box inside them at the requested DPI. Exported
layouts include `keepout` rectangles, and `figure.jonesrec_rendering` includes
the label-fit result and the minimum strand clearance for each puncture.
