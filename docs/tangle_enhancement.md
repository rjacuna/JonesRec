# Tangles and peripheral enhancement

`Tangle.simplify()` performs relative Reidemeister search. `Diagram.enhance()`
uses that operation on the common pieces of a peripheral family, keeping its
meridian and γ insertion slots fixed. Both default to `max_states=3113`.

```python
from jonesrec import Knot, Tangle

K = Knot('3_1')
original = K.longitude(1).diagram(enhanced=False)

# Simplify a selected marked graph relative to its exterior.
tangle = original.tangle()                 # or Tangle(original, movable=[...])
simplified = tangle.simplify().diagram

# Enhance the shared family used by symbolic U/V production.
enhanced = original.enhance()
enhanced.instructions
enhanced.split().plot()

# Equivalent entry point, without materializing the original graph.
K.longitude_plus_meridian(1).enhance().plot()
```

For an open interval of a production Morse word:

```python
tangle = Tangle.from_morse(word, start=0, stop=cut)
simplified = tangle.simplify(max_states=3113)
simplified.instructions
simplified.certificate['framing_shift']
```

The enclosing word starts and ends at the two puncture strands. Cups insert
fundamental strands; crossing positions are one-based, and cup/cap positions
are zero-based. The selected interval retains the exact order, colours and
attachments of both boundaries.

## The common decomposition

The closing strand has an empty cylindrical neighbourhood. Moving its turns
along that cylinder places the optional meridian below the γ slice. The
construction checks the cylinder's clearance against the other boundary
segments. It uses one common lower tangle, one optional positive meridional
turn, a crossing-free γ slice, and one common upper tangle:

- U: common left, identity meridian slot, γ to power j, common right;
- V: common left, meridian slot, γ to power j, common right.

The meridian compiles to a full twist on one adjacent pair. Removing it gives
the U word literally. Both words have the same marked γ block and right
suffix. Each common piece is simplified independently, with its boundary
fixed. The resulting open graph is swept back into a typed Morse word.
The sweep is accepted only after checking every boundary wire, crossing,
over/under choice and strand colour against that graph.

At the cut, fusion makes the γ operation diagonal. Its eigenvalue on block
colour c is `-(t^(2*c+2) + t^(-2*c-2))`; column j uses its jth power. Thus the
cutout powers use the existing exact moment calculation. The runtime's
prefix-reuse mechanism shares the common U/V left and right contractions.
There is no separate contraction for every column.

## Framing and supported operations

Temporary fixed curls identify the boundary ports while the graph simplifier
runs; they do not occur in the emitted word. Puncture-colour R-I moves and
births crossing two nonconstant-colour strands are excluded. Other permitted
R-I/R-II/R-III and strand-pickup moves retain replayable certificates.

The graph bracket and native F/R word use reflected crossing conventions;
the framing scalar is transported by `t -> t^-1` when the word is emitted.
Its exponent is added to the producer's framing correction. Closed
fundamental components are retained as cup/cap pairs.

`max_states` bounds the Reidemeister search, not wall-clock time. The separate
Morse extraction is also bounded and rejects a graph if it cannot produce a
supported word. A successful result does not claim minimum crossing number.

## Storage and compatibility

The source geometry, implementation hashes, options and move certificates
bind each cached family. U and V, all γ powers, fresh notebook objects, and
production reuse that family. Completed matrix and operator receipts remain
available; a rebuild uses the new construction.

`enhance(method='tangle')` remains a compatibility spelling for
`tangle().simplify().diagram`. Plain closed graphs without peripheral context
retain their standalone enhancement route. `enhanced=False` requests the
original graph; an enhanced peripheral diagram exposes the production word
and its split. Exported enhanced family diagrams can be read with
`PeripheralWordDiagram.from_file(path)`.

The previous source route is available as
`prepared_design(name, geometry, enhance=False)` for comparisons. No frozen
catalogue entry is overwritten.
