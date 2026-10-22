# Source correspondence for relative diagram enhancement

The input is a valid embedded marked diagram, with its insertions already
present. Its identification with the selected b(p,q) knot and the meanings
of the inserted peripheral/slide curves are the agreed geometric inputs.
No new Reidemeister theory or Python execution theorem is assumed here.

## Reviewed source operations

`gen/check_enhancement_correspondence.py` parses the current source without
importing the producer. It compares the reviewed operations and pins the
complete module ASTs, including imports and top-level bindings. Changing a
port, guard, sign, multiplier or binding invalidates the correspondence.
`gen/enhancement_source_contract.json` records the input types and source pins.

| Source | Typed mathematical operation |
|---|---|
| `graph_bracket.simplify`, `relative_fusion.simplify_uncolored` | R1 empty monogon; R2 empty bigon; the latter route requires color one at both vertices |
| `graph_bracket.reconnect` | Concatenate surviving boundary paths, add their winding labels, negate the label on the reverse edge, and retain detached circles |
| `graph_bracket.r3_faces` | Three distinct vertices on a zero-winding face, noncyclic over/under pattern; rotate to even second and odd third heads |
| `graph_bracket.r3` | Preserve six external attachments using the exact `old`/`new` table and replace the three internal edges |
| `graph_bracket.level_simplify` | Iterate R3 and reductions; multiply each returned extra factor into the accumulated factor |
| `u_laurent_engine.compile_diagram` | Include the initial color-one reductions and optional R3 search before relabeling |
| `structural_envelope.children`, `structural_burden.replay_moves` | Preserve and verify the accumulated factor with each accepted graph replacement |
| `enhanced_certification.select_plan` | Replay the selected move list against its source |

The port types are `(vertex : Nat, localPort : Fin 4)`, winding labels are
`Int × Int`, and factors are integral Laurent polynomials in A with the
three essential-loop variables. The underlying embedded planar graph supplies
the cyclic ordering. On a simple face the zero-winding checks exclude each
puncture, by the accepted planar Jordan theorem. This does not identify an
arbitrary zero-winding path with a contractible loop.

## Kernel-checked local correspondence

`SkeinUV/EnhancementPorts.lean` transcribes the exact modulo-four rewiring
formulas into open graphs, retaining their external port labels.

* All 4 R1 rotations, 8 admissible R2 configurations, and 16 normalized R3
  configurations are checked. These exhaust the finite local cases.
* Every source and destination has the declared arity, valid port indices,
  reciprocal edges and no fixed-point edges. Every complete smoothing has
  a well-formed matching of the external ports.
* The full crossing state sum is computed as a formal integer Laurent
  polynomial with an open matching as part of every monomial. No numerical
  A values, knot examples, fitted coefficients or trusted native computation
  establish these equalities: Lean's kernel checks the finite reductions.
* `equal_sound` gives equality at every matching and every integer exponent.
  `exterior_equal` transports that coefficient identity through an arbitrary
  exterior observation, including all independently placed basis components.
* `transport_path` proves that the actual R3 potential update
  `w + pot[source] - pot[destination]` telescopes along paths. Closed-path
  winding is unchanged (`transport_cycle`). Thus it does not merge the
  two puncture variables or forget the relative marking.

The R1 table gives precisely `-A^(-3)` on port pairs `{0,1}` and `{2,3}`,
and `-A^3` on the other two rotations. The source removes the artificial
monogon from the returned loop list before applying that factor; all other
returned loops keep their factors. R2 and R3 introduce no twist factor.
Multiplying, rather than replacing, the accumulated factor is part of the
source contract. `Enhancement.Trace.preserves` composes the already proved
native identities with their carried factors through any finite trace.

## Scope and reproduction

This is a correspondence between reviewed source operations and typed,
proved mathematical operations. It covers the initial simplifier as well
as subsequent enhancement. It does not prove CPython/Sage execution,
checkpoint contents, imported dependency execution, or termination of a
particular search. Changing crossing evaluation order is a separate
finite-sum scheduling operation, not a Reidemeister move.

Run from the repository root:

```
python3 lean/gen/check_enhancement_correspondence.py
python3 -m unittest discover -s lean/gen -p test_enhancement_correspondence.py -v
```

From `lean/`, kernel-check:

```
lake env lean -j 1 -M 8192 JonesRec/SkeinUV/EnhancementPorts.lean
```

The mutation suite rejects altered R1 signs, a double-counted monogon,
removed color/marking/parity guards, changed R3 ports, wrong winding
orientation, overwritten factors, removed replay guards and global rebinding.
