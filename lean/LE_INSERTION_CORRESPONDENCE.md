# Constructor correspondence with Lê's insertions and slide

This is a source-level correspondence on valid admitted geometry, with the
same scope as the enhancement correspondence. The b(p,m) knot identification
and the general PL, peripheral-collar and framed-slide theorems are the
adopted literature inputs. The checked source uses their construction data;
it does not take the desired U/V matrices or slide equality as input.

`gen/check_le_construction.py` reads the current source without running it.
It checks the constructor expressions and full-module AST pins, including
imports and top-level bindings. `gen/le_construction_source_contract.json`
records the reviewed source. Whitespace changes are immaterial; changing an
operand, orientation, cut, component count, framing sign or global binding
invalidates the contract.

| Source construction | Existing Lean construct / geometric role |
|---|---|
| `knot(p,m)` returns `u + reversed(v)` | Trusted initial two-bridge diagram; the attaching arc is the same `u = arc(p,m,'u')` used by the slide constructor |
| `unwrap`, `crosssection`, face subdivision | Period-six cylinder coordinates and the rectangular boundary map, `PolygonTransport` and `PeriodicRibbon` |
| `_boundary`, `certify_ribbon` | Boundary of the checked neighborhood of that very arc; simple boundary, contained core, protected punctures and periodic separation feed `Construction.ribbon_transport` |
| `xyz_with_witness` | One radial push and face-wise subdivision; `Construction.arc_coordinates`, `vertex_transport`, and `LeConstruction.radial_subdivision` |
| The two slices of the same `omega` | `SlideClosure.slice_a`, `slice_b`, and `boundary_edges`: complementary attaching-boundary paths |
| `close_pair` | `Runtime.closePair_cuts`: one common connector traversed in opposite directions, including implicit closing edges |
| Collar and connector clearance | `SlideClearance` and `SlideExterior.production_connector_disjoint_basis`: the supported slide fixes the region containing the basis family |
| `radial_collar`, `peripheral_with_certificate` | Same original core, same radial boundary, isolated meridional patch; the existing peripheral identification theorem applies to this collar data |
| `turns = slope - initial_linking` | `helix_corrects_slope`, `PeripheralHelix`: the whole helix has exactly the required signed meridional degree |
| `basis_polygon(i)`, `basis(count)` | `SlideBasis.vertex`, `BasisPerturbation.family`: independent copies of the core rectangle enclosing both punctures, not algebraic multiplication of a computed slide row |
| `as_curve`, `horizontal_vertex` | Common coordinates receive common perturbations; reversing or reindexing does not separately perturb the shared connector |
| `reference - projected_writhe` | `Evaluation.source_framing` and existing framing lemmas: the prescribed framing is retained through the evaluation convention |

The new `SkeinUV/LeConstructionCorrespondence.lean` exposes general constructor
facts for all parameters: radial subdivision, collar endpoints, exact helix
vertex count and degree correction, strict enclosure of both punctures by
every basis rectangle, and disjointness of distinct unperturbed basis copies.
The existing bounded-perturbation and fixed-region theorems cover the
admitted conversion and the exterior of the slide support. None is a test of
one selected knot or a finite range of basis indices.

The mathematical identification uses the already adopted results in their
proper roles: a regular neighborhood of the specified attaching arc, its
two complementary boundary paths closed by one exterior, the framed disk
slide after attachment, and the collar's longitude-plus-meridian curves.
The source audit identifies the operands of those results; it does not claim
that equality of linking numbers alone proves a peripheral identification,
or that equality of two writhe integers alone proves an ambient isotopy.

Reproduce from the repository root:

```
python3 lean/gen/check_le_construction.py
python3 -m unittest discover -s lean/gen -p test_le_construction.py -v
```

From `lean/`:

```
lake env lean -j 1 -M 8192 JonesRec/SkeinUV/LeConstructionCorrespondence.lean
```

As agreed, this verifies the reviewed code's mathematical constructs. It is
not a verified Python interpreter, parser for stored certificates, or proof
that a particular external execution used the reviewed files. Unsupported
presentations may be rejected; no universal coverage claim is made.
