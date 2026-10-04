# Addendum: new saved incident and basis bindings

Reviewed on 2026-10-04, source inspection only. Scope: the two new exporters, their emitted Lean modules, the pending manifest, and the immediate existing moving-pole consumers. No implementation, running-job input, notes, imports, versions, or commits were changed. No Lean/Sage computation was run. These modules are pending; this document does not accept their builds.

## Verdict

**These are relevant missing aliases for the existing fullincident moving-pole route, not a new speculative framework.** The incident module identifies the retained M1 matrix with the already proved actual first-pair transport. The basis module identifies the retained 13-by-4 basis with the actual Boundary13 weighted states. Both are needed to turn the already checked nineteen-term coefficient balances into a statement about actual finite sums.

I found no mathematical coordinate, sign, variable-order, or domain error in the inspected statements. The matrix and basis formulas are plausible exact identities with the right guard conditions. They remain unaccepted until their guarded Lean gates succeed. **Passing these aliases alone would not prove the moving-pole balance, full W2 readout, or full C174 transport.** They become another unconnected detour if the next work exports more aliases without assembling their explicit contracted consumer.

## 1. Saved incident matrix

[skein_811_color2_saved_incident_export.py](/Users/drakezhard/Projects/JonesRec/aj/bench/skein_811_color2_saved_incident_export.py:39) copies the sixteen `incident_M1_4x4` fractions from the pinned moving-pole packet. Variable order is v,N,X,Y, matching the existing actual first-axis matrix. Zero entries are retained as 0/1. The packet producer [skein_811_color2_first_axis_bundle.py](/Users/drakezhard/Projects/JonesRec/aj/bench/skein_811_color2_first_axis_bundle.py:25) identifies the nineteen terms as

`source[c], -shift(flux[j])*M[j,c] (j=0..3), +flux[c], -coefficient[i]*basis[i,c] (i=0..12)`.

Consequently the required orientation is row action: shifted flux multiplied on the right by M, with M[j,c]. The new alias preserves this orientation. `tailBits` orders the four coordinates as (00,01,10,11), matching the saved upper-triangular matrix and the actual tensor action. There is no transpose or swapped first-pair component.

The actual target is the complete weighted incident matrix: positive leaf, negative node, and the index factor. The copied M00 agrees with that product after cancellation; its denominator is `(X−N²)*(v⁴N²X−1)`, with the sign consistent with the negative index factor. The higher entries retain their mixed/off-diagonal terms. The alias does not replace M by its scalar diagonal rho1.

`denominator_nonzero` reconstructs each copied denominator from the existing factor bank. The special M00 factorization has the correct sign. Nonconstant denominators use the old-interior factor X−N², the self/mixed/color factors, and v,N units. Constants are ±1; the generated proofs do not require an unjustified characteristic-zero cast of another integer. The final `actual_saved_incident` assumes `k1<n` and `k2≤n`, exactly the available actual factor domain. Its extra v²−1 and X-unit guards are discharged from QGeneric. This does not extend transport through k1=n.

The guard JSON is not hash-checked inside the exporter itself, although the pending manifest pins it. This is not a logical soundness hole in the proposed Lean proof: a wrong factor recipe must still pass the explicit polynomial identity proved by `ring`. Do preserve the pinned exporter/input/module correspondence when the pending gate runs, rather than relabeling an edited source as the same attempt.

**Exact downstream consumer:** rewrite the matrix factor in each of the four transported original-flux components to the actual `incident` used by `K811Color2FirstAxisVectorTransport811.actual_flux_difference`. This connects the packed terms −shift(flux[j])*M[j,c] to the true next-index weighted source. The existing scalar balance only handles c=0; the new full matrix alias is needed for c=1,2,3.

## 2. Saved basis

[K811Color2FirstAxisSavedBasis811.lean](/Users/drakezhard/Projects/JonesRec/lean/JonesRec/Skein/K811Color2FirstAxisSavedBasis811.lean:17) copies all 52 entries, using six literal fractions. The row order matches `Boundary13State811.incident` and `shape`:

| Incident pair | Shapes |
| --- | --- |
| 00 | 1, retained pole |
| 01 | 1, X, retained pole |
| 10 | 1, retained pole, self pole |
| 11 | 1, X, retained pole, self pole, squared self pole |

The retained pole literal v⁴N²/(v⁴N²X−1) equals 1/(X−1/(v⁴N²)); the self pole v²/(v²X−1) and squared self pole v⁴/(v²X−1)² match the existing shapes. Their denominators are nonzero at every nonnegative lattice index under QGeneric. Thus it is correct that the basis-state identity has no strict k1<n assumption, even though the incident transport still requires one. Y/k2 is unused in these basis values because the original retained basis is independent of that variable; this is faithful serialization, not an omitted dependency.

`actual_saved_basis_state` contracts the four actual first-pair coordinates while retaining the original two tail bits t. The result is precisely `Boundary13State811.state (i,t)`. No higher coordinate is set to zero. The dimensions are 13-by-4 for the first-pair basis and 13-by-4=52 for the lifted state after all tail coordinates, not a thirteen-dimensional projection of the full state.

**Exact downstream consumer:** rewrite

`Σ_c (Σ_i coefficient13[i]*savedBasis[i,c])*actualState[c,t]`

as

`Σ_i coefficient13[i]*Boundary13State811.state(i,t)`.

This supplies actual source meaning for the thirteen basis terms in the fullincident coefficient law. It does not by itself identify their k1-summed moments with every saved 174-source slot; those later integration aliases remain necessary.

## 3. The next smallest real proof using both modules

The next task should assemble one complete actual moving-pole state balance, for all k1<n, k2≤n and fixed tail t:

`literal0(v,N,X,Y) * Σ_c actualState[c,t]`

`= originalFluxState(k1+1,t) − originalFluxState(k1,t)`

`  + Σ_i coefficient13(v,N,Y)[i]*Boundary13State811.state(i,t)`.

Here N=v^n, X=(v^k1)², Y=(v^k2)²; `coefficient13` must be the literal packet coefficients, not assumed coefficients or a chosen zero relation. The four source coordinates are all the same scalar `literal0`, as the existing source aliases record. This identity includes all four flux coordinates and the true weighted source. It can directly use:

1. `K811Color2FirstAxisOriginalActual811.actual_original_balance1/2/3`, plus the existing scalar c=0 balance;
2. the new saved M1 alias;
3. `K811Color2FirstAxisOriginalVector811.actual_original_flux_difference`;
4. the new saved basis-state contraction.

**Remaining exact prerequisites before this composition:** bind the original packed terms to their factored meanings. For terms 1–4 this means the negative shifted-flux/M1 products; term5 is the positive original flux; terms6–18 are the negative coefficient13/basis products. The packet’s external replay gives these meanings, but the new aliases do not prove those product bindings in Lean. The unshifted f0 alias already exists, and f1/f2/f3 are defined from original term5 leaves; shifted-flux aliases and coefficient13 literals/aliases must be connected on the strict actual domain. Do not replace the checked nineteen-term laws with another independent large polynomial proof if these exact product bindings suffice.

Once this actual state balance is proved, sum it over `Finset.range n` to obtain the complete strict old-box moving-pole reduction. Reuse the existing finite telescope: retain flux at k1=n and k1=0. Coefficient independence of k1 must be proved for the literal coefficient bank before taking it outside that sum. The n+1 upper zero does not remove the old n term. The old n face and new color faces n+1,n+2 are separate actual obligations before joining this contribution to W2.

The complete four-coordinate balance is the immediate measurable consumer, rather than another alias count. It supplies a required primitive for the existing `K811Color2MovingPoleColorReadout811.actual_first_color_moving_pole` contribution, whose outside remaining-color factor and sixteen-state contraction are already explicit. It remains one contribution, not the whole W2 readout.

## 4. Execution recommendation

Let the already queued incident gate run without editing its inputs; inspect its real outcome. Admit the small saved-basis gate under the same guard when the lane permits. If either proof fails, repair only the identified algebra/domain/elaboration issue and preserve the failed attempt. No heavy recalculation of physical readouts is needed for these aliases.

Then stop expanding the alias surface and write the complete actual contracted moving-pole balance above. A theorem still assuming the matrix/state transport, the coefficient balance, or a supplied source-zero premise does not meet that milestone. Finish its strict finite reduction and genuine faces before claiming W2 semantics or scheduling a broader semantic cohort.

The changes are justified if they are used this way. They should be reported as pending exact source bindings, followed by a completed actual contraction—not as a completed annihilation or source closure proof.
