# Specialization obstruction and skein applications

Status: 2026-10-09, branch `newplan`.

## Checked obstruction theorem

Let R be any commutative ring, h∈R, and f:P→S an R-linear map. Assume
multiplication by h is injective on S. Neither P nor S needs a ring
structure, finite rank, or a generic fraction-field construction. Put
K=ker f, N=im f, C=S/N, and εV=V/hV. Define θ:εP→εS by reduction.
There is a canonical surjective R-linear map

    δ: ker θ → C[h]

whose kernel is the image of εK→ker θ. Thus

    0 → image(εK→εP) → ker θ → C[h] → 0,
    ker θ / image(εK→εP) ≃ C[h].

Here C[h] denotes the kernel of multiplication by h on C. The initial
term is an image; no injection of εK into εP is assumed.

`Character/SpecializationObstruction.lean` proves this directly:

- `residueMap` constructs θ on the quotients by h.
- `tensorResidueEquiv` identifies (R/(h))⊗V with V/hV, and
  `tensorResidueEquiv_natural` proves compatibility with the specialized map.
- `dividedValue` divides f(t) by h for a representative of a classical
  relation, using the injectivity hypothesis on S.
- `representativeObstruction` sends f(t)=h*s to [s]∈C[h].
- `obstruction` descends this map to ker θ and proves independence of
  representatives through the quotient universal property.
- `specializedOldRelations` constructs the map with domain εK.
- `obstruction_exact`, `obstruction_surjective`, and `obstructionEquiv`
  establish exactness and the quotient isomorphism.
- `commutes_iff_no_cokernel_torsion` and `no_torsion_iff_saturated` show
  that commutation is equivalent to h*s∈N ⇒ s∈N.
- `obstructionEquiv_of_free` derives the injectivity hypothesis from
  freeness of S over a domain and h≠0, with no finite-rank requirement.

This is an R-module theorem. The current Lean interface does not assert
that the isomorphism is linear over an additional longitude polynomial
ring. Consequently the stronger presentation C[h]≃k[L]/(g/A), including
its longitude action, is not claimed as a formalized result in this file.

## Relation to Stacks and derived specialization

For h a nonzerodivisor on R, the free resolution

    0 → R --h--> R → R/(h) → 0

computes Tor₁^R(R/(h),C) as ker(h:C→C)=C[h]. Equivalently this is the
negative first homology of derived specialization of the cokernel.
See [Stacks, Tor groups and flatness, §10.75](https://stacks.math.columbia.edu/tag/00LY)
and [tensor products, tag 00CV](https://stacks.math.columbia.edu/tag/00CV).
The Lean proof does not import the obstruction conclusion as an axiom;
it constructs the connecting map explicitly. The identification with the
abstract derived-functor `Tor` API remains the stated literature interpretation.

## The actual skein action

For a knot K⊂S³, write Y=S³\νK. Before meridian localization, take

    R=C[t±1]_(t+1), h=t+1,
    B=R⊗S(T²), S=R⊗S(Y), v=empty link,
    Θ(b)=b·v, N=image Θ, C=S/N.

B is generally noncommutative. It acts on S, and the action on v is
R-linear. `SkeinBoundaryApplication.emptyLinkAction` constructs exactly
this kind of map from a ring action and its coefficient scalar tower.
`skeinObstruction` applies the checked theorem to it;
`skeinObstruction_of_free` uses the literature freeness input to establish
the ambient parameter-torsion-freeness condition.

Under the classical skein identifications, εB is the boundary character
coordinate algebra and εS is the universal character algebra of Y.
Reduction to the usual character-variety coordinate ring requires
reducedness, which is an additional input and is established for two-bridge
knots. The specialized map identifies with pullback along restriction of
characters. `classicalKernelEquiv` and `classicalSkeinObstruction` transport
the obstruction theorem through precisely these identifications and the
commuting restriction map. They do not assume equality of the two kernels.

The regular t=-1 localization is compatible with the boundary Ore rule
LM=t²ML: σ(t)=t, σ(M)=t²M, hence σ(h)=h and the residue twist is trivial.
With q=t², q−1=(t−1)(t+1); over the indicated complex localization t−1 is a
unit. This comparison is not asserted over the unlocalized integral ring,
where the two signs and the prime 2 require care. The general Lean theorem
accepts either parameter h directly, including q−1 over Z[q±1].

## Localized degree/order application

After meridian localization and the appropriate eigenvalue extension, use
the regular coefficient PID R and the classical coefficient field k.
The degree application uses a regular *polynomial Ore boundary model* B
with specialized source k[L], and generic source F[L;σ]. This is a separate
presentation from the full unlocalized boundary skein algebra. Identifying
these presentations with the desired peripheral image is an explicit
external input; a Laurent source is not silently identified with k[L].

In `SkeinBoundaryApplication.lean`, `specializedImageAction` is obtained by
base change of Θ:B→image Θ. Its surjectivity is proved from the source
presentation and tensor right exactness. `classicalComparison` is the
base change of the actual inclusion image Θ⊂S, followed by the character
identification. Consequently the comparison map is constructed rather
than provided as an unrelated map.

With a finite free localized S, character identification E≃k⊗S, longitude
λ, monic cyclic kernel generator g, and the commuting evaluation action,
`skein_degree_bounds` proves

    deg minpoly(λ) ≤ deg g = rank_R(image Θ) ≤ deg charpoly(μλ).

`skein_minimum_order_bounds` constructs the generic action on that same
image lattice by base change and proves that a minimum peripheral Ore
relation has order deg g, with the same bounds. Its minimum-order and
kernel hypotheses specify the peripheral generator; they assert no
minimum-order value, degree/rank equality, or AJ bound as an input.

## Exact literature inputs and scope

- [Lê, math/0407521](https://arxiv.org/pdf/math/0407521), Theorem 2 and
  §5.7: for a two-bridge knot b(p,m), the exterior skein module is free
  over C[t±1,x] with basis 1,y,…,y^((p−1)/2). Remark 5.7 extends this
  freeness statement to Z[t±1,x]. Corollary 5.8 identifies its classical
  specialization with the reduced character coordinate ring. Freeness
  over this polynomial coefficient ring supplies the corresponding
  localized freeness used in the application.
- [Lê–Tran, 1111.5258](https://arxiv.org/pdf/1111.5258), §3.2: classical
  skein specialization is the universal character algebra; reducedness
  is needed to identify it with the reduced character ring. Their §3.4
  defines the regular DVR localization, and Lemma 3.2 identifies the
  specialized localized boundary map.
- Lê–Tran, Lemma 3.4: **if** the classical localized boundary map is
  surjective and the localized skein module is finitely generated, then
  the localized quantum boundary map is surjective. We do not assume
  these surjectivities in the obstruction theorem. If the quantum map
  is surjective, C=0 and the obstruction vanishes.
- [Stacks, Nakayama, tag 00DV](https://stacks.math.columbia.edu/tag/00DV)
  and [finite torsion-free modules over a PID, tag 0549](https://stacks.math.columbia.edu/tag/0549)
  are the commutative-algebra inputs underlying the earlier degree proof.

These are applications under explicit literature hypotheses for whichever
knot K satisfies them. They are not a claim that Lê–Tran prove finite
freeness or reducedness for every knot in S³. The repository does not yet
construct the topological exterior skein module from embedded links in
Lean; the module/action, localization, and character identifications are
ordinary parameters of the application theorems, as allowed by the
literature-based scope of this task. No new global axioms are introduced.

All new printed declarations depend only on Lean's standard axioms
`propext`, `Classical.choice`, and `Quot.sound`. Stored 8_11 Jones
annihilation, minimality, and identification with the peripheral generator
remain deferred.
