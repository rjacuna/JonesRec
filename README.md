# JonesRec — the quantum A-ideal of Brown–Jordan, with our elimination step

Brown–Jordan (*Parabolic skein modules*, arXiv:2505.14836) build, from an ideal
triangulation of a knot complement, a quantum torus with generators
`M, L` (meridian, longitude), thread monodromies `r_i` and skeletal variables
`Y_j`, and a left ideal of "bulk" relations (one per tetrahedron). Their
localised quantum A-ideal is `C_q[M^±,L^±] ∩ (I_thr + I_bulk)` (their Thm 1.6),
obtained by eliminating the `Y_j`, specialising the `r_i` to scalars and
eliminating the inverses. Their code ([vendor/quantum-A-polynomial](vendor/quantum-A-polynomial),
no licence file; used here as a submodule, not copied) produces the ideal in
minutes for up to 11 tetrahedra and does the elimination in one shot, which
finishes for 3₁ and 4₁ and stalls on 5₂.

This repository keeps their setup and replaces the elimination by the staged
one that made Dimofte's construction work in
[~/Projects/apoly/dimofte](../apoly/dimofte): eliminate one skeletal variable
at a time, and specialise every thread monodromy the moment it has become
central. Optionally the coefficients are specialised to `q^{1/2} = q₀ ∈ GF(p)`
and reconstructed (the CRT recipe of `apoly/dimofte_hc`), although
`apoly/Dimofte.md` §8.3 measured that this does not pay when the cost is
combinatorial.

* `bj_export.sage KNOT` — run Brown–Jordan's setup and dump the G-algebra
  (generators, q-commutation exponents, bulk relations, thread relations) to
  `out/KNOT.json`.
* `elim.sage out/KNOT.json` — staged elimination; prints the ideal in `M, L`.

Requires SageMath with SnapPy (`sage -pip install snappy`), Singular's Plural.
