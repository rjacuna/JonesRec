# Notes for the JonesRec paper

These are independent mathematical notes, written for assembly into a paper. Each introduces its objects, states the result it uses, and gives the argument. The style follows the short theorem-and-proof exposition of the CriticalValues Hexagon manuscript.

Read [the complete collection](notes.pdf), or use the individual PDFs in `pdf/`. The editable bodies are in `notes/`; they can be rearranged without copying their preambles. `notes.tex` assembles the collection. `references.tex` is the shared bibliography.

## Contents

| Note | Subject | Main source area |
|---|---|---|
| [01](pdf/01-temperley-lieb.pdf) | TL categories, the tensor isomorphism, and the Kauffman bracket skein category | `lean/JonesRec/TL` |
| [02](pdf/02-fusion-and-six-j.pdf) | Jones–Wenzl projectors, fusion, six-j coefficients, and crossings | `TL`, `QSeries`, `skein/recoupling.py` |
| [03](pdf/03-jones-from-a-plat.pdf) | The plat algorithm for the colored Jones polynomial | `Engine/Plat`, `Recon/Plat`, `skein` |
| [04](pdf/04-exact-reconstruction.pdf) | Degree bounds, interpolation, CRT, and recurrence discovery | `Recon`, `aj` |
| [05](pdf/05-ore-annihilators.pdf) | Ore algebras, localization, annihilator ideals, and their ranks | `Ore` |
| [06](pdf/06-q-holonomicity.pdf) | The proofs of q-holonomicity of J and C | `Holonomic` |
| [07](pdf/07-habiro-and-transfer.pdf) | Habiro inversion, Hhat, conjugation, and certified finite transport | `Habiro*`, Newton trace systems |
| [08](pdf/08-le-and-peripheral-annihilation.pdf) | Lê's construction, peripheral inclusion, and the two quantum/classical comparisons | `SkeinUV`, two-bridge geometry |
| [09](pdf/09-geometry-and-morse-words.pdf) | Insertion geometry, enhancement, and the complete sweep argument | `twobridge`, geometry correspondence |
| [10](pdf/10-production-of-u-and-v.pdf) | Sparse fusion, the gamma action, reconstruction, and U/V assembly | `SkeinUV`, symbolic fusion |
| [11](pdf/11-empty-skein-certificates.pdf) | Semilinear peripheral action and exact empty-skein annihilation certificates | `AnnihilationCertificate`, `aj` |
| [12](pdf/12-minimality.pdf) | Garoufalidis–Koutschan, complete factor families, Casoratians, and minimality | `Ore`, `minimality` |
| [13](pdf/13-character-varieties.pdf) | Riley presentations, boundary maps, cyclicity, and multiplicity | `Character` |
| [14](pdf/14-parabolic-skeins.pdf) | The parabolic-skein and triangulation-elimination subproject | Root elimination scripts |
| [15](pdf/15-proof-and-computation.pdf) | The mathematical scope of algorithms, certificates, source correspondence, and the API | `jonesrec`, certificate exporters |

## Conventions

- $E f(n)=f(n+1)$, $Q f(n)=q^n f(n)$, and $EQ=qQE$.
- $t$ is the Kauffman bracket parameter, $q=t^{-4}$, and color $n$ has dimension $N=n+1$.
- $J_K(N)$ is reduced, with $J_{\bigcirc}(N)=1$. The zero-based sequence is $F(n)=J_K(n+1)$.
- The basis-loop insertion is $\gamma$. The letters $(x,y,z)$ remain spatial coordinates.
- The annihilator ideal has rank one over the localized Ore algebra. The cyclic quotient has coefficient-field dimension equal to the minimal recurrence order.
- $\widehat P=\widehat A$ compares localized quantum generators. The AJ conjecture compares a classical specialization with the classical boundary polynomial.

## Source map and builds

[SOURCE_MAP.md](SOURCE_MAP.md) links the arguments to their current Lean declarations and Python entry points. It distinguishes proved algebraic statements from the named geometric literature interfaces. It is separate from the mathematical prose so that the notes can be reused in the paper.

Run `python3 build.py` in this directory to compile the collection and all fifteen individual notes. The build uses pdfLaTeX, Palatino text and mathematics, and the short proof style of the sample manuscript. Build intermediates stay in `build/`.
