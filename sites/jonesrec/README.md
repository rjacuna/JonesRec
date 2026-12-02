# JonesRec · Rolfsen’s table

The table shows spatial drawings of the unknot and the 249 prime knots through ten crossings. Click a drawing to open that knot.

The circular preview on each knot record shows a Tachyon ray-traced still of the soap film and its gold boundary. Click it to open the interactive surface in [SeifertSurface](https://rjacuna.github.io/SeifertSurface/).

Each knot has tabs for the Jones function, Â, the specialization of Â, the A-polynomial, the Habiro coefficients, Ĥ, and the specialization of Ĥ. The A-polynomial uses Culler’s tabulation with the abelian factor restored. The specialization sets q = 1, E = L, and Q = M² and keeps the resulting integer coefficients. FLINT factors each polynomial exactly. The factor list groups the positive L degrees and displays nontrivial content separately. Use **Factor** in the Content card to see its factors in increasing degree in M. The Jones and Habiro tabs show the first ten available values, with Load more for longer tables. The Jones tab links to Takata’s closed form for two-bridge knots. Other available closed forms start folded above the values. The Habiro tab displays the defining cyclotomic expansion above its coefficients. The expression previews end with an ellipsis if they overflow. Open the triangle to see the terms wrap. Operator notation uses E for forward shift and Q for multiplication by q to the power of the sequence index.

Two-bridge records also show their Schubert parameters. **Lê’s box** has an
orbitable view of λ, ℒ₀ and ℛ₀ with a live projection and colored Morse word.
Lock a regular cut to see the two Morse diagrams or the composed fusion diagram.
**Slide relations** starts from the shared position, slides to ℛ₀ and back,
then to ℒ₀ and back. It displays the defining skein relation and the expanded
rows available in the atlas.

## Open the atlas

**Load more** shows all bundled values first. It then computes one further exact Jones value or Habiro coefficient for any knot in the table. A background worker uses Flintell’s FLINT WebAssembly build. It extends a stored recurrence from the most recent exact values when that recurrence has passed exact checks against the atlas data. For torus-knot Jones values it uses Morton’s formula. Where a recurrence is unavailable or the step is singular or inexact, it uses the Jones formula or fusion evaluator, with cyclotomic inversion for Habiro coefficients. The inversion reuses bundled coefficients and Jones polynomials at every available index. There is no preset last color. Larger colors and braids on more strands can take longer, and you can stop a computation while it is running.

From the repository root, run `python3 sites/jonesrec/tools/package_site.py` to generate the offline ZIP. Unzip `sites/jonesrec/release/JonesRec.zip` and open `index.html` in a browser. The drawings, functions, coefficients, operators, and typesetter work offline.

To open `dist/index.html` directly, run `python3 sites/jonesrec/tools/package_site.py --prepare-local` first. Rerun it after regenerating the data or rebuilding the evaluator.

To serve the source checkout locally, run this command from the JonesRec root.

```sh
python3 -m http.server 8734 --bind 127.0.0.1 --directory sites/jonesrec/dist
```

Open <http://127.0.0.1:8734/>. Bookmarks can point to the [Habiro annihilator of 8₁₁](http://127.0.0.1:8734/#record/8_11/hhat) or the [A-polynomial of 4₁](http://127.0.0.1:8734/#record/4_1/apoly).

## Run a Mathematica operator export

Install HolonomicFunctions from [RISCErgoSum](https://www3.risc.jku.at/research/combinat/software/ergosum/installation.html). In a fresh notebook kernel, evaluate the export's ``Needs["RISC`HolonomicFunctions`"]`` line in its own input cell, then evaluate the rest of the export.

For a saved export on macOS, pass the file as standard input to the Wolfram kernel. With Wolfram 14.3, the installed RISC package loads in this mode. Loading through `wolframscript -file` exits before evaluating the export.

```sh
/Applications/Wolfram.app/Contents/MacOS/WolframKernel -noprompt < export.wl
```

## Regenerate the data

Use a Sage environment with JonesRec, SnapPy, database_knotinfo installed, and access to the JonesRec databases. The recurrence verifier also uses Node. The classical factor exporter uses a C compiler and FLINT through pkg-config. Its bundled input contains the 150 reduced [A-polynomials tabulated by Marc Culler](https://homepages.math.uic.edu/~culler/Apolynomials/). The exporter restores the abelian factor.

Activate the Emscripten SDK before building the browser evaluator. The build script uses the sibling [Flintell checkout](https://github.com/rjacuna/flintell) by default and accepts its path as an argument.

```sh
sage -python sites/jonesrec/tools/export_records.py
sage -python sites/jonesrec/tools/export_objects.py
sage -python sites/jonesrec/tools/export_classical.py
sage -python sites/jonesrec/tools/export_formulas.py
sage -python sites/jonesrec/tools/export_fusion.py
bash sites/jonesrec/tools/build_website_flint.sh
sage -python sites/jonesrec/tools/export_knots.py
sage -python sites/jonesrec/tools/export_table.py
sage -python sites/jonesrec/tools/export_table_sequences.py
sage -python sites/jonesrec/tools/export_le_explorer.py
python3 sites/jonesrec/tools/package_site.py
```

For a static host, pass `--static-directory` and an empty destination directory to the packager. See [Data sources](dist/credits.html) for attributions and licenses.

To regenerate the circular previews, run `python3 sites/jonesrec/tools/export_seifert_previews.py /path/to/rolfsen-film-cache --tachyon /path/to/tachyon --overwrite`. This uses Node, Tachyon, `cwebp`, and the scene exporter from the sibling SeifertSurface checkout.
