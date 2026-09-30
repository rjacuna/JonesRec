# Generators for `lean/JonesRec/Ore/Check/K811/`

The data layer of the formal exclusion of order 10 of Â(8_11) at q = 2. Regenerate (byte-identical) with:

    cd lean/gen/k811
    sage -python prep.py      # reads out/qholo/8_11_ahat.json, the honest J values and R_8_11_g2.json; writes prep.pkl
    python3 gen_rows.py       # Row00..Row13.lean: the cells of Ahat(8_11) (times q^140, so the coefficients are integral)
    python3 gen_rest.py       # RData, Ident00..13, LinkData, EpsData: and re-checks every identity independently

`R_8_11_g2.json` fixes the cofactor R (Ahat_2 = X R) with the normalisation the certificates were made for: the
d-curvature matrix of `Check/DCurv811Data.lean` is built from exactly these coefficients mod 89, so another scalar
multiple of R would change it. `epssearch.py` found the point (M = 3, p = 13) of the eps certificate. `prep.pkl` is an
intermediate file and is not tracked.
