# JonesRec knot explorer

A static single-page app for exploring JonesRec’s public SageMath interface. Serve the contents of `dist/` at the root of a static host or in a subdirectory. Hash links open a particular knot, notebook or cell directly.

```sh
python3 -m http.server 8734 --bind 127.0.0.1 --directory dist
```

Open <http://127.0.0.1:8734/>. The explorer uses exact values exported from JonesRec. Run the displayed code in a local SageMath notebook for new computations. The notebook reader displays recorded output and locally rendered geometry. Downloads contain the public notebook examples.

## Regenerate the assets

From the JonesRec checkout, use the Sage installation that has JonesRec and its data. The app ships the exported assets.

```sh
sage -python sites/jonesrec/tools/export_data.py
sage -python sites/jonesrec/tools/export_knots.py
sage -python sites/jonesrec/tools/export_notebooks.py
python3 sites/jonesrec/tools/package_site.py
```

Extract `release/JonesRec.zip` and open its `index.html` to use the app offline. The spatial views, notebook catalog and recorded outputs are included in the archive.
