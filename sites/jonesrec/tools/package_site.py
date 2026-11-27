"""Package the static app for hosting or opening directly from the filesystem."""
import json
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"


def main():
    target = ROOT / "release" / "JonesRec.zip"
    target.parent.mkdir(exist_ok=True)
    paths = [DIST / "assets/data/knots.json", DIST / "assets/notebooks/catalog.json",
             *sorted((DIST / "assets/knots").glob("*-space.json"))]
    data = {path.relative_to(DIST).as_posix(): json.loads(path.read_text()) for path in paths}
    entry = (DIST / "index.html").read_text()
    marker = '<script defer src="notebooks.js">'
    assert entry.count(marker) == 1
    # Classic scripts also work when the browser blocks file:// JSON requests.
    entry = entry.replace(marker, '<script defer src="assets/offline-data.js"></script>\n  ' + marker)
    temp = target.with_suffix(".tmp")
    with ZipFile(temp, "w", compression=ZIP_DEFLATED) as archive:
        for path in sorted(DIST.rglob("*")):
            if path.is_file() and path.name != "index.html" and not any(
                part.startswith(".") for part in path.relative_to(DIST).parts
            ):
                archive.write(path, path.relative_to(DIST))
        archive.writestr("assets/offline-data.js", "window.JROfflineAssets=" +
                         json.dumps(data, ensure_ascii=True, separators=(",", ":")) + ";\n")
        archive.writestr("index.html", entry)
    temp.replace(target)
    print(target)


if __name__ == "__main__":
    main()
