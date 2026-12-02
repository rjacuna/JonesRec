"""Package the Rolfsen table for static hosting or offline browsing."""
import argparse
import base64
import json
import shutil
from pathlib import Path
from zipfile import ZIP_DEFLATED, ZipFile

from offline_objects import offline_script

ROOT = Path(__file__).resolve().parents[1]
DIST = ROOT / "dist"
OFFLINE_OBJECTS = Path("assets/offline-objects")


def offline_files(files):
    """Yield the same offline assets for direct local browsing and the ZIP."""
    for path, relative in files:
        if is_coefficient_shard(relative):
            shard = Path(*relative.parts[2:]).with_suffix(".js")
            yield OFFLINE_OBJECTS / shard, offline_script(path)

    evaluator = DIST / "assets/objects/evaluator"
    if (evaluator / "worker.js").is_file():
        binary = base64.b64encode((evaluator / "flint.wasm").read_bytes()).decode("ascii")
        source = ((evaluator / "flint.js").read_text() + "\n" +
                  "globalThis.JRFlintBytes=Uint8Array.from(atob(" + json.dumps(binary) +
                  "),c=>c.charCodeAt(0));\n" + (evaluator / "fusion.js").read_text() +
                  "\n" + (evaluator / "worker.js").read_text())
        script = 'JRObjectAsset("evaluator-offline",' + json.dumps(source) + ");\n"
        yield OFFLINE_OBJECTS / "evaluator-offline.js", script.encode("ascii")


def is_coefficient_shard(relative):
    return relative.suffix == ".bin" and relative.parts[:2] == ("assets", "objects")


def site_files():
    """Include only assets used by the Rolfsen table and its data credits."""
    table_script = (DIST / 'assets/table/index.js').read_text()
    table = json.loads(table_script.split('=',1)[1].strip().removesuffix(';'))
    paths = {Path(name) for name in ('index.html', 'credits.html', 'app.js', 'app.css',
        'objects.js', 'objects.css', 'copy-export.js', 'le-explorer.js', 'assets/mark.svg', 'assets/table/index.js',
        'assets/records/SOURCES.txt', 'assets/records/COPYING.txt')}
    paths.update(Path(entry['image']) for entry in table)
    paths.update(Path('assets/seifert') / (entry['id'] + '.webp') for entry in table)
    paths.update(Path('assets/le')/name for name in ('presentations.js','explorer-template.js','insertion-cuts.js'))
    paths.update(Path('assets/le')/(entry['id']+'-explorer.js') for entry in table if entry['twoBridge'])
    paths.update(path.relative_to(DIST) for folder in ('assets/objects', 'assets/fonts')
                 for path in (DIST / folder).rglob('*')
                 if path.is_file() and not any(part.startswith('.') for part in path.relative_to(DIST).parts))
    for relative in sorted(paths):
        path = DIST / relative
        if not path.is_file():
            raise FileNotFoundError(f'Missing atlas asset: {relative}')
        yield path, relative


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--static-directory", type=Path, help="stage the hosted files in an empty directory")
    mode.add_argument("--prepare-local", action="store_true", help="prepare dist/index.html for direct offline browsing")
    args = parser.parse_args()
    if args.prepare_local:
        for relative, content in offline_files(site_files()):
            target = DIST / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            target.write_bytes(content)
        print(DIST / "index.html")
        return
    static = args.static_directory
    if static is not None:
        static.mkdir(parents=True, exist_ok=True)
        if any(static.iterdir()):
            parser.error("the static destination must be empty")
        for path, relative in site_files():
            target = static / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            shutil.copy2(path, target)
        return
    target = ROOT / "release" / "JonesRec.zip"
    target.parent.mkdir(exist_ok=True)
    temporary = target.with_suffix(".tmp")
    with ZipFile(temporary, "w", compression=ZIP_DEFLATED, compresslevel=6) as archive:
        files = list(site_files())
        for path, relative in files:
            if relative == Path("index.html"):
                entry = path.read_text().replace("<head>", '<head>\n    <meta name="jr-script-archive" content="1">', 1)
                archive.writestr("index.html", entry)
            elif not is_coefficient_shard(relative):
                archive.write(path, relative)
        for relative, content in offline_files(files):
            archive.writestr(relative.as_posix(), content)
    temporary.replace(target)
    print(f"{target} ({target.stat().st_size / (1024**2):.1f} MiB)")


if __name__ == "__main__":
    main()
