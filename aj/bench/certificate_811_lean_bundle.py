#!/usr/bin/env python3
"""Batch generated unchecked Lean leaves without changing their namespace bodies.

The checked condition-0 leaves are immutable. Source and packed namespaces stay
unchanged; original leaf paths become import facades. Packed batches import source
batches directly. Downstream bulk builds should use manifest batch modules rather
than rebuilding hundreds of compatibility facades.

Repeat runs recover original contents from marked batch bodies plus the manifest's
verbatim import headers, verify hashes, and regenerate the same files. Previously
bundled leaves remain selected when extending a pilot to the full input set.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from pathlib import Path

REPO = Path(__file__).resolve().parents[2]
PREFIX = "JonesRec.Ore.Check.Ann"
FACADE = "-- Managed by certificate_811_lean_bundle.py; original namespace is in the imported batch.\n"


def sha(text: str) -> str:
    return hashlib.sha256(text.encode()).hexdigest()


def module_path(root: Path, module: str) -> Path:
    return root.joinpath(*module.split(".")).with_suffix(".lean")


def leaf_module(kind: str, leaf: int, family: str = "A811Target") -> str:
    suffix = "Leaves" if kind == "source" else "PackedLeaves"
    return f"{PREFIX}.{family}{suffix}.L{leaf}"


def split_imports(text: str) -> tuple[str, str, list[str]]:
    lines = text.splitlines(keepends=True)
    n = 0
    modules = []
    while n < len(lines) and lines[n].startswith("import "):
        line = lines[n].rstrip("\n")
        if not re.fullmatch(r"import [A-Za-z0-9_.]+", line):
            raise ValueError(f"Unsupported import header: {line!r}")
        modules.append(line.removeprefix("import "))
        n += 1
    if not modules:
        raise ValueError("Original leaf must have a plain import header")
    return "".join(lines[:n]), "".join(lines[n:]), modules


def markers(module: str) -> tuple[str, str]:
    return f"-- BEGIN BUNDLED MODULE {module}\n", f"-- END BUNDLED MODULE {module}\n"


def recover(root: Path, kind: str, leaf: int, old: dict, cache: dict,
            family: str = "A811Target") -> str:
    module = leaf_module(kind, leaf, family)
    text = module_path(root, module).read_text()
    metadata = old.get("leaf_metadata", {}).get(str(leaf), {}).get(kind)
    if not text.startswith(FACADE):
        if metadata and sha(text) != metadata["original_sha256"]:
            raise ValueError(f"Original leaf changed since last bundle: {module}")
        return text
    if metadata is None or sha(text) != metadata["facade_sha256"]:
        raise ValueError(f"Unrecognized or edited import facade: {module}")
    batch = metadata["batch_module"]
    if batch not in cache:
        cache[batch] = module_path(root, batch).read_text()
    batch_text = cache[batch]
    begin, end = markers(module)
    if batch_text.count(begin) != 1 or batch_text.count(end) != 1:
        raise ValueError(f"Missing/duplicate body markers: {module}")
    body = batch_text.split(begin, 1)[1].split(end, 1)[0]
    if sha(body) != metadata["body_sha256"]:
        raise ValueError(f"Edited retained namespace body: {module}")
    result = metadata["import_header"] + body
    if sha(result) != metadata["original_sha256"]:
        raise ValueError(f"Original reconstruction failed: {module}")
    return result


def put(path: Path, text: str) -> bool:
    if path.exists() and path.read_text() == text:
        return False
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".bundle-tmp")
    temporary.write_text(text)
    temporary.replace(path)
    return True


def bundle(args: argparse.Namespace) -> dict:
    root = args.lean_root.resolve()
    family = getattr(args, "family_prefix", "A811Target")
    if not re.fullmatch(r"[A-Za-z_][A-Za-z0-9_]*", family):
        raise ValueError("Family prefix must be a Lean identifier")
    kinds = {"source": f"{family}Leaves", "packed": f"{family}PackedLeaves"}
    batches = {"source": f"{family}LeafBatches", "packed": f"{family}PackedBatches"}
    protected_data = json.loads(args.protected_build.read_text()) if args.protected_build else {"results": []}
    protected = {int(row["leaf"]) for row in protected_data["results"]}
    if len(protected) != len(protected_data["results"]) or any(row["exit_code"] != 0 for row in protected_data["results"]):
        raise ValueError("Protected leaves must have distinct successful build results")
    old = json.loads(args.manifest.read_text()) if args.manifest.exists() else {}
    if old and old.get("schema") != 1:
        raise ValueError("Unsupported existing bundle manifest")
    available = {int(p.stem[1:]) for p in root.joinpath(*f"{PREFIX}.{kinds['source']}".split('.')).glob('L*.lean')}
    requested = {int(x) for x in args.leaves.split(',')} if args.leaves else available - protected
    if requested & protected:
        raise ValueError(f"Cannot bundle protected leaves: {sorted(requested & protected)}")
    selected = requested | {int(x) for x in old.get("leaf_metadata", {})}
    if selected - available or selected & protected:
        raise ValueError("Selection contains unavailable/protected leaves")
    protected_hashes = {
        leaf_module(kind, leaf, family): sha(module_path(root, leaf_module(kind, leaf, family)).read_text())
        for kind in kinds for leaf in sorted(protected)
    }
    if old and old["protected_sha256"] != protected_hashes:
        raise ValueError("A protected source/packed module changed since the pilot")
    cache, originals = {}, {}
    for leaf in sorted(selected):
        for kind in kinds:
            text = recover(root, kind, leaf, old, cache, family)
            header, body, imports = split_imports(text)
            module = leaf_module(kind, leaf, family)
            if body.count(f"namespace {module}\n") != 1 or not body.endswith(f"end {module}\n"):
                raise ValueError(f"Unexpected namespace boundary: {module}")
            if kind == "packed":
                for name in ("packedPositive", "packedNegative"):
                    if not re.search(rf"^noncomputable def {name}\s*:", body, re.M):
                        raise ValueError(f"Packed numeral must be noncomputable: {module}.{name}")
            originals[kind, leaf] = (text, header, body, imports)
    ordered = sorted(selected)
    groups = [ordered[i:i+args.batch_size] for i in range(0, len(ordered), args.batch_size)]
    source_owner = {leaf: f"{PREFIX}.{batches['source']}.B{group[0]}" for group in groups for leaf in group}
    manifest = {"schema": 1, "batch_size": args.batch_size,
                "protected_leaves": sorted(protected), "protected_sha256": protected_hashes,
                "source_modules": [], "packed_modules": [], "batches": [], "leaf_metadata": {}}
    writes = {}
    for group in groups:
        pair = {"leaves": group}
        for kind in kinds:
            batch = f"{PREFIX}.{batches[kind]}.B{group[0]}"
            manifest[f"{kind}_modules"].append(batch)
            pair[f"{kind}_module"] = batch
            imports, bodies = [], []
            for leaf in group:
                original, header, body, mods = originals[kind, leaf]
                for mod in mods:
                    m = re.fullmatch(re.escape(f"{PREFIX}.{kinds['source']}.L") + r"(\d+)", mod)
                    if kind == "packed" and m and int(m[1]) in source_owner:
                        mod = source_owner[int(m[1])]
                    if mod not in imports:
                        imports.append(mod)
                module = leaf_module(kind, leaf, family)
                begin, end = markers(module)
                bodies.append(begin + body + end)
                facade = FACADE + f"import {batch}\n"
                writes[module_path(root, module)] = facade
                manifest["leaf_metadata"].setdefault(str(leaf), {})[kind] = {
                    "batch_module": batch, "import_header": header,
                    "body_sha256": sha(body), "original_sha256": sha(original),
                    "facade_sha256": sha(facade),
                }
            writes[module_path(root, batch)] = "".join(f"import {m}\n" for m in imports) + "\n" + "\n".join(bodies)
        manifest["batches"].append(pair)
    old_modules = set(old.get("source_modules", []) + old.get("packed_modules", []))
    new_modules = set(manifest["source_modules"] + manifest["packed_modules"])
    stale = [module_path(root, m) for m in old_modules - new_modules]
    # Validate all input data before changing any file. Batch bodies go first, so
    # facades never point to a not-yet-created destination during a normal run.
    changed = 0
    if not args.dry_run:
        for path, content in sorted(writes.items(), key=lambda item: FACADE in item[1][:len(FACADE)]):
            changed += put(path, content)
        for path in stale:
            path.unlink()
            changed += 1
        for module, digest in protected_hashes.items():
            if sha(module_path(root, module).read_text()) != digest:
                raise RuntimeError(f"Protected module changed during bundling: {module}")
        changed += put(args.manifest, json.dumps(manifest, indent=2, sort_keys=True) + "\n")
    return {"selected_leaves": len(selected), "batches": len(groups),
            "protected_modules": len(protected_hashes), "changed_files": changed,
            "dry_run": args.dry_run, "manifest": str(args.manifest),
            "source_modules": manifest["source_modules"], "packed_modules": manifest["packed_modules"]}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--lean-root', type=Path, default=REPO/'lean')
    parser.add_argument('--family-prefix', default='A811Target')
    parser.add_argument('--protected-build', type=Path,
                        help='Successful input build report; default protects the original 46 scalar leaves')
    parser.add_argument('--manifest', type=Path)
    parser.add_argument('--leaves', help='Comma-separated unchecked leaves; omitted selects all unchecked leaves')
    parser.add_argument('--batch-size', type=int, default=8)
    parser.add_argument('--dry-run', action='store_true')
    args = parser.parse_args()
    if args.protected_build is None and args.family_prefix == 'A811Target':
        args.protected_build = REPO/'out/holonomic_source/parallel_811/kernel_target_condition0_literal_build.json'
    if args.manifest is None:
        name = 'kernel_target_leaf_batches.json' if args.family_prefix == 'A811Target' else f'{args.family_prefix}_leaf_batches.json'
        args.manifest = REPO/'out/holonomic_source/parallel_811'/name
    if args.batch_size < 1:
        parser.error('--batch-size must be positive')
    print(json.dumps(bundle(args), indent=2))


if __name__ == '__main__':
    main()
