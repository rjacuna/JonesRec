"""Retain every stored Ore coefficient literally, with reversible monomial clearing.

The generated Lean theorem proves the coefficient normalization for any sequence.
It does not assert annihilation. No source hash substitutes for literal data.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import re
from collections import defaultdict
from pathlib import Path


def readback(path: Path, order: int, max_e: int, max_j: int):
    """Decode the emitted Lean literals independently of the in-memory data."""
    text = path.read_text()
    chunks = {}
    for name, literal in re.findall(r"def (row\d+chunk\d+) : List \(ℕ × ℤ\) := \[([^\n]*)\]", text):
        pairs = [(int(w), int(c)) for w, c in re.findall(r"\((\d+),\((-?\d+)\)\)", literal)]
        if ",".join(f"({w},({c}))" for w, c in pairs) != literal:
            raise ValueError("Unrecognized emitted coefficient literal")
        chunks[name] = pairs
    rows = {}
    for name, references in re.findall(r"def (row\d+) : List \(ℕ × ℤ\) := \[([^\n]*)\]\.flatten", text):
        rows[name] = [term for ref in references.split(",") for term in chunks[ref]]
    literal = re.search(r"def groups : JonesRec\.Recon\.LaurentOperatorPayload\.Groups := \[([^\n]*)\]", text)
    if literal is None:
        raise ValueError("Missing literal groups")
    groups = re.findall(r"\((\d+),(row\d+)\)", literal[1])
    if ",".join(f"({h},{name})" for h, name in groups) != literal[1]:
        raise ValueError("Unrecognized emitted group references")
    return [(order, max_j-int(h), max_e-w, c) for h, name in groups for w, c in rows[name]]


def export(source: Path, output: Path, module: str, chunk_size: int = 128):
    if not re.fullmatch(r"[A-Za-z_][A-Za-z_0-9]*(\.[A-Za-z_][A-Za-z_0-9]*)*", module):
        raise ValueError("Invalid module name")
    if chunk_size < 1:
        raise ValueError("Chunk size must be positive")
    raw = source.read_bytes()
    document = json.loads(raw)
    order, terms = document["order"], document["coefficients"]
    if type(order) is not int or order < 0 or not terms:
        raise ValueError("Nonempty operator with a nonnegative order required")
    seen = set()
    for term in terms:
        if len(term) != 4 or any(type(x) is not int for x in term):
            raise ValueError("Expected integer [E,Q,q,coefficient] rows")
        b, j, e, c = term
        if not 0 <= b <= order or j < 0 or c == 0 or (b, j, e) in seen:
            raise ValueError("Invalid or duplicated nonzero coefficient row")
        seen.add((b, j, e))
    max_e = max(0, max(t[2] for t in terms))
    max_j = max(t[1] for t in terms)
    by_order = [defaultdict(list) for _ in range(order + 1)]
    for b, j, e, c in terms:
        by_order[b][max_j - j].append((max_e - e, c))
    decoded = []
    bodies = []
    row_module = module + "Rows"
    row_dir = output.parent / (output.stem + "Rows")
    row_dir.mkdir(parents=True, exist_ok=True)
    digest = hashlib.sha256(raw).hexdigest()
    manifest = []
    for b, groups in enumerate(by_order):
        definitions, rows = [], []
        for row_index, (h, pairs) in enumerate(sorted(groups.items(), reverse=True)):
            pairs.sort(reverse=True)
            names = []
            for start in range(0, len(pairs), chunk_size):
                name = f"row{row_index}chunk{start // chunk_size}"
                names.append(name)
                literal = ",".join(f"({w},({c}))" for w, c in pairs[start:start+chunk_size])
                definitions.append(f"def {name} : List (ℕ × ℤ) := [{literal}]")
            row_name = f"row{row_index}"
            definitions.append(f"def {row_name} : List (ℕ × ℤ) := [{','.join(names)}].flatten")
            rows.append(f"({h},{row_name})")
            decoded.extend((b, max_j-h, max_e-w, c) for w, c in pairs)
        text = ("import JonesRec.Recon.LaurentOperatorPayload\n\n"
                f"/-! Literal coefficient payload, E-order {b}. Source SHA256: {digest}. -/\n"
                f"namespace {row_module}.R{b}\n"
                "set_option maxRecDepth 100000\n"
                + "\n".join(definitions) + "\n"
                + f"def groups : JonesRec.Recon.LaurentOperatorPayload.Groups := [{','.join(rows)}]\n"
                + f"end {row_module}.R{b}\n")
        target = row_dir / f"R{b}.lean"
        if not target.exists() or target.read_text() != text:
            target.write_text(text)
        bodies.append(f"{row_module}.R{b}.groups")
        manifest.append({"path": str(target), "module": f"{row_module}.R{b}",
                         "terms": sum(map(len, groups.values())),
                         "module_sha256": hashlib.sha256(text.encode()).hexdigest()})
    if sorted(decoded) != sorted(map(tuple, terms)):
        raise AssertionError("Literal sparse payload failed independent decoding")
    emitted = [term for b, item in enumerate(manifest)
               for term in readback(Path(item["path"]), b, max_e, max_j)]
    if sorted(emitted) != sorted(map(tuple, terms)):
        raise AssertionError("Emitted Lean text does not retain the original coefficients")
    imports = "".join(f"import {row_module}.R{b}\n" for b in range(order+1))
    text = imports + f"""
/-! The fixed stored operator, with all {len(terms)} literal coefficients.
Source SHA256: {digest}. No annihilation assertion is included. -/
namespace {module}
open JonesRec.Recon.LaurentOperatorPayload
open scoped BigOperators
noncomputable section
variable {{K : Type*}} [Field K]
def maxE : ℕ := {max_e}
def maxJ : ℕ := {max_j}
def payload : Fin {order+1} → Groups := ![{','.join(bodies)}]
def coefficient (q Q : K) (i : Fin {order+1}) : K :=
  originalValue q Q maxE maxJ (payload i)
def clearedCoefficient (W H : K) (i : Fin {order+1}) : K := value W H (payload i)
def action (q : K) (F : ℕ → K) (n : ℕ) : K :=
  ∑ i : Fin {order+1}, coefficient q (q^n) i * F (n+i.val)
def clearedAction (v : K) (F : ℕ → K) (n : ℕ) : K :=
  ∑ i : Fin {order+1}, clearedCoefficient (v^2) ((v^n)^2) i * F (n+i.val)
theorem coefficient_normalization (v : K) (hv : v ≠ 0) (n : ℕ) (i : Fin {order+1}) :
    coefficient (v^(-2 : ℤ)) ((v^(-2 : ℤ))^n) i =
      (v^(-2*(maxE : ℤ))*(v^n)^(-2*(maxJ : ℤ))) *
        clearedCoefficient (v^2) ((v^n)^2) i :=
  sequence_normalization v hv n maxE maxJ (payload i)
theorem action_normalization (v : K) (hv : v ≠ 0) (F : ℕ → K) (n : ℕ) :
    action (v^(-2 : ℤ)) F n =
      (v^(-2*(maxE : ℤ))*(v^n)^(-2*(maxJ : ℤ))) * clearedAction v F n := by
  simp only [action,coefficient_normalization v hv,clearedAction,mul_assoc,Finset.mul_sum]
#print axioms coefficient_normalization
#print axioms action_normalization
end
end {module}
"""
    if not output.exists() or output.read_text() != text:
        output.write_text(text)
    manifest.append({"path": str(output), "module": module,
                     "module_sha256": hashlib.sha256(text.encode()).hexdigest()})
    return {"source_sha256": digest, "term_count": len(terms), "order": order,
            "maxE": max_e, "maxJ": max_j, "decoded_rows_equal_original": True,
            "emitted_lean_rows_equal_original": True,
            "modules": manifest, "kernel_build_passed": False, "ann_all_proved": False}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--module", required=True)
    parser.add_argument("--chunk-size", type=int, default=128)
    args = parser.parse_args()
    print(json.dumps(export(args.input, args.output, args.module, args.chunk_size), indent=2))


if __name__ == "__main__":
    main()
