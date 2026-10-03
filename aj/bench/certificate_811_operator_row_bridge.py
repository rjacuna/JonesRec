"""Export exact raw/dense row bridges; no evaluation points or Jones colors.

Each generated module asks the Lean kernel to compare the existing integer
payloads, then applies the generic all-field evaluation theorem. Compile each
module through aj/memory_guard.py after LaurentOperatorRowBridge is built.
"""
import argparse
import collections
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows', type=int, nargs='+', required=True)
    parser.add_argument('--chunk-groups', type=int, default=0,
                        help='split into bounded groups, joined by the append theorem')
    args = parser.parse_args()
    destination = ROOT / 'lean/JonesRec/Ore/Check/K811/RawOperatorBridge'
    destination.mkdir(parents=True, exist_ok=True)
    grouped = collections.defaultdict(set)
    if args.chunk_groups:
        for b, j, e, c in json.loads((ROOT/'out/qholo/8_11_ahat.json').read_text())['coefficients']:
            grouped[b].add(j)
    for i in args.rows:
        if not 0 <= i < 14:
            raise ValueError('row must be between 0 and 13')
        path = destination / f'Row{i:02}.lean'
        proof = '  decide +kernel'
        extra_imports = ''
        if args.chunk_groups:
            if args.chunk_groups < 1:
                raise ValueError('chunk-groups must be positive')
            js = sorted(grouped[i])
            if js != list(range(js[0], js[-1]+1)):
                raise ValueError('non-contiguous raw groups need a separate layout binding')
            chunks = list(range(0, len(js), args.chunk_groups))
            chunk_dir = destination / f'Row{i:02}Chunks'
            chunk_dir.mkdir(exist_ok=True)
            left, right, names = [], [], []
            for part, start in enumerate(chunks):
                count = min(args.chunk_groups, len(js)-start)
                cell = f'((row{i:02}.2.drop {start}).take {count})'
                raw = f'((Ann.A811StoredOperatorRows.R{i}.groups.drop {start}).take {count})'
                ns = f'JonesRec.Ore.Check.K811.RawOperatorBridge.Row{i:02}Chunks.Part{part:02}'
                leaf = f'''import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row{i:02}
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R{i}
namespace {ns}
open JonesRec.Recon.LaurentOperatorRowBridge
set_option maxRecDepth 100000
set_option maxHeartbeats 0
theorem exact_terms : denseTerms {js[0]+start} {cell} =
    shiftTerms 140 (rawTerms 957 144 {raw}) := by decide +kernel
end {ns}
#print axioms {ns}.exact_terms
'''
                cp = chunk_dir/f'Part{part:02}.lean'
                if cp.exists() and cp.read_text() != leaf:
                    raise ValueError(f'preserve existing chunk: {cp}')
                cp.write_text(leaf)
                extra_imports += f'import {ns}\n'
                left.append(cell); right.append(raw); names.append(ns+'.exact_terms')
            def chain(items):
                return ' ++ '.join(items+['[]'])
            lhs = chain([f'(denseTerms {js[0]+start} {cell})' for start, cell in zip(chunks,left)])
            rhs = chain([f'(shiftTerms 140 (rawTerms 957 144 {raw}))' for raw in right])
            proof = f'''  change denseTerms {js[0]} ({chain(left)}) =
    shiftTerms 140 (rawTerms 957 144 ({chain(right)}))
  simp only [denseTerms_append,rawTerms_append,shiftTerms_append]
  change {lhs} = {rhs}
  rw [{', '.join(names)}]'''
        text = f'''import JonesRec.Recon.LaurentOperatorRowBridge
import JonesRec.Ore.Check.K811.Row{i:02}
import JonesRec.Ore.Check.Ann.A811StoredOperatorRows.R{i}
{extra_imports}

namespace JonesRec.Ore.Check.K811.RawOperatorBridge.Row{i:02}
open JonesRec.Recon.LaurentOperatorRowBridge JonesRec.Recon.LaurentOperatorPayload
open JonesRec.Ore.ListPoly Polynomial
set_option maxRecDepth 100000
set_option maxHeartbeats 0

theorem exact_terms : denseRowTerms row{i:02} =
    shiftTerms 140 (rawTerms 957 144 Ann.A811StoredOperatorRows.R{i}.groups) := by
{proof}

theorem coefficient_identity {{K : Type*}} [Field K] (q Q : K)
    (hq : q ≠ 0) (hQ : Q ≠ 0) :
    (rowZ row{i:02}).eval₂ (Polynomial.eval₂RingHom (Int.castRingHom K) q) Q =
      q^(140 : ℤ) * originalValue q Q 957 144 Ann.A811StoredOperatorRows.R{i}.groups :=
  eval_eq_of_terms_eq q Q hq hQ _ _ _ _ _ exact_terms

end JonesRec.Ore.Check.K811.RawOperatorBridge.Row{i:02}
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row{i:02}.exact_terms
#print axioms JonesRec.Ore.Check.K811.RawOperatorBridge.Row{i:02}.coefficient_identity
'''
        if path.exists() and path.read_text() != text:
            raise ValueError(f'preserve existing proof source: {path}')
        path.write_text(text)
        print(path.relative_to(ROOT))


if __name__ == '__main__':
    main()
