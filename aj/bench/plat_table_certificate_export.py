"""Export proposed 8_11 F113 tables as independent kernel obligations.

The JSON is untrusted. Each local step, initial cups and final boundary
evaluation is proved by kernel reduction; no producer equality is admitted.
"""
import argparse
import hashlib
import json
from pathlib import Path


def export(data_path, destination):
    data_path, destination = Path(data_path), Path(destination)
    data = json.loads(data_path.read_text())
    expected = dict(strands=4, word=[2,2,-1,2,2,-1,-1,2],
                    bottom_plan=[0,0], top_plan=[0,0], writhe=4)
    if data['presentation'] != expected or data['prime'] != 113 or data['A'] != 12:
        raise ValueError('this Lean presentation binding is only the stored p811 at F113,A12')
    n = data['color']
    paths, states = data['paths'], data['states']
    if not isinstance(n,int) or not 0 <= n <= 12 or len(states) != 9:
        raise ValueError('invalid bounded color or transition count')
    for path in paths:
        if len(path) != 5 or any(not isinstance(x,int) or x<0 for x in path):
            raise ValueError('invalid path proposal')
    for state in states:
        if len(state) != len(paths) or any(not isinstance(x,int) or not 0<=x<113 for x in state):
            raise ValueError('invalid state proposal')
    value = data['normalized']
    if not isinstance(value,int) or not 0 <= value < 113:
        raise ValueError('invalid proposed normalized value')
    with data_path.open('rb') as stream:
        sha = hashlib.file_digest(stream,'sha256').hexdigest()
    lines = ['import JonesRec.Engine.Plat.TableCertificate',
             'import JonesRec.Ore.Check.K811.Jones113Prelude',
             f'-- Untrusted table proposal SHA256 {sha}; every equality below is checked.',
             f'namespace JonesRec.Ore.Check.K811.Jones113.Color{n}Table',
             'open JonesRec.Engine.Plat',
             'set_option maxHeartbeats 0', 'set_option maxRecDepth 100000']
    for i, state in enumerate(states):
        entries = ', '.join('(['+','.join(map(str,path))+'], '+str(x)+')'
                            for path,x in zip(paths,state))
        lines.append(f'def table{i} : List (List ℕ × ZMod 113) := [{entries}]')
    lines += [f'theorem initial : listTab (paths {n} (2 * PlatSources.p811.b))',
              f'    (cupVec (12 : ZMod 113) {n} (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)) = table0 := by',
              '  decide +kernel']
    for i, letter in enumerate(expected['word']):
        lines += [f'theorem transition{i} : stepList (12 : ZMod 113) {n}',
                  f'    (paths {n} (2 * PlatSources.p811.b)) table{i} ({letter} : ℤ) = table{i+1} := by',
                  '  decide +kernel']
    lines += [f'theorem replay : TableReplay (12 : ZMod 113) {n} (paths {n} (2 * PlatSources.p811.b))',
              '    PlatSources.p811.word',
              f'    (listTab (paths {n} (2 * PlatSources.p811.b))',
              f'      (cupVec (12 : ZMod 113) {n} (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot))) table8 := by',
              '  rw [initial]',
              '  exact '+''.join(f'TableReplay.cons transition{i} (' for i in range(8))+
              'TableReplay.nil table8'+')'*8]
    lines += [f'theorem engine_color{n} : EngineP.jones (12 : ZMod 113) PlatSources.p811 {n} = {value} := by',
              '  unfold EngineP.jones EngineP.closure',
              f'  rw [closureP_of_tableReplay (12 : ZMod 113) {n} (2 * PlatSources.p811.b)',
              '    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.bot)',
              '    (cupPlan (2 * PlatSources.p811.b) PlatSources.p811.top)',
              '    PlatSources.p811.word table8 replay]',
              '  decide +kernel', f'#print axioms engine_color{n}',
              f'end JonesRec.Ore.Check.K811.Jones113.Color{n}Table', '']
    with destination.open('x') as stream:
        stream.write('\n'.join(lines))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('data', type=Path)
    parser.add_argument('output', type=Path)
    args = parser.parse_args()
    export(args.data,args.output)
