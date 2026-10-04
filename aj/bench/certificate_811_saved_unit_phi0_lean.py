"""Emit bounded literal coefficient identities for original phi0 triples."""
import json,argparse
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
def polynomial(terms):
    xs=[]
    for e,c in terms:
        factors=[f'({c} : K)']+[f'{v}^{n}' for v,n in zip(['v','N','Z'],e) if n]
        xs.append('*'.join(factors))
    return '('+' + '.join(xs)+')' if xs else '(0 : K)'
def emit(r,dest):
    name=f'Channel{r["channel"]:02d}{r["role"].title()}{r["index"]:02d}'
    ns='JonesRec.Holonomic.SavedUnitPhi0Bindings811.'+name
    lines=['import Mathlib.Tactic','set_option autoImplicit false',f'namespace {ns}','variable {K : Type*} [Field K]','set_option maxHeartbeats 3000000','set_option maxRecDepth 10000']
    for k in ['original','basis','unit','residue']:
        for part in ['numerator','denominator']:
            lines.append(f'def {k}_{part} (v N Z : K) : K := '+polynomial(r[k][part]))
        lines.append(f'def {k} (v N Z : K) : K := {k}_numerator v N Z / {k}_denominator v N Z')
    active=[k for k in ['basis','unit','residue'] if r[k]['numerator']]
    guards=['original']+active if len(active)>1 else []
    if guards and sum(len(t) for k in ['original','basis','unit','residue'] for t in r[k].values())>40:
        raise ValueError('use shared-denominator packed leaves; full fraction expansion exceeded memory cap')
    lines+=['theorem coefficient_binding (v N Z : K)']+[f'    (h{k} : {k}_denominator v N Z ≠ 0)' for k in guards]+['    : original v N Z = basis v N Z + unit v N Z + residue v N Z := by']
    defs=[k+s for k in ['original','basis','unit','residue'] for s in ['', '_numerator','_denominator']]
    if guards:
        lines+=['  unfold original basis unit residue', '  field_simp ['+', '.join('h'+k for k in guards)+']','  simp only ['+', '.join(x for x in defs if '_' in x)+']','  ring']
    else:lines+=['  simp ['+', '.join(defs)+']']
    lines += ['#print axioms coefficient_binding',f'end {ns}']
    p=dest/(name+'.lean');p.parent.mkdir(parents=True,exist_ok=True)
    if p.exists():raise FileExistsError(p)
    p.write_text('\n'.join(lines)+'\n');return p
if __name__=='__main__':
    a=argparse.ArgumentParser();a.add_argument('--channel',type=int,required=True);a.add_argument('--role',required=True);a.add_argument('--index',type=int,required=True);args=a.parse_args()
    packet=ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_binding_packet.json'
    r=next(r for r in json.loads(packet.read_text())['rows'] if (r['channel'],r['role'],r['index'])==(args.channel,args.role,args.index))
    print(emit(r,ROOT/'lean/JonesRec/Holonomic/SavedUnitPhi0Bindings811'))
