"""Replace repeated fraction cross-products with a shared polynomial denominator."""
import json,argparse
from pathlib import Path
from sage.all import PolynomialRing,QQ,lcm
ROOT=Path(__file__).resolve().parents[2]
def main():
    a=argparse.ArgumentParser();a.add_argument('--channel',type=int,required=True);a.add_argument('--role',required=True);a.add_argument('--index',type=int,required=True);a=a.parse_args()
    src=ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_binding_packet.json'
    r=next(r for r in json.loads(src.read_text())['rows'] if (r['channel'],r['role'],r['index'])==(a.channel,a.role,a.index))
    out=src.parent/f'actual_saved_unit_phi0_clear_{a.channel}_{a.role}_{a.index}.json'
    if out.exists():raise FileExistsError(out)
    R=PolynomialRing(QQ,names=('v','N','Z'));g=R.gens()
    def dec(ts):return R({tuple(e):QQ(c) for e,c in ts})
    def enc(p):return [[list(map(int,e)),str(c)] for e,c in p.dict().items()]
    ds={k:dec(r[k]['denominator']) for k in ['original','basis','unit','residue']}
    D=lcm(list(ds.values()));multipliers={k:D.quo_rem(d)[0] for k,d in ds.items()}
    z=lcm([c.denominator() for p in [D]+list(multipliers.values()) for c in p.coefficients()]);D*=z;multipliers={k:z*p for k,p in multipliers.items()}
    assert all(D==ds[k]*m for k,m in multipliers.items())
    assert dec(r['original']['numerator'])*multipliers['original']==sum(dec(r[k]['numerator'])*multipliers[k] for k in ['basis','unit','residue'])
    out.write_text(json.dumps({'binding':r,'common_denominator':enc(D),'multipliers':{k:enc(p) for k,p in multipliers.items()},'kernel_checked':False},separators=(',',':'))+'\n')
    print(json.dumps({'path':str(out),'common_terms':len(D.dict()),'multiplier_terms':{k:len(p.dict()) for k,p in multipliers.items()}}))
if __name__=='__main__':main()
