"""Prepare shared denominators for every nontrivial saved phi0 coefficient sum."""
import json,hashlib
from pathlib import Path
from sage.all import PolynomialRing,QQ,lcm
ROOT=Path(__file__).resolve().parents[2]
def main():
    src=ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_binding_packet.json'
    rows=json.loads(src.read_text())['rows'];R=PolynomialRing(QQ,names=('v','N','Z'));records=[]
    def dec(ts):return R({tuple(e):QQ(c) for e,c in ts})
    def enc(p):return [[list(map(int,e)),str(c)] for e,c in p.dict().items()]
    for r in rows:
        if sum(bool(r[k]['numerator']) for k in ['basis','unit','residue'])<2:continue
        out=src.parent/f'actual_saved_unit_phi0_clear_{r["channel"]}_{r["role"]}_{r["index"]}.json'
        ds={k:dec(r[k]['denominator']) for k in ['original','basis','unit','residue']}
        D=lcm(list(ds.values()));ms={k:D.quo_rem(d)[0] for k,d in ds.items()}
        z=lcm([c.denominator() for p in [D]+list(ms.values()) for c in p.coefficients()]);D*=z;ms={k:z*p for k,p in ms.items()}
        assert all(D==ds[k]*m for k,m in ms.items())
        assert dec(r['original']['numerator'])*ms['original']==sum(dec(r[k]['numerator'])*ms[k] for k in ['basis','unit','residue'])
        text=json.dumps({'binding':r,'common_denominator':enc(D),'multipliers':{k:enc(p) for k,p in ms.items()},'kernel_checked':False},separators=(',',':'))+'\n'
        if out.exists():assert out.read_text()==text
        else:out.write_text(text)
        records.append({'path':str(out.relative_to(ROOT)),'sha256':hashlib.sha256(out.read_bytes()).hexdigest()})
    dest=src.parent/'actual_saved_unit_phi0_clear_all.json'
    if dest.exists():raise FileExistsError(dest)
    dest.write_text(json.dumps({'input':{'path':str(src.relative_to(ROOT)),'sha256':hashlib.sha256(src.read_bytes()).hexdigest()},'records':records,'kernel_checked':False},indent=2)+'\n');print('Prepared',len(records),'bounded clearings')
if __name__=='__main__':main()
