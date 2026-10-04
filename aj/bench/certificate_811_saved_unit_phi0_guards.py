"""Exact factor packets for the denominator guards of original phi0 bindings."""
import json,hashlib
from pathlib import Path
from sage.all import PolynomialRing,QQ
ROOT=Path(__file__).resolve().parents[2]
def main():
    source=ROOT/'out/holonomic_source/parallel_811/actual_saved_unit_phi0_binding_packet.json';rows=json.loads(source.read_text())['rows'];R=PolynomialRing(QQ,names=('v','N','Z'));factors={};denominators=[]
    def enc(p):return [[list(map(int,e)),str(c)] for e,c in p.dict().items()]
    for r in rows:
        active=[k for k in ['basis','unit','residue'] if r[k]['numerator']]
        if len(active)<2:continue
        for role in ['original']+active:
            ts=r[role]['denominator'];p=R({tuple(e):QQ(c) for e,c in ts});fac=p.factor();assert R(fac)==p
            parts=[]
            for f,e in fac:
                data=enc(f);key=hashlib.sha256(json.dumps(data).encode()).hexdigest();factors[key]=data;parts.append([key,int(e)])
            denominators.append({'coordinate':[r['channel'],r['role'],r['index']],'operand':role,'polynomial':ts,'unit':str(fac.unit()),'factors':parts})
    dest=source.parent/'actual_saved_unit_phi0_guard_factors.json'
    with dest.open('x') as f:f.write(json.dumps({'input':{'path':str(source.relative_to(ROOT)),'sha256':hashlib.sha256(source.read_bytes()).hexdigest()},'factors':factors,'denominators':denominators,'kernel_checked':False,'actual_domain_guards_proved':False},indent=2)+'\n')
    print(json.dumps({'distinct_factors':len(factors),'denominator_occurrences':len(denominators),'max_factor_terms':max(map(len,factors.values()))}))
if __name__=='__main__':main()
