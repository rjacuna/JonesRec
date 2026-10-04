"""Exact coefficient preprocessing for the symbolic 8_11 identity.
Factoring is checked against every original coefficient; no Ann claim.
"""
from pathlib import Path
import sys,json,time,hashlib,signal
ROOT=Path(__file__).resolve().parents[2];sys.path.insert(0,str(ROOT/'aj'))
from pretty import Factored
OUT=ROOT/'out/qholo/811_direct_symbolic'

def pol(f):
    return '('+'+'.join(f'({c})*qq^({e})*xx^({j})' for (e,j),c in sorted(f.items()))+')'

def main():
    start=time.monotonic();raw=(ROOT/'out/qholo/8_11_ahat.json').read_bytes();d=json.loads(raw)
    bank={r:{} for r in range(14)}
    for r,j,e,c in d['coefficients']:bank[r][e,j]=c
    reports=[];definitions=[]
    signal.signal(signal.SIGALRM,lambda *_:(_ for _ in ()).throw(TimeoutError('coefficient factoring time budget')))
    signal.alarm(300)
    for r in range(14):
        f=Factored(bank[r],mode='binomial');assert f.expand()==bank[r]
        pieces=[str(f.sign*f.content),f'qq^({f.mono[0]})',f'xx^({f.mono[1]})']
        pieces += [f'CyclotomicPolynomial[{n},qq^({a})*xx^({b})]^({p})' for ((a,b),n),p in sorted(f.cyc.items())]
        pieces.append(pol(f.core))
        definitions.append(f'factoredCoefficient[{r},qq_,xx_] := '+'*'.join(pieces)+';')
        reports.append(dict(order=r,original_terms=len(bank[r]),core_terms=len(f.core),cyclotomic_factors=sum(f.cyc.values()),exact_expansion_passed=True))
        (OUT/'factored_coefficients.json').write_text(json.dumps(dict(source_sha256=hashlib.sha256(raw).hexdigest(),coefficients=reports,all_complete=r==13,ann_all_proved=False),indent=2)+'\n')
        (OUT/'factored_coefficients.wl').write_text('\n'.join(definitions)+'\n')
        print(json.dumps(dict(**reports[-1],seconds=time.monotonic()-start)),flush=True)
    signal.alarm(0)
if __name__=='__main__':main()
