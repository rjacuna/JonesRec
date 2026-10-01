"""Attempt the measured local H-source certificate, without a knot formula.

sage -python aj/bench/hhat_local_certificate.py
The output is a checked interior rational identity, not an Hhat recurrence
or a boundary certificate. Every retained parameter stays symbolic.
"""
import argparse,sys,time,json
from pathlib import Path
ROOT=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(ROOT/'aj'))
from sage.all import save,load
from habiro_source import compile_habiro
from knot_hypergeom import Term
from multitelescoping import from_knot_term,restore_gauge

def main():
    ap=argparse.ArgumentParser()
    ap.add_argument('--kernel-method',choices=['field','bareiss','triangular'],default='triangular')
    ap.add_argument('--reuse',action='store_true',help='recheck the saved active certificate')
    ap.add_argument('--lean',type=Path,help='export the local rational identity only')
    a=ap.parse_args()
    s=Term(compile_habiro([2,2,2,-1,2,-1,-1,2],4)).unit_lattice()
    active=from_knot_term(s.active_part(['z18']),'e17',['z18'])
    print('Active field:',active.K,flush=True)
    start=time.perf_counter()
    out=ROOT/'out/holonomic_source';out.mkdir(parents=True,exist_ok=True)
    result=(load(str(out/'8_9_H_active_certificate.sobj')) if a.reuse else
            active.search(3,28,numerator_support={(i,) for i in range(0,29,4)},
                          kernel_method=a.kernel_method))
    if result is not None and not active.verify(result['coefficients'],result['certificates']):
        raise ArithmeticError('active certificate failed exact verification')
    meta={'seconds':time.perf_counter()-start,'kernel_method':a.kernel_method,
          'status':'bounded_ansatz_failed' if result is None else 'active_identity_verified',
          'boundaries_certified':False,'Hhat_recurrence_certified':False}
    if not a.reuse:
        (out/'8_9_H_local_status.json').write_text(json.dumps(meta,indent=2)+'\n')
    print(meta,flush=True)
    if result is None: return
    save(result,str(out/'8_9_H_active_certificate.sobj'))
    original=from_knot_term(s,'e17',['z18'])
    retained=dict(zip(map(str,original.K.ring().gens()),original.K.ring().gens()))
    values=[original.K(retained[str(x)]) for x in active.K.ring().gens()]
    def embed_coefficient(c):
        return original.K(c.numerator()(*values))/original.K(c.denominator()(*values))
    def embed(f):
        f=active.L(f)
        def poly(p): return original.R({e:embed_coefficient(c) for e,c in p.dict().items()})
        return original.L(poly(f.numerator()))/poly(f.denominator())
    restored=restore_gauge(original,active,result,embed)
    save(restored,str(out/'8_9_H_local_certificate.sobj'))
    print('Restored original source; exact rational identity verified.',flush=True)
    if a.lean:
        from rational_identity import flatten_terms,lean_identity
        terms=flatten_terms(active.identity_terms(result['coefficients'],result['certificates']))
        save(terms,str(out/'8_9_H_identity_terms.sobj'))
        a.lean.parent.mkdir(parents=True,exist_ok=True)
        a.lean.write_text(lean_identity(terms,'H89LocalAlgebra'))
        print('Exported local algebra; no boundary or global Hhat claim.',flush=True)

if __name__=='__main__': main()
